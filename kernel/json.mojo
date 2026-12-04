"""A small JSON reader, enough for one line of a Lean export.

`Json.parse` reads one JSON value into an arena of nodes. The export reader
then asks for object fields, numbers, strings and arrays by node ID.
"""

from kernel.errors import rejection, unsupported

comptime J_NULL = 0
comptime J_BOOL = 1
comptime J_NUMBER = 2
comptime J_STRING = 3
comptime J_ARRAY = 4
comptime J_OBJECT = 5


struct Json(Movable):
    var kinds: List[Int]
    # A number that fits in an Int, or a Bool as 0 or 1.
    var numbers: List[Int]
    # The text of a string, or the digits of a number.
    var texts: List[String]
    # Array items, or object values.
    var children: List[List[Int]]
    # Object keys, parallel to `children`.
    var keys: List[List[String]]
    var _src: List[UInt8]
    var _pos: Int

    def __init__(out self, line: String) raises:
        self.kinds = []
        self.numbers = []
        self.texts = []
        self.children = []
        self.keys = []
        self._src = List[UInt8](line.as_bytes())
        self._pos = 0
        _ = self._value()
        self._skip_space()
        if self._pos != len(self._src):
            raise rejection("invalid JSON: trailing characters")

    # --- Queries ---------------------------------------------------------

    def root(self) -> Int:
        return 0

    def kind(self, node: Int) -> Int:
        return self.kinds[node]

    def field(self, node: Int, key: String) -> Int:
        """The value of `key` in an object, or -1."""
        if self.kinds[node] != J_OBJECT:
            return -1
        for i in range(len(self.keys[node])):
            if self.keys[node][i] == key:
                return self.children[node][i]
        return -1

    def num_keys(self, node: Int) -> Int:
        return len(self.keys[node]) if self.kinds[node] == J_OBJECT else 0

    def key_at(self, node: Int, i: Int) -> String:
        return self.keys[node][i]

    def items(self, node: Int) -> List[Int]:
        return self.children[node].copy()

    def text(self, node: Int) -> String:
        return self.texts[node]

    def nat(self, node: Int, what: String) raises -> Int:
        """A natural number that fits in an Int."""
        if node == -1 or self.kinds[node] != J_NUMBER:
            raise rejection(what + " invalid")
        var digits = self.texts[node]
        if digits.byte_length() > 18:
            raise unsupported("number too large: " + digits)
        return self.numbers[node]

    def string(self, node: Int, what: String) raises -> String:
        if node == -1 or self.kinds[node] != J_STRING:
            raise rejection(what + " invalid")
        return self.texts[node]

    def boolean(self, node: Int, what: String) raises -> Bool:
        if node == -1 or self.kinds[node] != J_BOOL:
            raise rejection(what + " invalid")
        return self.numbers[node] == 1

    def array(self, node: Int, what: String) raises -> List[Int]:
        if node == -1 or self.kinds[node] != J_ARRAY:
            raise rejection(what + " invalid")
        return self.children[node].copy()

    # --- Parsing ---------------------------------------------------------

    def _new(mut self, kind: Int) -> Int:
        self.kinds.append(kind)
        self.numbers.append(0)
        self.texts.append("")
        self.children.append([])
        self.keys.append([])
        return len(self.kinds) - 1

    def _skip_space(mut self):
        while self._pos < len(self._src):
            var c = Int(self._src[self._pos])
            if c != 32 and c != 9 and c != 10 and c != 13:
                return
            self._pos += 1

    def _peek(self) raises -> Int:
        if self._pos >= len(self._src):
            raise rejection("invalid JSON: unexpected end")
        return Int(self._src[self._pos])

    def _expect(mut self, word: String) raises:
        for b in word.as_bytes():
            if self._peek() != Int(b):
                raise rejection("invalid JSON")
            self._pos += 1

    def _value(mut self) raises -> Int:
        self._skip_space()
        var c = self._peek()
        if c == ord("{"):
            return self._object()
        if c == ord("["):
            return self._array()
        if c == ord('"'):
            var node = self._new(J_STRING)
            self.texts[node] = self._string()
            return node
        if c == ord("t"):
            self._expect("true")
            var node = self._new(J_BOOL)
            self.numbers[node] = 1
            return node
        if c == ord("f"):
            self._expect("false")
            return self._new(J_BOOL)
        if c == ord("n"):
            self._expect("null")
            return self._new(J_NULL)
        return self._number()

    def _object(mut self) raises -> Int:
        var node = self._new(J_OBJECT)
        self._pos += 1
        self._skip_space()
        if self._peek() == ord("}"):
            self._pos += 1
            return node
        while True:
            self._skip_space()
            if self._peek() != ord('"'):
                raise rejection("invalid JSON: expected a key")
            var key = self._string()
            self._skip_space()
            self._expect(":")
            var value = self._value()
            self.keys[node].append(key^)
            self.children[node].append(value)
            self._skip_space()
            var c = self._peek()
            self._pos += 1
            if c == ord("}"):
                return node
            if c != ord(","):
                raise rejection("invalid JSON: expected , or }")

    def _array(mut self) raises -> Int:
        var node = self._new(J_ARRAY)
        self._pos += 1
        self._skip_space()
        if self._peek() == ord("]"):
            self._pos += 1
            return node
        while True:
            var value = self._value()
            self.children[node].append(value)
            self._skip_space()
            var c = self._peek()
            self._pos += 1
            if c == ord("]"):
                return node
            if c != ord(","):
                raise rejection("invalid JSON: expected , or ]")

    def _number(mut self) raises -> Int:
        # The export only writes natural numbers.
        var node = self._new(J_NUMBER)
        var start = self._pos
        var value = 0
        while self._pos < len(self._src):
            var c = Int(self._src[self._pos])
            if c < ord("0") or c > ord("9"):
                break
            value = value * 10 + (c - ord("0"))
            self._pos += 1
        if self._pos == start:
            raise rejection("invalid JSON: unexpected character")
        if self._pos < len(self._src):
            var c = Int(self._src[self._pos])
            if c == ord(".") or c == ord("e") or c == ord("E"):
                raise rejection("invalid JSON: expected a natural number")
        var digits = String()
        for i in range(start, self._pos):
            digits += chr(Int(self._src[i]))
        self.numbers[node] = value
        self.texts[node] = digits^
        return node

    def _string(mut self) raises -> String:
        self._pos += 1
        var bytes = List[UInt8]()
        while True:
            var c = self._peek()
            self._pos += 1
            if c == ord('"'):
                break
            if c != ord("\\"):
                bytes.append(UInt8(c))
                continue
            var e = self._peek()
            self._pos += 1
            if e == ord("u"):
                var cp = self._hex4()
                if cp >= 0xD800 and cp < 0xDC00:
                    # A surrogate pair encodes one code point above 0xFFFF.
                    self._expect("\\u")
                    var low = self._hex4()
                    cp = 0x10000 + ((cp - 0xD800) << 10) + (low - 0xDC00)
                _append_utf8(bytes, cp)
            elif e == ord("n"):
                bytes.append(10)
            elif e == ord("t"):
                bytes.append(9)
            elif e == ord("r"):
                bytes.append(13)
            elif e == ord("b"):
                bytes.append(8)
            elif e == ord("f"):
                bytes.append(12)
            else:
                bytes.append(UInt8(e))
        return String(unsafe_from_utf8=bytes)

    def _hex4(mut self) raises -> Int:
        var v = 0
        for _ in range(4):
            var c = self._peek()
            self._pos += 1
            var d: Int
            if c >= ord("0") and c <= ord("9"):
                d = c - ord("0")
            elif c >= ord("a") and c <= ord("f"):
                d = c - ord("a") + 10
            elif c >= ord("A") and c <= ord("F"):
                d = c - ord("A") + 10
            else:
                raise rejection("invalid JSON: bad \\u escape")
            v = v * 16 + d
        return v


def _append_utf8(mut out: List[UInt8], cp: Int):
    if cp < 0x80:
        out.append(UInt8(cp))
    elif cp < 0x800:
        out.append(UInt8(0xC0 | (cp >> 6)))
        out.append(UInt8(0x80 | (cp & 0x3F)))
    elif cp < 0x10000:
        out.append(UInt8(0xE0 | (cp >> 12)))
        out.append(UInt8(0x80 | ((cp >> 6) & 0x3F)))
        out.append(UInt8(0x80 | (cp & 0x3F)))
    else:
        out.append(UInt8(0xF0 | (cp >> 18)))
        out.append(UInt8(0x80 | ((cp >> 12) & 0x3F)))
        out.append(UInt8(0x80 | ((cp >> 6) & 0x3F)))
        out.append(UInt8(0x80 | (cp & 0x3F)))
