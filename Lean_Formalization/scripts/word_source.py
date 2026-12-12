"""Share repeating aligned blocks of candidate bitmaps in Lean source."""
class Words:
    def __init__(self, prefix):
        self.prefix = prefix
        self.ids = {}
        self.declarations = []

    def number(self, n):
        if n.bit_length() <= 32:
            return hex(n)
        # Repeated low-level blocks recur in neighboring budgets and heights.
        if n in self.ids:
            return self.ids[n]
        if n.bit_length() <= 512:
            expr = hex(n)
        else:
            split = 1 << ((n.bit_length()-1).bit_length()-1)
            left = n % (1 << split)
            right = self.number(n >> split)
            expr = f"({right} <<< {split})"
            if left:
                expr = f"{self.number(left)} ||| {expr}"
        name = f"{self.prefix}w{len(self.declarations)}"
        self.declarations.append(f"private def {name} : Nat := {expr}")
        self.ids[n] = name
        return name

    def table(self, xs):
        return "["+",".join(self.table(x) if isinstance(x,list) else self.number(x) for x in xs)+"]"


def encode_table(rows):
    """Encode the literal values. The Lean checker validates decoded cells."""
    def var(n):
        out=bytearray()
        while n>=128:
            out.append(128+n%128)
            n//=128
        out.append(n)
        return out
    dictionary={0:0}
    blocks=bytearray()
    def index(n):
        known=dictionary.get(n)
        if known is not None:
            return known
        if n.bit_length()<=512:
            size=(n.bit_length()+7)//8
            blocks.append(0)
            blocks.extend(var(size))
            blocks.extend(n.to_bytes(size,"little"))
        else:
            split=1<<((n.bit_length()-1).bit_length()-1)
            lo=index(n % (1<<split))
            hi=index(n>>split)
            blocks.append(1)
            for v in (lo,hi,split):
                blocks.extend(var(v))
        key=len(dictionary)
        dictionary[n]=key
        return key
    cols=len(rows[0])
    cells=bytearray()
    for row in rows:
        assert len(row)==cols
        for x in row:
            cells.extend(var(index(x)))
    return (var(len(dictionary)-1)+blocks+var(len(rows))+var(cols)+cells).hex()
