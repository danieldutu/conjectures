"""Check the two printed pinwheel examples, including labelled wraparound gaps."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
note = (root / "extensions/pinwheel/cap81/README.md").read_text()
examples = re.findall(r"```text\n([A-G\n]+)\n```", note)
assert len(examples) == 2
for lines, length, expected in zip(examples, [162, 54],
                                   [(3, 5, 7, 7, 17, 53, 81), (3, 5, 7, 7, 17, 54, 54)]):
    word = "".join(lines.splitlines())
    assert len(word) == length and set(word) == set("ABCDEFG")
    for letter, gap in zip("ABCDEFG", expected):
        positions = [i for i, symbol in enumerate(word) if symbol == letter]
        following = positions[1:] + [positions[0] + length]
        assert max(b - a for a, b in zip(positions, following)) == gap, letter
print("Printed scheduling examples verified.")
