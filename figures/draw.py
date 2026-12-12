"""Rebuild two illustrated examples from the schedules and orbit tables."""
import json
from math import sin, cos, pi
from pathlib import Path

HERE = Path(__file__).resolve().parent
INK, RED, PAPER = '#192c33', '#bd4022', '#faf7ec'
FONT = "'SF Mono','DejaVu Sans Mono',monospace"


def start(title, height):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="{height}" viewBox="0 0 1000 {height}">',
            f'<title>{title}</title><rect width="100%" height="100%" fill="{PAPER}"/>',
            f'<g font-family="{FONT}" fill="{INK}" text-anchor="middle">']


def save(name, lines):
    (HERE / name).write_text('\n'.join(lines + ['</g></svg>', '']))


def schedule():
    proof = (HERE.parent / 'notes/pinwheel-proof.md').read_text()
    word = proof.split('```text\n')[1].splitlines()[1]
    fig = start('A 36-slot cyclic schedule. Each column represents one time slot.', 262)
    for i in range(len(word)):
        x = 119 + 22*i
        if i % 6 == 0:
            fig.append(f'<path d="M{x-11} 45v174" stroke="#cbc7b9"/>')
        if i % 6 == 0 or i == len(word)-1:
            fig.append(f'<text x="{x}" y="32" font-size="15">{i+1:02}</text>')
    for row, label in enumerate('ABCDEF'):
        slots = [i for i, t in enumerate(word) if t == label]
        gap = max(b-a for a, b in zip(slots, slots[1:] + [slots[0]+len(word)]))
        y = 60 + row*29
        color = INK if row < 3 else RED
        fig.append(f'<text x="52" y="{y+6}" font-size="17" fill="{color}">{label} {gap:02}</text>')
        for i in range(len(word)):
            x = 119 + 22*i
            if i in slots:
                fig.append(f'<rect x="{x-8}" y="{y-8}" width="16" height="16" fill="{color}"/>')
            else:
                fig.append(f'<circle cx="{x}" cy="{y}" r="1.6" fill="#c6c2b5"/>')
    fig.append('<text x="500" y="243" font-size="14" letter-spacing="2">ONE CYCLE   /   36 SLOTS</text>')
    save('schedule.svg', fig)


def placement():
    data = json.loads((HERE.parent / 'petersen/results.json').read_text())
    reps = {r['mask']: r for r in data['per_r'][7]['reps']}
    fig = start('Two seven-edge placements differ by one spanning tree at base length one.', 368)
    for center, mask in [(250, 747), (750, 731)]:
        rep = reps[mask]
        points = {}
        for radius, ring in [(112, '01 23 04 12 34'), (55, '24 14 13 03 02')]:
            for i, label in enumerate(ring.split()):
                a = 2*pi*i/5
                points[label] = (center + radius*sin(a), 162-radius*cos(a))
        fig.append(f'<text x="{center}" y="25" letter-spacing="2" font-size="15">MASK {mask}</text>')
        dots = []
        for edge in data['edges']:
            (x,y), (u,v) = [points[label] for label in edge.split('-')]
            long = edge in rep['edges']
            stroke = RED if long else INK
            fig.append(f'<path d="M{x:.2f} {y:.2f}L{u:.2f} {v:.2f}" stroke="{stroke}" stroke-width="{4 if long else 2}"/>')
            if long:
                dots.append(f'<circle cx="{(x+u)/2:.2f}" cy="{(y+v)/2:.2f}" r="4.7" fill="{PAPER}" stroke="{RED}" stroke-width="2.5"/>')
        fig.extend(dots)
        for x,y in points.values():
            fig.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="6"/>')
        for k, y in ((4, 301), (6, 335)):
            score = sum(c*2**j for j,c in enumerate(rep['n'][k]))
            color = RED if (k == 4) == (mask == 747) else INK
            fig.append(f'<text x="{center}" y="{y}" fill="{color}" font-size="21">{k} failures  ·  {score:,}</text>')
    fig.append('<path d="M500 30v306" stroke="#cbc7b9"/>')
    save('placements.svg', fig)


if __name__ == '__main__':
    schedule()
    placement()
