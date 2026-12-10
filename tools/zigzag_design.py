"""Design a starting state from a chosen sequence of translation pairs (NE / NW diagonal steps)."""
D=[(0,1),(1,0),(0,-1),(-1,0)]; NAME={(-2,-2):"SW",(2,-2):"SE",(-2,2):"NW",(2,2):"NE"}
def design(seq):
    """seq of +1 (north-east step) / -1 (north-west step); ant starts at (0,0) facing north."""
    black=set(); x=0
    for k,s in enumerate(seq):
        if s==-1: black.add((x,k))          # L then R: current cell black, left neighbour white
        else: black.add((x+1,k))            # R then L: current cell white, right neighbour black
        x+=s
    return black
def run(black,n):
    black=set(black); x=y=0; h=0; pos=[(0,0)]; heads=[0]; bits=[]
    for t in range(n):
        c=(x,y) in black; bits.append(int(c))
        if c: h=(h-1)%4; black.discard((x,y))
        else: h=(h+1)%4; black.add((x,y))
        x+=D[h][0]; y+=D[h][1]; pos.append((x,y)); heads.append(h)
    return bits,pos,heads
import random
random.seed(3)
seq=[random.choice((1,-1)) for _ in range(40)]
bits,pos,heads=run(design(seq),2*len(seq))
want=[(sum(seq[:k]),k) for k in range(len(seq)+1)]
print("chosen drift:", ''.join('/' if s==1 else '\\' for s in seq))
print("ant follows it exactly:", [pos[2*k] for k in range(len(seq)+1)]==want,
      "| faces north after every pair:", all(heads[2*k]==0 for k in range(len(seq)+1)))
# afterwards: the pattern runs out
bits,pos,heads=run(design(seq),2*len(seq)+20000)
n=len(bits)
t=n-104
while t>0 and bits[t-1]==bits[t-1+104]: t-=1
print("after the pattern runs out: settles onto the 104-highway", NAME.get((pos[-1][0]-pos[-105][0],pos[-1][1]-pos[-105][1])), "from step", t)
# two steps: every combination of two reads, from every heading
moves=set()
for h0 in range(4):
    for c1 in (0,1):
        for c2 in (0,1):
            h=h0; x=y=0
            for c in (c1,c2):
                h=(h-1)%4 if c else (h+1)%4; x+=D[h][0]; y+=D[h][1]
            moves.add((x,y,(h-h0)%4))
print("all two-step outcomes (dx, dy, net rotation):", sorted(moves))
