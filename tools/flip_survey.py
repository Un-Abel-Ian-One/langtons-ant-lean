"""Single-cell flips along the classic ant's own path: for every cell the ant first visits before its
highway starts (step 9977), start instead from a grid where just that cell is black."""
from collections import Counter
D=[(0,1),(1,0),(0,-1),(-1,0)]; NAME={(-2,-2):"SW",(2,-2):"SE",(-2,2):"NW",(2,2):"NE"}
def run(black,n):
    black=set(black); x=y=0; h=0; bits=[]; pos=[]
    for t in range(n):
        c=(x,y) in black; bits.append(c); pos.append((x,y))
        if c: h=(h-1)%4; black.discard((x,y))
        else: h=(h+1)%4; black.add((x,y))
        x+=D[h][0]; y+=D[h][1]
    return bits,pos
_,pos=run(set(),9977)
first={}
for t,p in enumerate(pos):
    first.setdefault(p,t)
print("cells first visited before the highway:",len(first))
N=200000
results=[]
for cell,t0 in sorted(first.items(),key=lambda kv:kv[1]):
    bits,pos2=run({cell},N)
    if all(bits[i]==bits[i-104] for i in range(N-4000,N)):
        t=N-104
        while t>0 and bits[t-1]==bits[t-1+104]: t-=1
        results.append((t0,cell,NAME.get((pos2[-1][0]-pos2[-105][0],pos2[-1][1]-pos2[-105][1]),"?"),t))
    else:
        results.append((t0,cell,"NOT SETTLED",None))
c=Counter(r[2] for r in results)
print("outcomes:",dict(c))
settled=[r for r in results if r[3] is not None]
times=sorted(r[3] for r in settled)
print("settling step: min",times[0],"median",times[len(times)//2],"max",times[-1])
print("slowest five:",sorted(settled,key=lambda r:-r[3])[:5])
print("not settled within",N,"steps:",[r for r in results if r[3] is None][:10])
