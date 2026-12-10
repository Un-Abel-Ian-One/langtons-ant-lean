# Experiment: a south-east highway runs into an old south-west highway trail at 90 degrees.
from collections import Counter
D=[(0,1),(1,0),(0,-1),(-1,0)]
SEED={(-2,-4),(-2,-3),(-2,0),(-2,1),(-1,-5),(-1,-2),(-1,-1),(-1,0),(-1,1),(0,-6),(0,-5),(0,-4),(0,0),(1,-6),(1,-5),(1,-4),(1,-3),(1,-2),(2,-5),(3,-4),(3,-3)}
NAME={(-2,-2):"SW",(2,-2):"SE",(-2,2):"NW",(2,2):"NE"}
def run(black,x,y,h,n):
    black=set(black); bits=[]; pos=[]
    for t in range(n):
        c=(x,y) in black; bits.append(c); pos.append((x,y))
        if c: h=(h-1)%4; black.discard((x,y))
        else: h=(h+1)%4; black.add((x,y))
        x+=D[h][0]; y+=D[h][1]
    return black,bits,pos
# 1. the old trail: run the seed's SW highway for 6000 steps, keep the cells (the ant leaves)
trail,_,_=run(SEED,0,0,3,6000)
# 2. a fresh highway heading SE: the seed rotated by 3 quarter-turns, (x,y) -> (-y,x), heading 3+3 = 2
R3=lambda q:(-q[1],q[0])
def outcome(start):
    sx,sy=start
    seedSE={(sx+R3(q)[0],sy+R3(q)[1]) for q in SEED}
    black=trail|seedSE
    _,bits,pos=run(black,sx,sy,2,60000)
    n=len(bits)
    if all(bits[i]==bits[i-104] for i in range(n-2000,n)):
        t=n-104
        while t>0 and bits[t-1]==bits[t-1+104]: t-=1
        d=(pos[-1][0]-pos[-105][0],pos[-1][1]-pos[-105][1])
        return NAME.get(d,str(d)), t
    return "no highway within 60000 steps", None
# aim at the middle of the trail: the trail runs along x = y down to about (-115,-115)
res={}
for k in range(0,60):
    start=(-120-k,-20+k)   # these starts lie on a line x + y = -140; the SE highway crosses x = y near (-70,-70)..(-100,-100)
    res[k]=outcome(start)
print("outcomes of an SE highway hitting the old SW trail (60 offsets):")
print(Counter(o for o,_ in res.values()))
print("examples:", {k:res[k] for k in list(res)[:12]})

# control: the rotated seed alone
sx,sy=(-120,-20)
seedSE={(sx+R3(q)[0],sy+R3(q)[1]) for q in SEED}
_,bits,pos=run(seedSE,sx,sy,2,3000)
print("control (no trail): shift over last period", (pos[-1][0]-pos[-105][0],pos[-1][1]-pos[-105][1]))
# geometry of one reflection
for k in (0,30):
    sx,sy=(-120-k,-20+k)
    seedSE={(sx+R3(q)[0],sy+R3(q)[1]) for q in SEED}
    _,bits,pos=run(trail|seedSE,sx,sy,2,30000)
    s=lambda p:p[0]+p[1]; u=lambda p:p[0]-p[1]
    inc=[s(p) for p in pos[500:1500]]; out=[s(p) for p in pos[20000:30000]]
    hit=min(range(len(pos)),key=lambda t:abs(u(pos[t])))
    print(f"offset {k}: incoming track x+y in [{min(inc)},{max(inc)}]; reaches the trail (x=y) near {pos[hit]} at step {hit};"
          f" outgoing NW track x+y in [{min(out)},{max(out)}]; at step 30000 ant at {pos[-1]}")

# does the ant erase the old trail while riding back along it?
sx,sy=(-150,10)
seedSE={(sx+R3(q)[0],sy+R3(q)[1]) for q in SEED}
before=trail
after,bits,pos=run(trail|seedSE,sx,sy,2,30000)
band=lambda q: abs(q[0]-q[1])<=12 and -120<=q[0]+q[1]//1<=5
old_before={q for q in before if band(q)}
old_after={q for q in after if band(q)}
print("old-trail band cells: black before",len(old_before),"| black after",len(old_after),
      "| of the original cells still black:",len(old_before & old_after))
# when did the ant first touch the old trail, and when did it reach the origin?
touch=next(t for t,p in enumerate(pos) if p in before)
reach=next(t for t,p in enumerate(pos) if abs(p[0])<=3 and abs(p[1])<=3)
print("first touches old trail at step",touch,"at",pos[touch],"| reaches the origin at step",reach)
