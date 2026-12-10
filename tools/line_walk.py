# Right-then-left pairs forever: the ant at the origin facing north, black cells at (1,0) + k(1,1).
D=[(0,1),(1,0),(0,-1),(-1,0)]; NAME={(-2,-2):"SW",(2,-2):"SE",(-2,2):"NW",(2,2):"NE"}
def run(black,n):
    black=set(black); x=y=0; h=0; bits=[]; pos=[]
    for t in range(n):
        c=(x,y) in black; bits.append(int(c)); pos.append((x,y))
        if c: h=(h-1)%4; black.discard((x,y))
        else: h=(h+1)%4; black.add((x,y))
        x+=D[h][0]; y+=D[h][1]
    return bits,pos
# "infinite" line: longer than the run
bits,pos=run({(1+k,k) for k in range(100000)},20000)
print("long line: bits start",''.join(map(str,bits[:12])),"| period-2 throughout:",all(bits[i]==bits[i-2] for i in range(2,20000)),
      "| position after 20000 steps",pos[-1])
# finite lines of length L: the pairs last 2L steps, then the ant runs out of line
for L in (10,50,200,1000):
    bits,pos=run({(1+k,k) for k in range(L)},2*L+60000)
    n=len(bits); alt=next(t for t in range(2,n) if bits[t]!=bits[t-2])
    ok=all(bits[i]==bits[i-104] for i in range(n-2000,n))
    if ok:
        t=n-104
        while t>0 and bits[t-1]==bits[t-1+104]: t-=1
        d=NAME.get((pos[-1][0]-pos[-105][0],pos[-1][1]-pos[-105][1]),"?")
    else: t,d=None,"no highway yet"
    print(f"line of {L:4d} cells: alternating pairs for {alt} steps (= 2L), then chaos; settles onto the 104-highway {d} at step {t}")
