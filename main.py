# tiny-checkers entry, tuned ND=10000 GC=260000
import json,os,urllib.request
E=os.environ["MAKEFUN_ENV_URL"]
def post(p,b):
 r=urllib.request.Request(E+p,data=json.dumps(b).encode())
 return json.load(urllib.request.urlopen(r))
M=100000;MAN=100;KING=240;NC=40;ND=10000;GC=260000
S=[-1]*128;J=[-1]*128;MR=[];KR=[]
for q in range(32):
 r=q>>2;f=(q&3)<<1|r&1
 m=(0,1,2,4,7,11,16,0)[r]
 if 2<=r<=5 and 2<=f<=5:m+=3
 m-=2*(f<1 or f>6)
 MR.append(m);KR.append(3*min(f,7-f)+3*min(r,7-r)-6)
 for d in range(4):
  v=(1,1,-1,-1)[d];a=r+v;b=f+(-1,1,-1,1)[d]
  if 0<=a<8 and 0<=b<8:
   S[q*4+d]=a*4+(b>>1);c=r+2*v;e=f+2*(-1,1,-1,1)[d]
   if 0<=c<8 and 0<=e<8:J[q*4+d]=c*4+(e>>1)
CR=[0xF0000000,15];MR+=MR[::-1];KR+=KR[::-1]
DR=[0,2,2,4,0,4,0,4]
NM=["abcdefgh"[(q&3)<<1|q>>2&1]+str((q>>2)+1)for q in range(32)]
PB={'.':0,'b':1,'B':2,'w':5,'W':6}
T={};KL=[None]*80;HI={};NN=0;LI=0;AB=0;GU=0
def parse(t):
 s,d,q=t.rsplit(' ',2)
 bl=wh=kg=0
 for i,c in enumerate(s):
  v=PB[c];u=1<<i;bl|=u*(0<v<3);wh|=u*(v>3);kg|=u*(v&3==2)
 return bl,wh,kg,d>'b',int(q)
def gen(bl,wh,kg,sd):
 us=bl if sd<1 else wh;tm=wh if sd<1 else bl;oc=us|tm;mv=[];cp=[]
 t=us
 while t:
  q=(t&-t).bit_length()-1;t&=t-1;jp(q,q,kg>>q&1,sd,0,oc^(1<<q),tm,mv,cp)
 if mv:return mv,cp
 t=us
 while t:
  q=(t&-t).bit_length()-1;t&=t-1;kk=kg>>q&1
  for d in range(DR[2*(sd+2*kk)],DR[2*(sd+2*kk)+1]):
   to=S[q*4+d]
   if to>=0 and not oc>>to&1:
    mv.append(q|to<<5|(1024 if not kk and CR[sd]>>to&1 else 0));cp.append(0)
 return mv,cp
def jp(st,q,kg,sd,tk,oc,tm,mv,cp):
 a=0
 for d in range(DR[2*(sd+2*kg)],DR[2*(sd+2*kg)+1]):
  l=J[q*4+d]
  if l<0 or oc>>l&1:continue
  md=S[q*4+d]
  if not tm>>md&1:continue
  a=1;nt=tk|1<<md
  if not kg and CR[sd]>>l&1:mv.append(st|l<<5|1024);cp.append(nt)
  else:jp(st,l,kg,sd,nt,oc&~(1<<md),tm&~(1<<md),mv,cp)
 if not a and tk:mv.append(st|q<<5);cp.append(tk)
def do(bl,wh,kg,m,tk):
 fr=m&31;to=m>>5&31;u=1<<fr
 if bl>>fr&1:bl=bl^u|1<<to;wh&=~tk
 else:wh=wh^u|1<<to;bl&=~tk
 kg&=~tk
 if kg>>fr&1 or m>>10&1:kg|=1<<to
 return bl,wh,kg
def ev(bl,wh,kg,sd):
 mt=ps=n=0
 for t,v,w in((bl,1,0),(wh,-1,63)):
  while t:
   q=(t&-t).bit_length()-1;t&=t-1;n+=1
   i=w+v*q
   if kg>>q&1:mt+=v*KING;ps+=v*KR[i]
   else:mt+=v*MAN;ps+=v*MR[i]
 mt+=(mt*(24-n))//96
 return mt+ps if sd<1 else -mt-ps
def ng(bl,wh,kg,sd,qt,dp,al,be,pl):
 global NN,LI,AB
 NN+=1
 if AB or LI and NN>=LI:AB=1;return 0
 if qt>=NC:return 0
 k=(bl,wh,kg,sd,qt);e=T.get(k);tm=-1
 if e:
  if e[0]>=dp and(e[3]==0 or e[3]==1 and e[2]>=be or e[3]==2 and e[2]<=al):return e[2]
  tm=e[1]
 mv,cp=gen(bl,wh,kg,sd)
 if not mv:return -M+pl
 if dp<=0 and not cp[0]:return ev(bl,wh,kg,sd)
 ks=[1<<30|bin(c).count('1')*8+bin(c&kg).count('1')*4+(m>>10&1)if c else 1<<20 if m>>10&1 else 1<<40 if m==tm else 1<<19 if KL[pl]==m else HI.get((sd,m&1023),0)for m,c in zip(mv,cp)]
 ix=sorted(range(len(mv)),key=ks.__getitem__,reverse=1)
 a0=al;bs=-M-1;bm=mv[0]
 for i in ix:
  m=mv[i];c=cp[i]
  nb,nw,nk=do(bl,wh,kg,m,c)
  sc=-ng(nb,nw,nk,sd^1,0 if c else qt+1,dp-1,-be,-al,pl+1)
  if AB:return 0
  if sc>bs:
   bs=sc;bm=m
   if sc>al:
    al=sc
    if al>=be:
     if not c and not m>>10&1:
      KL[pl]=m;h=(sd,m&1023);HI[h]=HI.get(h,0)+dp*dp+1
     break
 T[k]=(dp,bm,bs,1 if bs>=be else 2 if bs<=a0 else 0)
 return bs
def root(bl,wh,kg,sd,qt,mx,nd):
 global GU,NN,LI,AB
 mv,cp=gen(bl,wh,kg,sd)
 if len(mv)<2:return mv[0],0
 if GU>GC:nd,mx=1200,6
 T.clear();HI.clear();KL[:]=[None]*80;NN=0;AB=0;LI=0
 od=[*range(len(mv))];sc=[0]*len(mv);bm=mv[od[0]]
 for d in range(1,mx+1):
  LI=0 if d==1 else nd;al=-M-1
  for i in od:
   m=mv[i];c=cp[i];nb,nw,nk=do(bl,wh,kg,m,c)
   sc[i]=-ng(nb,nw,nk,sd^1,0 if c else qt+1,d-1,-M-1,-al,1)
   if AB:break
   if sc[i]>al:al=sc[i]
  if AB:break
  od.sort(key=sc.__getitem__,reverse=1);bm=mv[od[0]]
  if sc[od[0]]>=M-100:break
 LI=0;GU+=NN
 return bm,sc[od[0]]
g=post("/game",{})
while g["status"]!="done":
 while g["status"]=="your_move":
  if g["plies"]<4:GU=0
  m=root(*parse(g["position"]),40,ND)[0]
  g=post("/move",{"game":g["game"],"move":[x for x in g["legal_moves"]if x[:2]==NM[m&31]and x[-2:]==NM[m>>5&31]][0]})
 g=post("/game",{})
print(g.get("wins"),g.get("draws"),g.get("losses"))
