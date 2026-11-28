/* Минимальный загрузчик/рендерер GLB на чистом WebGL2 (без внешних библиотек).
   Поза — статичная (bind pose), без анимаций. */
const Human=(()=>{
const m4={
 id:()=>[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1],
 mul(a,b){const o=new Array(16);for(let c=0;c<4;c++)for(let r=0;r<4;r++){let s=0;for(let k=0;k<4;k++)s+=a[k*4+r]*b[c*4+k];o[c*4+r]=s}return o},
 trs(t=[0,0,0],q=[0,0,0,1],s=[1,1,1]){const[x,y,z,w]=q,x2=x+x,y2=y+y,z2=z+z,xx=x*x2,xy=x*y2,xz=x*z2,yy=y*y2,yz=y*z2,zz=z*z2,wx=w*x2,wy=w*y2,wz=w*z2;
  return[(1-(yy+zz))*s[0],(xy+wz)*s[0],(xz-wy)*s[0],0,(xy-wz)*s[1],(1-(xx+zz))*s[1],(yz+wx)*s[1],0,(xz+wy)*s[2],(yz-wx)*s[2],(1-(xx+yy))*s[2],0,t[0],t[1],t[2],1]},
 persp(fov,asp,n,f){const t=1/Math.tan(fov/2),r=1/(n-f);return[t/asp,0,0,0,0,t,0,0,0,0,(f+n)*r,-1,0,0,2*f*n*r,0]},
 look(e,c,u){let zx=e[0]-c[0],zy=e[1]-c[1],zz=e[2]-c[2],l=Math.hypot(zx,zy,zz);zx/=l;zy/=l;zz/=l;
  let xx=u[1]*zz-u[2]*zy,xy=u[2]*zx-u[0]*zz,xz=u[0]*zy-u[1]*zx;l=Math.hypot(xx,xy,xz);xx/=l;xy/=l;xz/=l;
  const yx=zy*xz-zz*xy,yy=zz*xx-zx*xz,yz=zx*xy-zy*xx;
  return[xx,yx,zx,0,xy,yy,zy,0,xz,yz,zz,0,-(xx*e[0]+xy*e[1]+xz*e[2]),-(yx*e[0]+yy*e[1]+yz*e[2]),-(zx*e[0]+zy*e[1]+zz*e[2]),1]},
 roty(a){const c=Math.cos(a),s=Math.sin(a);return[c,0,-s,0,0,1,0,0,s,0,c,0,0,0,0,1]},
 inv(m){const a=m,o=new Array(16);
  const a00=a[0],a01=a[1],a02=a[2],a03=a[3],a10=a[4],a11=a[5],a12=a[6],a13=a[7],a20=a[8],a21=a[9],a22=a[10],a23=a[11],a30=a[12],a31=a[13],a32=a[14],a33=a[15];
  const b00=a00*a11-a01*a10,b01=a00*a12-a02*a10,b02=a00*a13-a03*a10,b03=a01*a12-a02*a11,b04=a01*a13-a03*a11,b05=a02*a13-a03*a12,b06=a20*a31-a21*a30,b07=a20*a32-a22*a30,b08=a20*a33-a23*a30,b09=a21*a32-a22*a31,b10=a21*a33-a23*a31,b11=a22*a33-a23*a32;
  let d=b00*b11-b01*b10+b02*b09+b03*b08-b04*b07+b05*b06;d=1/d;
  o[0]=(a11*b11-a12*b10+a13*b09)*d;o[1]=(a02*b10-a01*b11-a03*b09)*d;o[2]=(a31*b05-a32*b04+a33*b03)*d;o[3]=(a22*b04-a21*b05-a23*b03)*d;
  o[4]=(a12*b08-a10*b11-a13*b07)*d;o[5]=(a00*b11-a02*b08+a03*b07)*d;o[6]=(a32*b02-a30*b05-a33*b01)*d;o[7]=(a20*b05-a22*b02+a23*b01)*d;
  o[8]=(a10*b10-a11*b08+a13*b06)*d;o[9]=(a01*b08-a00*b10-a03*b06)*d;o[10]=(a30*b04-a31*b02+a33*b00)*d;o[11]=(a21*b02-a20*b04-a23*b00)*d;
  o[12]=(a11*b07-a10*b09-a12*b06)*d;o[13]=(a00*b09-a01*b07+a02*b06)*d;o[14]=(a31*b01-a30*b03-a32*b00)*d;o[15]=(a20*b03-a21*b01+a22*b00)*d;return o}
};
const CT={5120:Int8Array,5121:Uint8Array,5122:Int16Array,5123:Uint16Array,5125:Uint32Array,5126:Float32Array};
const NC={SCALAR:1,VEC2:2,VEC3:3,VEC4:4,MAT4:16};
let wprog=null,wl=null,wq=null,wtex=null,wbox=null,wgv=null,wgi=null,wgn=0,whs=60,wts=[1/1024,1/1024],city=null;
let gl,prog,loc,parts=[],H=1.8,ready=false,rig=null,jtex=null,sph=null;
const V={sub:(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]],len:a=>Math.hypot(a[0],a[1],a[2]),nrm:a=>{const l=Math.hypot(a[0],a[1],a[2])||1;return[a[0]/l,a[1]/l,a[2]/l]},cross:(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],dot:(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]};
const ap=(m,p)=>[m[0]*p[0]+m[4]*p[1]+m[8]*p[2]+m[12],m[1]*p[0]+m[5]*p[1]+m[9]*p[2]+m[13],m[2]*p[0]+m[6]*p[1]+m[10]*p[2]+m[14]];
// поворот вокруг оси ax на угол ang относительно точки pa (в мировых осях)
function pivotRot(ax,ang,pa){const h=ang/2,s=Math.sin(h),q=[ax[0]*s,ax[1]*s,ax[2]*s,Math.cos(h)],R=m4.trs([0,0,0],q),
 r=[R[0]*pa[0]+R[4]*pa[1]+R[8]*pa[2],R[1]*pa[0]+R[5]*pa[1]+R[9]*pa[2],R[2]*pa[0]+R[6]*pa[1]+R[10]*pa[2]];
 return m4.trs([pa[0]-r[0],pa[1]-r[1],pa[2]-r[2]],q)}
const qa=(ax,ang)=>{const s=Math.sin(ang/2);return[ax[0]*s,ax[1]*s,ax[2]*s,Math.cos(ang/2)]};
const qm=(a,b)=>[a[3]*b[0]+a[0]*b[3]+a[1]*b[2]-a[2]*b[1],a[3]*b[1]-a[0]*b[2]+a[1]*b[3]+a[2]*b[0],a[3]*b[2]+a[0]*b[1]-a[1]*b[0]+a[2]*b[3],a[3]*b[3]-a[0]*b[0]-a[1]*b[1]-a[2]*b[2]];
const QX=a=>qa([1,0,0],a),QY=a=>qa([0,1,0],a),QZ=a=>qa([0,0,1],a);
// поворот кватернионом q вокруг точки pa (в мировых осях модели)
function pivotQ(q,pa){const R=m4.trs([0,0,0],q),r=[R[0]*pa[0]+R[4]*pa[1]+R[8]*pa[2],R[1]*pa[0]+R[5]*pa[1]+R[9]*pa[2],R[2]*pa[0]+R[6]*pa[1]+R[10]*pa[2]];
 return m4.trs([pa[0]-r[0],pa[1]-r[1],pa[2]-r[2]],q)}
function uploadJoints(){gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,jtex);
 gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA32F,4,rig.n,0,gl.RGBA,gl.FLOAT,rig.data);gl.activeTexture(gl.TEXTURE0)}
function buildRig(J,sk,ibm,W){
 const n=sk.joints.length,idx=new Map(),par={},nm={};
 sk.joints.forEach((j,k)=>{idx.set(j,k);nm[J.nodes[j].name]=k});
 J.nodes.forEach((nd,i)=>(nd.children||[]).forEach(c=>par[c]=i));
 rig={n,JMb:sk.joints.map((j,k)=>m4.mul(W[j],Array.from(ibm.subarray(k*16,k*16+16)))),
  jp:sk.joints.map(j=>[W[j][12],W[j][13],W[j][14]]),
  pk:sk.joints.map(j=>idx.has(par[j])?idx.get(par[j]):-1),aim:{},data:new Float32Array(n*16),bind:true,ball:null,wp:null,
  wr:[nm['arm left wrist_53'],nm['arm right wrist_87']]};
 [['arm left shoulder 2_57','arm left elbow_55','L','up'],['arm left elbow_55','arm left wrist_53','L','fore'],
  ['arm right shoulder 2_91','arm right elbow_89','R','up'],['arm right elbow_89','arm right wrist_87','R','fore']]
  .forEach(([a,c,s,k])=>{if(nm[a]!=null&&nm[c]!=null)rig.aim[nm[a]]={c:nm[c],side:s,key:k}});
 rig.JMb.forEach((m,k)=>rig.data.set(m,k*16));
 {const gn=s=>{for(const q in nm)if(q.replace(/_\d+$/,'')===s)return nm[q];return null},G={};
  ['left','right'].forEach(sd=>{const g=G[sd]={th:gn('leg '+sd+' thigh'),kn:gn('leg '+sd+' knee'),an:gn('leg '+sd+' ankle')};
   if(g.th!=null&&g.kn!=null){const d=V.sub(rig.jp[g.kn],rig.jp[g.th]);g.in=-Math.atan2(d[0],-d[1])}});
  G.pel=gn('pelvis');G.su=gn('spine upper');G.sl=gn('spine lower');G.cu=gn('chest upper');G.nl=gn('head neck lower');G.nm=gn('head neck middle');
  G.hair=[1,2,3,4,5,6,7,8].map(i=>gn('hair ponytail 0'+i));rig.G=G}
 jtex=gl.createTexture();gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,jtex);
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.NEAREST);
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
 gl.activeTexture(gl.TEXTURE0);uploadJoints()}
// походка/бег/присед/прыжок/покой: повороты костей в осях модели (+Z вперёд, +X влево), pivot = текущая позиция сустава
function gaitRots(g,R,ex){
 const G=R.G,out=new Array(R.n).fill(null);R.drop=0;if(!G)return out;
 const m=g.mv||0,r=g.rw||0,c=Math.min(1,g.cr||0),a=Math.min(1,g.aw||0),t=g.t||0,ph=g.ph||0,
  A=(.5+.35*r)*(1-.45*c)*(1-a),K=(.95+.65*r)*(1-.3*c)*(1-a),
  tuck=a*(.3+.4*Math.max(0,Math.min(1,(g.vy||0)/6))),thc=.95*c;
 ['left','right'].forEach((sd,i)=>{const L=G[sd];if(!L||L.th==null)return;
  const sn=Math.sin(ph+(i?Math.PI:0)),cs=Math.cos(ph+(i?Math.PI:0)),
   fw=A*sn*m+thc+tuck*.6,kb=K*Math.max(0,cs)*m+2*thc+tuck*1.1+.04*m;
  out[L.th]=qm(QX(-fw),QZ(L.in||0));
  if(L.kn!=null)out[L.kn]=QX(kb);
  if(L.an!=null)out[L.an]=QX((.6+.4*c)*(fw-kb))});
 const tw=.13*(1+.6*r)*m*Math.sin(ph)*(1-a);
 if(G.pel!=null)out[G.pel]=qm(QY(-tw),QZ(.025*Math.sin(t*.8)*(1-m)));
 if(G.sl!=null)out[G.sl]=QY(tw*1.1);
 if(G.su!=null)out[G.su]=QY(tw*.5);
 if(G.cu!=null)out[G.cu]=QX(.014*Math.sin(t*1.9));
 if(G.nm!=null)out[G.nm]=qm(QX(-(ex.lean||0)*.7),QY(.09*Math.sin(t*.6)*(1-m)-.4*tw));
 G.hair.forEach((h,i)=>{if(h!=null)out[h]=QX(.11*Math.sin(t*2.2+i*.55)*(.35+.65*m)+.09*Math.sin(2*ph-i*.5)*m+.05*r*m)});
 R.drop=(R.L||.95)*((1-Math.cos(thc))+.85*(1-Math.cos(Math.min(1.1,A*Math.abs(Math.sin(ph))*m))));
 return out}
// наводим кости рук на заданные направления (ex.pose, смешивание ex.pb) + походка (ex.gait)
function rigUpdate(ex){
 const R=rig;if(!R)return;
 const act=!!(ex.pose&&ex.pb>.001),ga=!!ex.gait;
 if(!act&&!ga){R.ball=null;R.drop=0;if(R.bind)return}
 const GQ=ga?gaitRots(ex.gait,R,ex):null;if(!ga)R.drop=0;
 const D=new Array(R.n).fill(null);
 for(let k=0;k<R.n;k++){
  const Dp=R.pk[k]>=0?D[R.pk[k]]:null;let Dk=Dp;const a=act&&R.aim[k],pa=Dp?ap(Dp,R.jp[k]):R.jp[k];
  if(a){const ca=Dp?ap(Dp,R.jp[a.c]):R.jp[a.c],cur=V.nrm(V.sub(ca,pa)),tg=V.nrm(ex.pose[a.side][a.key]),
   ax=V.cross(cur,tg),s=V.len(ax);
   if(s>1e-5){const ang=Math.atan2(s,V.dot(cur,tg))*ex.pb,Rm=pivotRot([ax[0]/s,ax[1]/s,ax[2]/s],ang,pa);Dk=Dp?m4.mul(Rm,Dp):Rm}}
  else if(GQ&&GQ[k]){const Rm=pivotQ(GQ[k],pa);Dk=Dp?m4.mul(Rm,Dp):Rm}
  D[k]=Dk;R.data.set(Dk?m4.mul(Dk,R.JMb[k]):R.JMb[k],k*16)}
 R.bind=!(act||ga);R.D=D;
 if(act&&R.wr[0]!=null&&R.wr[1]!=null){const w=R.wr.map(k=>D[k]?ap(D[k],R.jp[k]):R.jp[k]);R.wp=w;R.ball=[(w[0][0]+w[1][0])/2,(w[0][1]+w[1][1])/2,(w[0][2]+w[1][2])/2]}
 uploadJoints()}

function b64ToBuf(b64){const bin=atob(b64),u=new Uint8Array(bin.length);for(let i=0;i<bin.length;i++)u[i]=bin.charCodeAt(i);return u.buffer}

function init(canvas){
 gl=canvas.getContext('webgl2',{antialias:true,alpha:false});
 if(!gl)throw new Error('WebGL2 не поддерживается');
 const vs=`#version 300 es
 precision highp float;precision highp sampler2D;
 in vec3 p;in vec3 n;in vec2 t;in vec4 ji;in vec4 jw;uniform mat4 VP,M;uniform float sk;uniform sampler2D jt;out vec3 vn;out vec2 vt;
 mat4 J(float j){int i=int(j+.5);return mat4(texelFetch(jt,ivec2(0,i),0),texelFetch(jt,ivec2(1,i),0),texelFetch(jt,ivec2(2,i),0),texelFetch(jt,ivec2(3,i),0));}
 void main(){vt=t;vec4 q=vec4(p,1.);vec3 nn=n;
  if(sk>.5){mat4 S=jw.x*J(ji.x)+jw.y*J(ji.y)+jw.z*J(ji.z)+jw.w*J(ji.w);q=S*q;nn=mat3(S)*n;}
  vn=mat3(M)*nn;gl_Position=VP*M*q;}`;
 const fs=`#version 300 es
 precision mediump float;in vec3 vn;in vec2 vt;uniform sampler2D tx;uniform vec4 col;uniform float hasTx;out vec4 o;
 void main(){vec4 c=col;if(hasTx>.5)c*=texture(tx,vt);if(c.a<.5)discard;
  vec3 N=normalize(vn);if(!gl_FrontFacing)N=-N;
  vec3 a=pow(c.rgb,vec3(2.2));
  float h=.5+.5*N.y;vec3 L=mix(vec3(.18,.16,.2),vec3(.55,.58,.65),h);
  L+=vec3(1.,.93,.85)*max(dot(N,normalize(vec3(.5,.8,.6))),0.)*.9;
  L+=vec3(1.,.3,.65)*max(dot(N,normalize(vec3(-.6,.3,-.7))),0.)*.45;
  o=vec4(pow(a*L,vec3(1./2.2)),1.);}`;
 const sh=(t,s)=>{const x=gl.createShader(t);gl.shaderSource(x,s);gl.compileShader(x);if(!gl.getShaderParameter(x,gl.COMPILE_STATUS))throw new Error(gl.getShaderInfoLog(x));return x};
 prog=gl.createProgram();gl.attachShader(prog,sh(gl.VERTEX_SHADER,vs));gl.attachShader(prog,sh(gl.FRAGMENT_SHADER,fs));gl.linkProgram(prog);
 if(!gl.getProgramParameter(prog,gl.LINK_STATUS))throw new Error(gl.getProgramInfoLog(prog));
 loc={p:gl.getAttribLocation(prog,'p'),n:gl.getAttribLocation(prog,'n'),t:gl.getAttribLocation(prog,'t'),ji:gl.getAttribLocation(prog,'ji'),jw:gl.getAttribLocation(prog,'jw')};
 ['VP','M','tx','col','hasTx','sk','jt'].forEach(k=>loc[k]=gl.getUniformLocation(prog,k));
 gl.enable(gl.DEPTH_TEST);
 // мир: океан + остров по маске
 {const vsW=`#version 300 es
 precision highp float;precision highp sampler2D;in vec2 q;uniform mat4 VP;uniform sampler2D mk;uniform vec4 box;uniform float hsc,fl;out vec2 wp;
 void main(){wp=q;float h=0.;if(fl<.5){vec2 uv=(q-box.xy)/box.zw;h=textureLod(mk,uv,0.).b*hsc;}gl_Position=VP*vec4(q.x,h,q.y,1.);}`;
 const fsW=`#version 300 es
 precision highp float;in vec2 wp;uniform sampler2D mk;uniform vec3 eye;uniform vec4 box;uniform float time,hsc,fl;uniform vec2 ts;out vec4 o;
 float hs(vec2 p){return fract(sin(dot(p,vec2(127.1,311.7)))*43758.5453);}
 float vn(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);return mix(mix(hs(i),hs(i+vec2(1.,0.)),f.x),mix(hs(i+vec2(0.,1.)),hs(i+vec2(1.,1.)),f.x),f.y);}
 void main(){
  vec2 uv=(wp-box.xy)/box.zw;vec2 m=vec2(0.);
  bool ins=uv.x>=0.&&uv.x<=1.&&uv.y>=0.&&uv.y<=1.;
  if(fl>.5&&ins)discard;
  if(ins)m=texture(mk,uv).rg;
  float d=length(vec3(wp.x-eye.x,eye.y,wp.y-eye.z));
  float nf=1.-smoothstep(40.,300.,d),nm=1.-smoothstep(400.,3000.,d);
  vec3 col;
  if(m.r>.5){
   float n=vn(wp*.01)*.45+vn(wp*.08)*.3*nm+vn(wp*.6)*.15*nf+vn(wp*3.)*.1*nf;
   vec3 grass=mix(vec3(.25,.43,.17),vec3(.4,.57,.24),n);
   vec3 sand=vec3(.87,.79,.57)*(.92+.08*vn(wp*.7)*nf);
   col=mix(sand,grass,smoothstep(.5,.74,m.r));
   float rdm=smoothstep(.3,.45,m.g),cl=smoothstep(.9,.98,m.g)*step(.5,fract((wp.x+wp.y)/9.));
   vec3 asp=vec3(.2,.2,.22)*(.9+.2*vn(wp*1.7)*nf);
   col=mix(col,asp,rdm);col=mix(col,vec3(.9,.78,.3),cl*rdm);
   vec2 e=ts*3.;float hl=texture(mk,uv-vec2(e.x,0.)).b,hr=texture(mk,uv+vec2(e.x,0.)).b,hu=texture(mk,uv-vec2(0.,e.y)).b,hd=texture(mk,uv+vec2(0.,e.y)).b;
   vec2 dw=e*box.zw*2.;vec3 N=normalize(vec3(-(hr-hl)*hsc/dw.x,1.,-(hd-hu)*hsc/dw.y));
   col*=clamp((.4+.8*max(dot(N,normalize(vec3(.5,.8,.6))),0.))/.98,.5,1.3);
  }else{
   float sh=smoothstep(.04,.42,m.g);
   vec3 deep=vec3(.03,.2,.42),shal=vec3(.17,.68,.74);
   col=mix(deep,shal,sh);
   float w=vn(wp*.35+time*vec2(.4,.25))*.6+vn(wp*1.3-time*vec2(.3,.5))*.4;
   col*=.93+.14*mix(.5,w,nf);
   col=mix(col,vec3(.95),smoothstep(.40,.47,m.r)*.85);
  }
  col=mix(col,vec3(.62,.78,.95),1.-exp(-d/14000.));
  o=vec4(col,1.);}`;
 const shw=(t,s)=>{const x=gl.createShader(t);gl.shaderSource(x,s);gl.compileShader(x);if(!gl.getShaderParameter(x,gl.COMPILE_STATUS))throw new Error(gl.getShaderInfoLog(x));return x};
 wprog=gl.createProgram();gl.attachShader(wprog,shw(gl.VERTEX_SHADER,vsW));gl.attachShader(wprog,shw(gl.FRAGMENT_SHADER,fsW));gl.linkProgram(wprog);
 if(!gl.getProgramParameter(wprog,gl.LINK_STATUS))throw new Error(gl.getProgramInfoLog(wprog));
 wl={q:gl.getAttribLocation(wprog,'q')};['VP','mk','eye','box','time','hsc','fl','ts'].forEach(k=>wl[k]=gl.getUniformLocation(wprog,k));
 wq=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,wq);const B=150000;
 gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([-B,-B,B,-B,-B,B,B,B]),gl.STATIC_DRAW)}
 // сфера для снежка
 {const la=10,lo=16,sp=[],si=[];
  for(let i=0;i<=la;i++){const th=i*Math.PI/la;for(let j=0;j<=lo;j++){const f=j*2*Math.PI/lo;sp.push(Math.sin(th)*Math.cos(f),Math.cos(th),Math.sin(th)*Math.sin(f))}}
  for(let i=0;i<la;i++)for(let j=0;j<lo;j++){const a=i*(lo+1)+j,b=a+lo+1;si.push(a,b,a+1,b,b+1,a+1)}
  const mk=(d,t)=>{const b=gl.createBuffer();gl.bindBuffer(t,b);gl.bufferData(t,d,gl.STATIC_DRAW);return b};
  sph={vb:mk(new Float32Array(sp),gl.ARRAY_BUFFER),ub:mk(new Float32Array((la+1)*(lo+1)*2),gl.ARRAY_BUFFER),ib:mk(new Uint32Array(si),gl.ELEMENT_ARRAY_BUFFER),n:si.length}}
}

async function load(b64,opt={}){
 const hide=opt.hide||(()=>false);
 const buf=b64ToBuf(b64),dv=new DataView(buf);
 const jl=dv.getUint32(12,true);
 const J=JSON.parse(new TextDecoder().decode(new Uint8Array(buf,20,jl)));
 const bin=buf.slice(20+jl+8);
 const acc=i=>{const a=J.accessors[i],bv=J.bufferViews[a.bufferView],T=CT[a.componentType],n=NC[a.type],
   off=(bv.byteOffset||0)+(a.byteOffset||0),stride=bv.byteStride||n*T.BYTES_PER_ELEMENT;
   if(stride===n*T.BYTES_PER_ELEMENT)return new T(bin,off,a.count*n);
   const o=new T(a.count*n),src=new DataView(bin);
   for(let k=0;k<a.count;k++)for(let c=0;c<n;c++){const q=off+k*stride+c*T.BYTES_PER_ELEMENT;
    o[k*n+c]=T===Float32Array?src.getFloat32(q,true):T===Uint16Array?src.getUint16(q,true):src.getUint8(q)}
   return o};
 // мировые матрицы узлов
 const W=new Array(J.nodes.length);
 const walk=(i,par)=>{const n=J.nodes[i],l=n.matrix?n.matrix:m4.trs(n.translation,n.rotation,n.scale);W[i]=m4.mul(par,l);(n.children||[]).forEach(c=>walk(c,W[i]))};
 J.scenes[J.scene||0].nodes.forEach(r=>walk(r,m4.id()));
 // текстуры
 const texCache={};
 const getTex=async ti=>{if(texCache[ti])return texCache[ti];
  const T=J.textures[ti],im=J.images[T.source],bv=J.bufferViews[im.bufferView];
  const blob=new Blob([new Uint8Array(bin,bv.byteOffset||0,bv.byteLength)],{type:im.mimeType});
  const bmp=await createImageBitmap(blob,{premultiplyAlpha:'none',colorSpaceConversion:'none'});
  const t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);
  gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,false);gl.pixelStorei(gl.UNPACK_PREMULTIPLY_ALPHA_WEBGL,false);
  gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,bmp);gl.generateMipmap(gl.TEXTURE_2D);
  gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR);
  gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.REPEAT);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.REPEAT);
  bmp.close&&bmp.close();return texCache[ti]=t};
 parts=[];const mn=[1e9,1e9,1e9],mx=[-1e9,-1e9,-1e9];
 for(let ni=0;ni<J.nodes.length;ni++){const nd=J.nodes[ni];if(nd.mesh==null)continue;
  let JM=null;
  if(nd.skin!=null){const sk=J.skins[nd.skin],ibm=acc(sk.inverseBindMatrices);
   if(!rig)buildRig(J,sk,ibm,W);
   JM=sk.joints.map((j,k)=>m4.mul(W[j],Array.from(ibm.subarray(k*16,k*16+16))))}
  for(const pr of J.meshes[nd.mesh].primitives){
   if(pr.mode!=null&&pr.mode!==4)continue;
   const mat=J.materials[pr.material]||{};
   if(hide(mat.name||'',nd.name||''))continue;
   const P=acc(pr.attributes.POSITION),N=pr.attributes.NORMAL!=null?acc(pr.attributes.NORMAL):null,
     UV=pr.attributes.TEXCOORD_0!=null?acc(pr.attributes.TEXCOORD_0):new Float32Array(P.length/3*2);
   const cnt=P.length/3,po=new Float32Array(cnt*3),no=new Float32Array(cnt*3);
   if(JM&&pr.attributes.JOINTS_0!=null){
    const JI=acc(pr.attributes.JOINTS_0),WT=acc(pr.attributes.WEIGHTS_0),wa=J.accessors[pr.attributes.WEIGHTS_0],wn=wa.componentType===5126?1:(wa.componentType===5121?255:65535);
    for(let v=0;v<cnt;v++){const x=P[v*3],y=P[v*3+1],z=P[v*3+2],nx=N?N[v*3]:0,ny=N?N[v*3+1]:1,nz=N?N[v*3+2]:0;let X=0,Y=0,Z=0,A=0,B=0,C=0;
     for(let k=0;k<4;k++){const w=WT[v*4+k]/wn;if(!w)continue;const m=JM[JI[v*4+k]];
      X+=w*(m[0]*x+m[4]*y+m[8]*z+m[12]);Y+=w*(m[1]*x+m[5]*y+m[9]*z+m[13]);Z+=w*(m[2]*x+m[6]*y+m[10]*z+m[14]);
      A+=w*(m[0]*nx+m[4]*ny+m[8]*nz);B+=w*(m[1]*nx+m[5]*ny+m[9]*nz);C+=w*(m[2]*nx+m[6]*ny+m[10]*nz)}
     po.set([X,Y,Z],v*3);const l=Math.hypot(A,B,C)||1;no.set([A/l,B/l,C/l],v*3)}
   }else{const m=W[ni];
    for(let v=0;v<cnt;v++){const x=P[v*3],y=P[v*3+1],z=P[v*3+2],nx=N?N[v*3]:0,ny=N?N[v*3+1]:1,nz=N?N[v*3+2]:0;
     po.set([m[0]*x+m[4]*y+m[8]*z+m[12],m[1]*x+m[5]*y+m[9]*z+m[13],m[2]*x+m[6]*y+m[10]*z+m[14]],v*3);
     const A=m[0]*nx+m[4]*ny+m[8]*nz,B=m[1]*nx+m[5]*ny+m[9]*nz,C=m[2]*nx+m[6]*ny+m[10]*nz,l=Math.hypot(A,B,C)||1;no.set([A/l,B/l,C/l],v*3)}}
   for(let v=0;v<cnt;v++)for(let k=0;k<3;k++){mn[k]=Math.min(mn[k],po[v*3+k]);mx[k]=Math.max(mx[k],po[v*3+k])}
   const idx=pr.indices!=null?acc(pr.indices):Uint32Array.from({length:cnt},(_,i)=>i);
   const mk=(t,d,tgt)=>{const b=gl.createBuffer();gl.bindBuffer(tgt,b);gl.bufferData(tgt,d,gl.STATIC_DRAW);return b};
   const pb=mk(0,po,gl.ARRAY_BUFFER),nb=mk(0,no,gl.ARRAY_BUFFER),ub=mk(0,UV,gl.ARRAY_BUFFER);
   const i32=idx instanceof Uint32Array?idx:Uint32Array.from(idx),ib=mk(0,i32,gl.ELEMENT_ARRAY_BUFFER);
   const pbr=mat.pbrMetallicRoughness||{},bt=pbr.baseColorTexture;
   const part={pb,nb,ub,ib,n:i32.length,tex:bt?await getTex(bt.index):null,col:pbr.baseColorFactor||[1,1,1,1],name:mat.name||''};
   if(JM&&pr.attributes.JOINTS_0!=null&&rig){
    const JI=acc(pr.attributes.JOINTS_0),WT=acc(pr.attributes.WEIGHTS_0),wa=J.accessors[pr.attributes.WEIGHTS_0],wn=wa.componentType===5126?1:(wa.componentType===5121?255:65535),
     jf=new Float32Array(cnt*4),wf=new Float32Array(cnt*4);
    for(let v=0;v<cnt*4;v++){jf[v]=JI[v];wf[v]=WT[v]/wn}
    part.sk=true;part.rb=mk(0,Float32Array.from(P),gl.ARRAY_BUFFER);part.rn=mk(0,N?Float32Array.from(N):no,gl.ARRAY_BUFFER);
    part.jb=mk(0,jf,gl.ARRAY_BUFFER);part.wb=mk(0,wf,gl.ARRAY_BUFFER)}
   parts.push(part)}}
 // нормализуем: ноги на y=0, центр по XZ, рост H
 const sc=H/(mx[1]-mn[1]);
 const model=m4.mul(m4.trs([0,0,0],[0,0,0,1],[sc,sc,sc]),m4.trs([-(mn[0]+mx[0])/2,-mn[1],-(mn[2]+mx[2])/2]));
 if(rig){rig.sc=sc;const G=rig.G;if(G&&G.left&&G.left.th!=null)rig.L=(rig.jp[G.left.th][1]-mn[1])*sc}
 parts.base=model;ready=true;return {height:H,names:parts.map(p=>p.name)}}

// маска острова: img — картинка (R — суша, G — мелководье), W/H — размер в метрах, центр острова = (0,0)
function setWorld(img,W,H,hsc){whs=hsc||60;wts=[1/img.width,1/img.height];wtex=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,wtex);
 gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,false);gl.pixelStorei(gl.UNPACK_PREMULTIPLY_ALPHA_WEBGL,false);
 gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,img);
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR);
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
 wbox=[-W/2,-H/2,W,H];
 {const nx=420,ny=Math.round(420*H/W),v=new Float32Array((nx+1)*(ny+1)*2),ix=new Uint32Array(nx*ny*6);let k=0;
  for(let j=0;j<=ny;j++)for(let i=0;i<=nx;i++){v[k++]=wbox[0]+W*i/nx;v[k++]=wbox[1]+H*j/ny}
  k=0;for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const a=j*(nx+1)+i,b=a+nx+1;ix[k++]=a;ix[k++]=b;ix[k++]=a+1;ix[k++]=a+1;ix[k++]=b;ix[k++]=b+1}
  wgv=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,wgv);gl.bufferData(gl.ARRAY_BUFFER,v,gl.STATIC_DRAW);
  wgi=gl.createBuffer();gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,wgi);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,ix,gl.STATIC_DRAW);wgn=ix.length}}
// город: дома, высотки, пальмы (статичная геометрия)
function setCity(C){
 const PAL=[[1,.62,.78],[.45,.9,.88],[.93,.85,.66],[.96,.96,.94],[.72,.55,.9],[1,.9,.5],[.55,.72,.9],[1,.55,.48]];
 const ROOF=[[.72,.34,.26],[.42,.32,.3],[.3,.38,.5]];
 const mk=col=>({col:[...col,1],p:[],n:[],t:[],i:[]});
 const walls=PAL.map(mk),roofs=ROOF.map(mk),flat=mk([.55,.55,.58]),trunk=mk([.45,.32,.2]),leaf=mk([.12,.5,.16]);
 const quad=(b,a0,a1,a2,a3,n,uv)=>{const o=b.p.length/3;for(const a of[a0,a1,a2,a3]){b.p.push(a[0],a[1],a[2]);b.n.push(n[0],n[1],n[2])}
  const u=uv||[0,0,1,0,1,1,0,1];b.t.push(...u);b.i.push(o,o+1,o+2,o,o+2,o+3)};
 const tri=(b,a0,a1,a2,n,uv)=>{const o=b.p.length/3;for(const a of[a0,a1,a2]){b.p.push(a[0],a[1],a[2]);b.n.push(n[0],n[1],n[2])}
  b.t.push(...(uv||[0,0,1,0,.5,1]));b.i.push(o,o+1,o+2)};
 const nrm=(a,b,c)=>{const ux=b[0]-a[0],uy=b[1]-a[1],uz=b[2]-a[2],vx=c[0]-a[0],vy=c[1]-a[1],vz=c[2]-a[2];let x=uy*vz-uz*vy,y=uz*vx-ux*vz,z=ux*vy-uy*vx;const l=Math.hypot(x,y,z)||1;return[x/l,y/l,z/l]};
 for(const [x,z,w,d,y0,h,ci,t] of C.bld){
  const hx=w/2,hz=d/2,yb=y0,yt=t==1?y0+1.5+h*.62:y0+1.5+h,wb=walls[ci%8],vt=(yt-yb)/3.5;
  // стены (4 грани), текстура окон: 1 повтор = 4 м x 3.5 м
  quad(wb,[x-hx,yb,z+hz],[x+hx,yb,z+hz],[x+hx,yt,z+hz],[x-hx,yt,z+hz],[0,0,1],[0,0,w/4,0,w/4,vt,0,vt]);
  quad(wb,[x+hx,yb,z-hz],[x-hx,yb,z-hz],[x-hx,yt,z-hz],[x+hx,yt,z-hz],[0,0,-1],[0,0,w/4,0,w/4,vt,0,vt]);
  quad(wb,[x+hx,yb,z+hz],[x+hx,yb,z-hz],[x+hx,yt,z-hz],[x+hx,yt,z+hz],[1,0,0],[0,0,d/4,0,d/4,vt,0,vt]);
  quad(wb,[x-hx,yb,z-hz],[x-hx,yb,z+hz],[x-hx,yt,z+hz],[x-hx,yt,z-hz],[-1,0,0],[0,0,d/4,0,d/4,vt,0,vt]);
  if(t!=1){quad(flat,[x-hx,yt,z+hz],[x+hx,yt,z+hz],[x+hx,yt,z-hz],[x-hx,yt,z-hz],[0,1,0]);
   if(h>40){const r=Math.min(w,d)*.15;quad(flat,[x-r,yt+3,z+r],[x+r,yt+3,z+r],[x+r,yt+3,z-r],[x-r,yt+3,z-r],[0,1,0]);}}
  else{const rb=roofs[ci%3],rh=Math.min(w,d)*.32,yr=yt+rh;
   if(w>=d){const A=[x-hx,yt,z+hz],B=[x+hx,yt,z+hz],Cc=[x+hx,yr,z],Dd=[x-hx,yr,z],E=[x+hx,yt,z-hz],F=[x-hx,yt,z-hz];
    quad(rb,A,B,Cc,Dd,nrm(A,B,Cc));quad(rb,E,F,Dd,Cc,nrm(E,F,Dd));
    tri(wb,B,E,Cc,[1,0,0]);tri(wb,F,A,Dd,[-1,0,0])}
   else{const A=[x+hx,yt,z+hz],B=[x+hx,yt,z-hz],Cc=[x,yr,z-hz],Dd=[x,yr,z+hz],E=[x-hx,yt,z-hz],F=[x-hx,yt,z+hz];
    quad(rb,A,B,Cc,Dd,nrm(A,B,Cc));quad(rb,E,F,Dd,Cc,nrm(E,F,Dd));
    tri(wb,B,E,Cc,[0,0,-1]);tri(wb,F,A,Dd,[0,0,1])}}}
 for(const [x,z,y0,h] of C.palms){
  const r=.16,r2=.07,yt=y0+h;
  quad(trunk,[x-r,y0,z+r],[x+r,y0,z+r],[x+r2,yt,z+r2],[x-r2,yt,z+r2],[0,0,1]);quad(trunk,[x+r,y0,z-r],[x-r,y0,z-r],[x-r2,yt,z-r2],[x+r2,yt,z-r2],[0,0,-1]);
  quad(trunk,[x+r,y0,z+r],[x+r,y0,z-r],[x+r2,yt,z-r2],[x+r2,yt,z+r2],[1,0,0]);quad(trunk,[x-r,y0,z-r],[x-r,y0,z+r],[x-r2,yt,z+r2],[x-r2,yt,z-r2],[-1,0,0]);
  const ph=(x*7.31+z*3.17)%6.28;
  for(let k=0;k<7;k++){const a=ph+k*6.283/7,ca=Math.cos(a),sa=Math.sin(a),px=-sa,pz=ca,L=3.4,wd=.55;
   const m=[x+ca*L*.55,yt+.7,z+sa*L*.55],e=[x+ca*L,yt-.9,z+sa*L];
   const A=[x,yt,z],B=[m[0]+px*wd,m[1],m[2]+pz*wd],Cc=[e[0],e[1],e[2]],Dd=[m[0]-px*wd,m[1],m[2]-pz*wd];
   quad(leaf,A,B,Cc,Dd,nrm(A,B,Cc))}}
 // окна
 const cv=document.createElement('canvas');cv.width=cv.height=64;const g=cv.getContext('2d');g.fillStyle='#fff';g.fillRect(0,0,64,64);
 g.fillStyle='#9fb2c8';g.fillRect(0,0,64,5);g.fillStyle='#2b3f58';g.fillRect(9,10,18,38);g.fillRect(37,10,18,38);g.fillStyle='#4b6a8d';g.fillRect(9,10,18,8);g.fillRect(37,10,18,8);
 const wt=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,wt);gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,false);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,cv);gl.generateMipmap(gl.TEXTURE_2D);
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR);
 gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.REPEAT);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.REPEAT);
 const up=(arr,T)=>{const b=gl.createBuffer();gl.bindBuffer(T,b);gl.bufferData(T,arr,gl.STATIC_DRAW);return b};
 city=[];const add=(b,tx)=>{if(!b.i.length)return;city.push({col:b.col,tex:tx?wt:null,pb:up(new Float32Array(b.p),gl.ARRAY_BUFFER),nb:up(new Float32Array(b.n),gl.ARRAY_BUFFER),ub:up(new Float32Array(b.t),gl.ARRAY_BUFFER),ib:up(new Uint32Array(b.i),gl.ELEMENT_ARRAY_BUFFER),n:b.i.length})};
 walls.forEach(b=>add(b,true));[...roofs,flat,trunk,leaf].forEach(b=>add(b,false))}
function drawCity(VP){
 if(!city)return;gl.useProgram(prog);gl.uniformMatrix4fv(loc.VP,false,VP);gl.uniformMatrix4fv(loc.M,false,m4.id());gl.uniform1i(loc.tx,0);gl.uniform1f(loc.sk,0);
 gl.disableVertexAttribArray(loc.ji);gl.disableVertexAttribArray(loc.jw);gl.disable(gl.CULL_FACE);
 for(const c of city){
  gl.bindBuffer(gl.ARRAY_BUFFER,c.pb);gl.enableVertexAttribArray(loc.p);gl.vertexAttribPointer(loc.p,3,gl.FLOAT,false,0,0);
  gl.bindBuffer(gl.ARRAY_BUFFER,c.nb);gl.enableVertexAttribArray(loc.n);gl.vertexAttribPointer(loc.n,3,gl.FLOAT,false,0,0);
  gl.bindBuffer(gl.ARRAY_BUFFER,c.ub);gl.enableVertexAttribArray(loc.t);gl.vertexAttribPointer(loc.t,2,gl.FLOAT,false,0,0);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,c.ib);gl.uniform4fv(loc.col,c.col);gl.uniform1f(loc.hasTx,c.tex?1:0);
  if(c.tex){gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,c.tex)}
  gl.drawElements(gl.TRIANGLES,c.n,gl.UNSIGNED_INT,0)}}
function draw(w,h,pos,yaw,cam,ex){
 ex=ex||{};
 gl.viewport(0,0,w,h);gl.clearColor(.62,.78,.95,1);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
 if(!ready)return;
 rigUpdate(ex);
 const eye=cam.eye,tg=cam.target;
 const VP=m4.mul(m4.persp(cam.fov||.9,w/h,.1,60000),m4.look(eye,tg,[0,1,0]));
 const qx=Math.sin((ex.lean||0)/2),qw=Math.cos((ex.lean||0)/2),rz=Math.sin((ex.roll||0)/2),rw=Math.cos((ex.roll||0)/2),sy=ex.sy||1,sxz=ex.wide||1/Math.sqrt(sy);
 const A=m4.mul(m4.trs([0,0,0],[qx,0,0,qw]),m4.trs([0,0,0],[0,0,rz,rw],[sxz,sy,sxz]));
 if(wtex&&wprog){gl.useProgram(wprog);gl.uniformMatrix4fv(wl.VP,false,VP);gl.uniform3fv(wl.eye,eye);gl.uniform4fv(wl.box,wbox);gl.uniform1f(wl.time,(performance.now()/1000)%1000);
  gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,wtex);gl.uniform1i(wl.mk,0);
  gl.uniform1f(wl.hsc,whs);gl.uniform2fv(wl.ts,wts);
  gl.enable(gl.POLYGON_OFFSET_FILL);gl.polygonOffset(2,2);
  gl.uniform1f(wl.fl,1);gl.bindBuffer(gl.ARRAY_BUFFER,wq);gl.enableVertexAttribArray(wl.q);gl.vertexAttribPointer(wl.q,2,gl.FLOAT,false,0,0);gl.drawArrays(gl.TRIANGLE_STRIP,0,4);
  if(wgv){gl.uniform1f(wl.fl,0);gl.bindBuffer(gl.ARRAY_BUFFER,wgv);gl.vertexAttribPointer(wl.q,2,gl.FLOAT,false,0,0);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,wgi);gl.drawElements(gl.TRIANGLES,wgn,gl.UNSIGNED_INT,0)}
  gl.disable(gl.POLYGON_OFFSET_FILL);gl.disableVertexAttribArray(wl.q)}
 drawCity(VP);
 const M=m4.mul(m4.mul(m4.mul(m4.trs([pos[0],(ex.y||0)-(rig&&rig.drop||0),pos[1]]),m4.roty(yaw)),A),parts.base);
 gl.useProgram(prog);gl.uniformMatrix4fv(loc.VP,false,VP);gl.uniformMatrix4fv(loc.M,false,M);gl.uniform1i(loc.tx,0);gl.uniform1i(loc.jt,1);
 gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,jtex);gl.activeTexture(gl.TEXTURE0);
 gl.disable(gl.CULL_FACE);
 for(const p of parts){
  if(/weapon/i.test(p.name))continue;
  const S=!!p.sk;gl.uniform1f(loc.sk,S?1:0);
  gl.bindBuffer(gl.ARRAY_BUFFER,S?p.rb:p.pb);gl.enableVertexAttribArray(loc.p);gl.vertexAttribPointer(loc.p,3,gl.FLOAT,false,0,0);
  gl.bindBuffer(gl.ARRAY_BUFFER,S?p.rn:p.nb);gl.enableVertexAttribArray(loc.n);gl.vertexAttribPointer(loc.n,3,gl.FLOAT,false,0,0);
  if(S){gl.bindBuffer(gl.ARRAY_BUFFER,p.jb);gl.enableVertexAttribArray(loc.ji);gl.vertexAttribPointer(loc.ji,4,gl.FLOAT,false,0,0);
   gl.bindBuffer(gl.ARRAY_BUFFER,p.wb);gl.enableVertexAttribArray(loc.jw);gl.vertexAttribPointer(loc.jw,4,gl.FLOAT,false,0,0)}
  else{gl.disableVertexAttribArray(loc.ji);gl.disableVertexAttribArray(loc.jw)}
  gl.bindBuffer(gl.ARRAY_BUFFER,p.ub);gl.enableVertexAttribArray(loc.t);gl.vertexAttribPointer(loc.t,2,gl.FLOAT,false,0,0);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,p.ib);
  gl.uniform4fv(loc.col,p.col);gl.uniform1f(loc.hasTx,p.tex?1:0);
  if(p.tex){gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,p.tex)}
  gl.drawElements(gl.TRIANGLES,p.n,gl.UNSIGNED_INT,0)}
 // снежки: в руках и летящие
 if(rig&&rig.wp)rig.wW=rig.wp.map(p=>ap(M,p));
 const balls=[];
 if(ex.ballS>.01&&rig&&rig.ball){const R=ex.ballHand==='R'&&rig.wp,bp=R?rig.wp[1]:rig.ball,off=R?[0,.12,.2]:[0,.3,.45],r=.62*ex.ballS;
  balls.push(m4.mul(M,m4.trs([bp[0]+off[0],bp[1]+off[1],bp[2]+off[2]],[0,0,0,1],[r,r,r])))}
 for(const q of ex.proj||[])balls.push(m4.trs(q.p,[0,0,0,1],[.11,.11,.11]));
 if(balls.length&&sph){
  gl.uniform1f(loc.sk,0);gl.uniform4fv(loc.col,[.96,.98,1,1]);gl.uniform1f(loc.hasTx,0);
  gl.disableVertexAttribArray(loc.ji);gl.disableVertexAttribArray(loc.jw);
  gl.bindBuffer(gl.ARRAY_BUFFER,sph.vb);gl.enableVertexAttribArray(loc.p);gl.vertexAttribPointer(loc.p,3,gl.FLOAT,false,0,0);
  gl.enableVertexAttribArray(loc.n);gl.vertexAttribPointer(loc.n,3,gl.FLOAT,false,0,0);
  gl.bindBuffer(gl.ARRAY_BUFFER,sph.ub);gl.enableVertexAttribArray(loc.t);gl.vertexAttribPointer(loc.t,2,gl.FLOAT,false,0,0);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,sph.ib);
  for(const Mb of balls){gl.uniformMatrix4fv(loc.M,false,Mb);gl.drawElements(gl.TRIANGLES,sph.n,gl.UNSIGNED_INT,0)}}
}
return{init,load,draw,setWorld,setCity,isReady:()=>ready,H,dbg:()=>rig}
})();
