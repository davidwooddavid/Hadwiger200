"""Independent rational arithmetic checks for the small-graph, district and history proofs.

Exponential and logarithm estimates below use explicit Taylor remainder
bounds. These checks do not verify the graph-theoretic arguments.
"""
from fractions import Fraction as F
from math import comb
import json
from pathlib import Path

def exp_positive_bounds(x,n=160):
    x=F(x); assert x>=0 and n+1>x
    term=F(1); total=term
    for j in range(1,n):
        term*=x/j; total+=term
    first=term*x/n
    return total,total+first/(1-x/(n+1))

def exp_negative_bounds(x):
    lo,hi=exp_positive_bounds(x)
    return 1/hi,1/lo

def log_bounds(x,n=100):
    x=F(x); assert x>0
    if x<1:
        lo,hi=log_bounds(1/x,n)
        return -hi,-lo
    if x==1:return F(0),F(0)
    power=0
    while x>=2:x/=2;power+=1
    def reduced(y):
        z=(y-1)/(y+1)
        lo=2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
        tail=2*z**(2*n+1)/((2*n+1)*(1-z*z))
        return lo,lo+tail
    a,b=reduced(x);c,d=reduced(F(2))
    return a+power*c,b+power*d

def exp_negative_lower(x,n=11):
    # Odd alternating partial sum. All calls have0<=x<1.
    x=F(x);assert 0<=x<1 and n%2==1
    term=F(1);total=term
    for j in range(1,n+1):term*=-x/j;total+=term
    return total

def exp_negative_upper(x,n=6):
    x=F(x);assert 0<=x<1 and n%2==0
    term=F(1);total=term
    for j in range(1,n+1):term*=-x/j;total+=term
    return total

rho1=F('.34356');rho2=F('.043966');delta=F(1,10**7)
phi=F(10**6);beta=1+F(1,10**6);L=F('18.627');Q=1029
c=[F(v) for v in ['7.024259','11.027830','9.158144']]
D=[F(v) for v in ['85.55505','568.92417','214.81821']]
eta=[F(v) for v in ['.88831710','.89291339','.89725614']]
zeta=[F(v) for v in ['.94347665','.94545392','.94770013']]
xi=[F(v) for v in ['.09563255','.07417432','.06584477']]
pb=[exp_negative_bounds(v) for v in c]
theta_hi=[(D[0]+delta)*pb[0][1]/2,
          (D[1]+delta)*pb[1][1]/rho1,
          (D[2]+delta)*pb[2][1]]
tau=[rho1/2,rho2/rho1,F(1,9)]
mu=[F(12,266),84/(6973*rho1),1/(729*rho2)]
q=[133,6973];ds=[11,83]
margin=[]
for i in range(3):
    degree=eta[i]*D[i]-(6*(ds[i]+1)+4 if i<2 else (6*730+4)*rho2)
    private=(zeta[i]*(xi[i]-delta)-delta)/2-mu[i]-3*delta
    local=tau[i]-2*theta_hi[i]-xi[i]-4*delta
    assert degree>F(9,10**6) and private>0 and local>0
    assert theta_hi[i]<xi[i]
    assert F(49,16)*(theta_hi[i]+delta)<tau[i]
    margin.append({'degree':str(degree),'private':str(private),
                   'local_lower_decimal':float(local)})
    if i<2:
        pu=pb[i][1]
        assert q[i]*pu<1
        surv=sum((-1)**j*comb(q[i],j)*pu**j for j in range(12))
        retain=sum((-1)**j*F(comb(q[i],j+1),q[i])*pu**j for j in range(12))
        assert surv>eta[i]+delta and retain>zeta[i]
        assert D[i]/5>ds[i]+1
    else:
        pu=pb[i][1];a=Q*pu/(1-rho2*rho2*pu)
        assert exp_negative_lower(a)>eta[i]+delta
        z=Q*pu
        retain=sum((-z)**j/F(__import__('math').factorial(j+1)) for j in range(12))
        assert retain>zeta[i]
        assert D[i]/5>730*rho2

logrho=log_bounds(1/rho2);log9=log_bounds(9);log2=log_bounds(2)
Slo=2*c[0]+rho1*c[1]+rho2*(F(9,8)*(c[2]+2*logrho[0])+F(18,64)*log9[0])
Shi=2*c[0]+rho1*c[1]+rho2*(F(9,8)*(c[2]+2*logrho[1])+F(18,64)*log9[1])
Dbin=18626677
assert Shi<F('18.626458')
assert phi*beta*Shi+phi/5000+1<F('18626676.890')<Dbin
cblo=1-1/phi-exp_negative_upper(L/Dbin)
assert cblo>F('1.68e-11')>F(1,10**11)
bin_coefficient=cblo**2*(phi*beta*c[2])**2/(2*10**8*(L+1))
assert bin_coefficient>F('6e-18')
B1hi=phi*beta*(c[2]+2)/log2[0]+1
assert B1hi<F('1.75e7') and 2*1029*B1hi<F('6e10')
assert c[1]<c[2]+2*log_bounds(1/rho1)[0]
assert 532171*rho2*rho2<1029
assert 6973*rho1*rho1<1029 and 83*rho1<33
assert 729*rho2==F('32.051214')<33

# Uniform-in-u bounds: analytic monotonicity is stated in the audit ledger.
u=F(740);tlo=2**740
assert 1029*(10000*u)**2<tlo
assert (330000*u+1)*10000*u<F(1,10**7)*tlo
assert F(9,10**6)*tlo>600
assert 440*u+4<tlo
assert F(4,15)*u>197
assert log_bounds(20000*u)[1]<17
concentration_rhs=10*1000001**2*(6*10**10)*10**14*(10000*u)**5*17
assert exp_positive_bounds(170,600)[0]>concentration_rhs
assert 5/u+1/(u*log_bounds(20000*u)[0])<F('.007')
assert F(6,35)+1/(7*u)+F(18,5)/u+4/u**2<1
assert exp_positive_bounds(74,300)[0]>u*u
assert F('6e-18')*exp_positive_bounds(74,300)[0]>u*u
assert 4*1029*(10000*u)**2<2**222
assert 2+F(12,5)*u<2**222
assert 2**24>4


# Independent checks of the district and history estimates recorded in A.2.
u=F(740);M=10**16;b=6400
for a,D,eta in [(F('23.1'),26,F(1499,2310)),
                (F('12.55'),15,F(299,5020))]:
    assert D*(1-2/a)-a==eta
    # Bound the square-root error by 0.01067 or 0.00440, respectively.
    first=F('0.01067') if D==26 else F('0.00440')
    assert (a*b)**2*F(2*D,M)<first**2
    second=2*a*D/(M*u)
    assert second<F('2e-16') and first+second<eta/2
    assert F(60*D,M)**2/u<F('6e-15')**2<((eta/2)**2)
    assert a*(a-1)*2**740>M*u
assert F('.06')*u-log_bounds(M*u)[1]>F('.95')
for mu,k,target in [(F('11.54'),F('2.01'),F('10.427')),
                    (F('6.27'),F(2),F('5.021'))]:
    assert 2*target-mu>0
    assert mu*mu-2*mu*k>(2*target-mu)**2
# R_t <= 5001u^4, and both f_t and 1+f_t <= 4.097e13u.
assert (100*u*u+1)*(100*u*u+2)/2<5001*u**4
fco=F('4.097e13')
assert 10**6*6400**2*u+2001<fco*u
assert fco*5001<F('2.049e17')
assert fco*(8*5001+3/u**4)<F('1.845e18')
assert fco*fco*(3*5001+1/u**4)*(2*5001+1/u**4)<F('3.36e35')
ex103=exp_positive_bounds(F('.14')*u,500)
ex148=exp_positive_bounds(F('.2')*u,600)
history=[F('2.049e17')*u**5/ex103[0],
         F('1.845e18')*u**5/ex148[0],
         F('3.36e35')*u**10/ex148[0]]
for upper,negative_log in zip(history,[F('30.70'),F('72.90'),F('.131')]):
    assert upper*exp_positive_bounds(negative_log,400)[1]<1
assert sum(history)<F('.878')
# Each majorant u^r exp(-cu) decreases because r/u<c.
assert 5/u<F('.14') and 10/u<F('.2')
junction=(4*10**16*fco*u*(u+2)+4*fco*u+4*fco*fco*u*u)/ex148[0]
assert junction*exp_positive_bounds(65,400)[1]<1
assert 2/u<F('.2')
# The common base reserve absorbs the Kostochka--Thomason bound for h<=6a0.
assert 740+log_bounds(6)[1]+F(1,10**100)<F(9999,54)**2
assert 2*F('7.506')+F('1.0011')==F('16.0131')<L
# Strengthen the bin-gap certificate to match every printed digit in A.1.
assert cblo>F('1.68407e-11')

out={'column_margins':margin,'S_interval_decimals':[float(Slo),float(Shi)],
     'bin_count_upper_decimal':float(phi*beta*Shi+phi/5000+1),
     'bin_gap_lower_decimal':float(cblo),
     'bin_exponent_coefficient_lower_decimal':float(bin_coefficient),
     'history_majorant_upper_decimals':[float(v) for v in history],
     'junction_majorant_upper_decimal':float(junction),
     'method':'exact rational Taylor/alternating-series bounds; no float assertion'}
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
print('All independent exact small-graph, district and history arithmetic checks passed.')
