#!/usr/bin/env python3
"""Exact rational certificate accompanying main.tex (the 200/219 version).

Checks the revised extraction range, recursive and final assembly parameters,
projective-plane loads, entry margins, child domains, rounding reserves,
initial hosts, junction inequalities, and final uniform constants.
All terminating decimals are interpreted as exact rational numbers.
The graph-theoretic lemmas and monotonicity arguments are proved in the paper.
This program is a numerical certificate, not a formal proof verifier.

Run with Python 3. No third-party packages are required.
The script writes hadwiger-200-check.json beside itself.
With --check-tex, it checks main.tex in this directory or its parent.
"""
from fractions import Fraction as F
from pathlib import Path
import json
from itertools import product, combinations

X=F('18.628'); RATIO=F('13.5'); NMIN=10**10
EPS=F(1,10**6)
REC=['000','001','010','011','10','110','111']
FINAL=['0000','0001','0010','0011','010','0110','0111',
       '100','1010','1011','110','1110','1111']
REC_SIGMA={'000':39,'001':30,'010':39,'011':30,'10':50,'110':38,'111':30}
FINAL_SIGMA={'0000':25,'0001':19,'0010':25,'0011':19,'010':31,
             '0110':24,'0111':18,'100':31,'1010':24,'1011':18,
             '110':31,'1110':24,'1111':18}

def loss(q, theta, sigma=None):
    """Loss divided by a (recursive) or t (final)."""
    q=F(q); theta=F(theta)
    if sigma is None: return 2*q
    if sigma == 0: return F(5,2)*q
    A=F(sigma,2*(sigma-1))
    D=A*A/(2*(1-A))
    return (2+A/2)*q+A*theta-D*theta*theta/q+EPS*theta

def tree_costs(leaves, theta, profiles):
    """Output connectivity: 2 for an internal child, 4+b for a leaf.
    A zero profile denotes global list extraction; None denotes ordinary.
    """
    costs={'':F(0)}; qs={}; sigmas={}
    prefixes=sorted({w[:i] for w in leaves for i in range(len(w))},
                    key=lambda w:(len(w),w))
    for v in prefixes:
        for bit in '01':
            w=v+bit
            assert w in leaves or w in prefixes
            q=F(4+int(bit)) if w in leaves else F(2)
            sig=profiles.get(w,0) if profiles else None
            costs[w]=costs[v]+X*theta+loss(q,theta,sig)+int(bit)
            qs[w]=q;sigmas[w]=sig
    return costs,qs,sigmas

def rational_text(q):
    q=F(q)
    return str(q.numerator) if q.denominator==1 else f'{q.numerator}/{q.denominator}'

def inspect_tree(kind,C,V,leaves,theta,profiles,initial_loss,loads):
    costs,qs,sigmas=tree_costs(leaves,theta,profiles)
    entry=[]; district=[]; cap=[]; slopes=[]
    for w,q in qs.items():
        v=w[:-1];sig=sigmas[w]
        pre=(C-initial_loss-costs[v]) if kind=='recursive' else X+V-costs[v]
        nu=F(sig+2) if sig else F(4)
        entry.append(pre-X*theta-nu*q)
        district.append(pre-X*theta-loss(q,theta,sig)-(1+F('52.001')*theta))
        if sig:
            assert F(3,2)<=q/theta<=8 # at worst theta=2 recursively
            assert q<=8 # also upper bound at theta=1
            A=F(sig,2*(sig-1));D=A*A/(2*(1-A))
            slope=A-2*D*theta/q
            assert slope>0 # loss increasing in theta throughout [1,2].
            slopes.append(slope)
        if w in leaves:
            available=(C-initial_loss-costs[w]) if kind=='recursive' else X+V-costs[w]
            cap.append(available-X*theta-C*loads[w])
    assert min(entry)>1/F(NMIN)
    assert min(district)>1/F(NMIN)
    assert min(cap)>0 if kind=='recursive' else min(cap)>=0
    radius=F(3 if kind=='recursive' else 4,NMIN)
    for u in loads.values():
        lo=u-radius;hi=u+radius
        assert 0<lo<hi<1
        assert lo>F(1,3) if kind=='recursive' else lo>F(1,4)
        assert (2 if kind=='recursive' else 1)<6*lo
        assert 4-hi>hi # m >= child order
        assert 4-lo<=4 # m/a_parent <=4 <=4 theta, since theta>=1
        assert 4/lo-1<RATIO
    if kind=='recursive':
        assert min(cap)>3*C/NMIN # absorption of integer rounding in child order
    # In final construction the 2000 reserve absorbs rounding at <=4 labels.
    else:
        assert 4*C<2000
    return {'input_margin':rational_text(min(entry)),
            'district_margin':rational_text(min(district)),
            'capacity_margin':rational_text(min(cap)),
            'minimum_load':rational_text(min(loads.values())),
            'maximum_load':rational_text(max(loads.values())),
            'maximum_m_over_a':rational_text(4/min(loads.values())-1),
            'loads':{w:rational_text(loads[w]) for w in leaves},
            'load_decimals':{w:float(loads[w]) for w in leaves},
            'profiles':sigmas,
            'entry_margins':{w:rational_text(((C-initial_loss-costs[w[:-1]]) if kind=='recursive' else X+V-costs[w[:-1]])-X*theta-(sigmas[w]+2 if sigmas[w] else 4)*qs[w]) for w in qs},
            'district_margins':{w:rational_text(((C-initial_loss-costs[w[:-1]]) if kind=='recursive' else X+V-costs[w[:-1]])-X*theta-loss(qs[w],theta,sigmas[w])-(1+F('52.001')*theta)) for w in qs}}

# Coarse extraction bound used to ensure the template parameter m is nonnegative.
# A_sigma <= 9/16, D_sigma >= 0 and h/k <= 2/3 imply E_sigma(k,h) < 3k.
assert 2+F(9,32)+F(3,8)+F(2,3)*EPS<3
assert min(REC_SIGMA.values())>=9 and min(FINAL_SIGMA.values())>=9

def verify_incidence(q, loads):
    """Check both projective planes and the exact assigned point loads."""
    representatives=set()
    for v in product(range(q),repeat=3):
        first=next((a for a in v if a),None)
        if first is None:
            continue
        inv=pow(first,-1,q)
        representatives.add(tuple(a*inv % q for a in v))
    points=sorted(representatives)
    lines=[tuple(i for i,p in enumerate(points)
                 if sum(a*b for a,b in zip(p,n)) % q==0)
           for n in points]
    assert len(points)==len(lines)==q*q+q+1
    assert all(len(line)==q+1 for line in lines)
    assert all(sum(i in line for line in lines)==q+1 for i in range(len(points)))
    assert all(sum(i in line and j in line for line in lines)==1
               for i,j in combinations(range(len(points)),2))
    values=list(loads.values())
    assert len(values)==len(points) and sum(values)==q+1
    weights=[(sum(values[i] for i in line)-1)/q for line in lines]
    assert min(weights)>0 and sum(weights)==1
    assert all(sum(w for w,line in zip(weights,lines) if i in line)==values[i]
               for i in range(len(points)))
    raw=[w*NMIN for w in weights]
    counts=[a.numerator//a.denominator for a in raw]
    remain=NMIN-sum(counts)
    order=sorted(range(len(lines)),key=lambda i:raw[i]-counts[i],reverse=True)
    for i in order[:remain]:
        counts[i]+=1
    assert sum(counts)==NMIN
    assert all(abs(n-a)<1 for n,a in zip(counts,raw))
    assert all(abs(sum(n for n,line in zip(counts,lines) if i in line)
                   -values[i]*NMIN)<=q+1 for i in range(len(points)))

CERT={}
for colour,C,profiles_rec,profiles_final,initial_loss,bound in [
  ('ordinary',F('288.604'),None,None,F(7,2),F('199.412')),
  ('list',F('306.589'),REC_SIGMA,FINAL_SIGMA,F(10),F('218.784'))]:
    rec_costs,_,_=tree_costs(REC,F(2),profiles_rec)
    omega={w:initial_loss+2*X+rec_costs[w] for w in REC}
    rec_slack=4*C-sum(omega.values())
    assert rec_slack>0
    u={w:(C-omega[w]-rec_slack/7)/C for w in REC}
    assert sum(u.values())==3
    final_costs,_,_=tree_costs(FINAL,F(1),profiles_final)
    Z=(4*C+sum(final_costs[w] for w in FINAL))/13
    v={w:(Z-final_costs[w])/C for w in FINAL}
    assert sum(v.values())==4
    verify_incidence(2,u)
    verify_incidence(3,v)
    rec_data=inspect_tree('recursive',C,C,REC,F(2),profiles_rec,initial_loss,u)
    final_data=inspect_tree('final',C,Z,FINAL,F(1),profiles_final,initial_loss,v)
    # General group-woven domain a<=h<=6a, a<=m<=min(4h,13.5a).
    # Junction case j=h, and case j>h respectively.
    jh=X+C/6-4-30
    jbig=C-30-RATIO*(F('23.5')-X/4)
    assert jh>0 and jbig>30/F(NMIN)
    assert C-initial_loss>112+176/F(NMIN)
    assert X+Z>112+176/F(NMIN)
    # Same deletion bounds as source: m<=4h keeps density <=6h.
    assert 2*6+F('1.0011')<F('18.627')
    H=F(0) if colour=='ordinary' else loss(F(4),F(1),51)
    M=X+Z+H
    assert M==({'ordinary':F(324044,1625),'list':F(52148588934125863,238357119000000)}[colour])
    if colour=='ordinary':
        assert 2*M/27>4
        assert C-2>75
        assert 2*(C-2)/27-F(3,2)>4
        assert C-2-1-F(3,2)>4
    else:assert M>4*(51+2)+1/F(NMIN)
    # e^-20<2061154/10^15, verified by its Taylor lower bound.
    # Prove the claimed rational upper bound without floating point exponentials.
    series=sum(F(20)**k/F(__import__('math').factorial(k)) for k in range(100))
    exp_tail_bound=F(2061154,10**15)
    assert series*exp_tail_bound>1
    uniform_error=10001*exp_tail_bound
    assert M+uniform_error<bound
    data={'C':rational_text(C),'Z':rational_text(Z),
          'H':rational_text(H),'M':rational_text(M),'M_decimal':float(M),
          'uniform_bound':rational_text(bound),'domain_ratio':rational_text(RATIO),
          'recursive_surplus':rational_text(rec_slack),
          'sum_omega':rational_text(sum(omega.values())),
          'sum_final_costs':rational_text(sum(final_costs[w] for w in FINAL)),
          'four_C':rational_text(4*C),
          'junction_j_equals_h_margin':rational_text(jh),
          'junction_j_greater_h_margin':rational_text(jbig),
          'recursive':rec_data,'final':final_data}
    CERT[colour]=data
    print(colour, 'C=',float(C),'Z=',float(Z),'H=',float(H),
          'M=',float(M),'uniform bound=',float(bound))
    for name,d in [('recursive',rec_data),('final',final_data)]:
        print(' ',name,'input=',float(F(d['input_margin'])),
              'district=',float(F(d['district_margin'])),
              'capacity=',float(F(d['capacity_margin'])),
              'load range=',(float(F(d['minimum_load'])),float(F(d['maximum_load']))),
              'max m/a=',float(F(d['maximum_m_over_a'])))
    print(' junction margins',float(jh),float(jbig))

def exp_lower(q,terms=100):
    term=F(1); value=term
    for k in range(1,terms):
        term*=q/k; value+=term
    return value
assert exp_lower(F(11))>45001
assert 180*F(45001,45000)==F('180.004')
assert F(333,100)**2>11
assert 18*F(333,100)+1<61
assert F('180.004')<F('199.412')<200
assert F('218.784')<219

# Every rounded numerical interval and lower bound displayed in the
# grouped-assembly appendix is checked in the direction used in the proof.
DISPLAY={
 'ordinary': {'recursive':('0.39874','0.55556','143.33','48.33','0.0005714'),
              'final':('0.27813','0.37387','89.89','46.89','0')},
 'list': {'recursive':('0.39942','0.55138','8.07','55.71','0.0005381'),
          'final':('0.27850','0.37290','9.43','52.01','0')},
}
for colour, trees in DISPLAY.items():
    for tree, (lo,hi,entry,district,capacity) in trees.items():
        d=CERT[colour][tree]
        assert F(lo)<F(d['minimum_load'])<F(d['maximum_load'])<F(hi)
        assert F(d['input_margin'])>F(entry)
        assert F(d['district_margin'])>F(district)
        if tree=='recursive': assert F(d['capacity_margin'])>F(capacity)
        else: assert F(d['capacity_margin'])==F(capacity)==0
        radius=F(3 if tree=='recursive' else 4,NMIN)
        assert 4/(F(d['minimum_load'])-radius)-1<F('13.382')
        if tree=='final':
            assert F(d['minimum_load'])-radius>F('0.2781')
            assert F(d['maximum_load'])+radius<F('0.3739')
            assert F(d['minimum_load'])-F(4)/F('14.5')>F('0.0022')
    assert F(CERT[colour]['junction_j_equals_h_margin'])>32
assert F(CERT['ordinary']['sum_omega'])==54*X+F('148.5')
assert F(CERT['ordinary']['sum_final_costs'])==49*X+283

if __name__=='__main__':
    import sys
    if '--check-tex' in sys.argv:
        script_dir=Path(__file__).resolve().parent
        tex_paths=[script_dir/'main.tex',script_dir.parent/'main.tex']
        tex_path=next((p for p in tex_paths if p.is_file()),None)
        if tex_path is None:
            raise SystemExit('--check-tex requires main.tex beside the script or in its parent directory.')
        tex=tex_path.read_text()
        appendix=tex[tex.index(r'\label{app:groupedparameters}'):
                     tex.index(r'\label{app:uniformisation}')]
        required=[
          r'(7/2,288.604)',r'(10,306.589)',
          r'\dfrac{16933670581}{4495333500000}',
          r'(0.39874,0.55556)',r'(0.39942,0.55138)',
          r'(0.27813,0.37387)',r'(0.27850,0.37290)',
          r'\text{recursive district entry}&48.33&55.71',
          r'\text{recursive extraction entry}&143.33&8.07',
          r'\text{recursive capacity margin}&0.0005714&0.0005381',
          r'\text{final district entry}&46.89&52.01',
          r'\text{final extraction entry}&89.89&9.43',
          r'\text{final capacity margin before rounding}&0&0',
          r'49x+283',r'54x+148.5',r'1154.416',r'1226.356',
          r'\frac{324044}{1625}',
          r'\frac{52148588934125863}{238357119000000}',
          r'\frac{463718799}{49000000}',
        ]
        for phrase in required:
            assert phrase in appendix, ('missing checked appendix value',phrase)
        assert r'\max\{180.004,M+10001e^{-20}\}' in tex
        assert r'\chi(G)\leqslant199.412' in tex
        assert r'\chi_\ell(G)\leqslant218.784' in tex
        assert 'hadwiger-200-check.py' in tex
        for obsolete in ['302.979','314.468','680463','156574681189',
                         '209.374','227.249174','227.250','0.399<u_w']:
            assert obsolete not in tex, ('obsolete numerical claim',obsolete)
        # Read the two actual displayed reservation tables and compare them
        # with the profiles used above, not merely with a second code table.
        import re
        tables=re.findall(r'\\begin\{array\}\{c\|l\}(.*?)\\end\{array\}',appendix,re.S)
        assert len(tables)==2
        for table,expected in zip(tables,[REC_SIGMA,FINAL_SIGMA]):
            found={}
            for sigma,words in re.findall(r'\n\s*(\d+)&([^\n]*)',table):
                for word in re.findall(r'\b[01]+\b',words):
                    assert word not in found
                    found[word]=int(sigma)
            assert found==expected,(found,expected)
        print('Manuscript numerical claims and both reservation tables match the certificate.')
    dest=Path(__file__).with_name('hadwiger-200-check.json')
    dest.write_text(json.dumps(CERT,indent=2)+'\n')
    print('All exact rational checks passed. Certificate:',dest)
