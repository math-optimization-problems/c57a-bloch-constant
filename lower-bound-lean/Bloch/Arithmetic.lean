module

@[expose] public section

namespace C57a.Bloch


def Q_BITS : Nat := 36
def Q_NAT : Nat := 68719476736
def Q_INT : Int := 68719476736

def S_BITS : Nat := 52
def S_NAT : Nat := 4503599627370496
def S_INT : Int := 4503599627370496
def QS_SHIFT : Nat := 16
def QS_VAL : Int := 65536
def SC_SHIFT : Nat := 56

def r0Lo52 : Nat := 2600154457184654
def r0Hi52 : Nat := 2600154457184655

def eHalfNum : Nat := 1359140915
def eHalfDen : Nat := 1000000000

def C3Num : Int := 331
def C3Den : Int := 100
def targetNum : Int := 452015
def targetDen : Int := 1000000
def cDen : Int := 10000
def rhoOriginScaled : Int := 4268
def maxK : Nat := 112

@[inline] def divPow2Floor (x : Int) (d : Nat) : Int :=
  match x with
  | .ofNat n => .ofNat (n / d)
  | .negSucc n => .negSucc (n / d)

def SC_DIV : Nat := 72057594037927936

@[inline] def divCeilNat (a b : Nat) : Nat :=
  (a + b - 1) / b

@[inline] def newtonStep (n g : Nat) : Nat :=
  if g == 0 then 0 else (g + (n + g - 1) / g + 1) / 2

@[inline] def normCeil (x y : Int) : Nat :=
  let a := x.natAbs
  let b := y.natAbs
  if a == 0 && b == 0 then 0
  else
    let big := if a ≥ b then a else b
    let sml := if a ≥ b then b else a
    let n := a * a + b * b
    let g0 := big + (sml * sml) / (2 * big) + 1
    let g1 := newtonStep n g0
    let g2 := newtonStep n g1
    let g3 := newtonStep n g2
    newtonStep n g3

theorem r0_bracket_nat :
    3 * r0Lo52 * r0Lo52 < S_NAT * S_NAT ∧ S_NAT * S_NAT < 3 * r0Hi52 * r0Hi52 := by
  decide

theorem target_gt_threshold_nat :
    let lhs := 4 * (452015 * 1000 - 19 * 1000000)
    let rhs := 1000 * 1000000
    lhs * lhs > 3 * rhs * rhs := by
  decide

@[inline] def mulHi52 (a b : Nat) : Nat := (a * b) / S_NAT + 1
@[inline] def mulLo52 (a b : Nat) : Nat := (a * b) / S_NAT

def r0Lo8 : Nat :=
  let r2 := mulLo52 r0Lo52 r0Lo52
  let r4 := mulLo52 r2 r2
  mulLo52 r4 r4

def r0Hi8 : Nat :=
  let r2 := mulHi52 r0Hi52 r0Hi52
  let r4 := mulHi52 r2 r2
  mulHi52 r4 r4

def powHi52 : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, base, n, acc =>
    let acc' := if n % 2 == 1 then mulHi52 acc base else acc
    let base' := mulHi52 base base
    powHi52 f base' (n / 2) acc'

@[inline] def cMulS (wx wy zx zy : Int) : Int × Int :=
  (divPow2Floor (wx * zx - wy * zy) S_NAT, divPow2Floor (wx * zy + wy * zx) S_NAT)

@[inline] def cPow8S (zx zy : Int) : Int × Int :=
  let (x2, y2) := cMulS zx zy zx zy
  let (x4, y4) := cMulS x2 y2 x2 y2
  cMulS x4 y4 x4 y4


structure DualSample where
  lam : Nat
  zx  : Int
  zy  : Int
  ux  : Int
  uy  : Int
  rUb : Nat
deriving Inhabited

structure CapBound where
  c2     : Int
  c3r    : Int
  c3i    : Int
  rhsV20 : Int
  c3rUnc : Int
  rhsUnc : Int
deriving Inhabited

structure MinorantBound where
  cd  : Int
  sd  : Int
  e0  : Int
  p2  : Int
  q2  : Int
  p3  : Int
  q3  : Int
  p2n : Nat
  p3n : Nat
deriving Inhabited

structure BoxRat where
  num : Int
  den : Nat
deriving Inhabited

structure SampleState where
  scLo : Int
  zxS  : Int
  zyS  : Int
  z8x  : Int
  z8y  : Int
  wx   : Int
  wy   : Int

def checkCauchyEntry (k bk : Nat) : Bool :=
  if k < 4 then true
  else
    let lhs := bk * bk * (4 * Nat.pow k k)
    let rhs := Nat.pow (k + 2) (k + 2) * (Q_NAT * Q_NAT)
    decide (rhs ≤ lhs)

def checkCauchyListAux : Nat → List Nat → Bool
  | _, [] => true
  | k, bk :: rest => if checkCauchyEntry k bk then checkCauchyListAux (k + 1) rest else false

def checkCauchyList (bks : List Nat) : Bool :=
  decide (bks.length == maxK + 1) && checkCauchyListAux 0 bks

@[inline] def initOneSample (K : Nat) (pt : DualSample) :
    Bool × SampleState × Nat × Nat × Nat :=
  let z2 := pt.zx.natAbs * pt.zx.natAbs + pt.zy.natAbs * pt.zy.natAbs
  let u2 := pt.ux.natAbs * pt.ux.natAbs + pt.uy.natAbs * pt.uy.natAbs
  let q2 := Q_NAT * Q_NAT
  if !(0 < pt.rUb && pt.rUb < Q_NAT && z2 ≤ pt.rUb * pt.rUb && u2 ≤ q2) then
    (false, ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0)
  else
    let zxS := pt.zx * QS_VAL
    let zyS := pt.zy * QS_VAL
    let (z8x, z8y) := cPow8S zxS zyS
    let z8_2 := z8x.natAbs * z8x.natAbs + z8y.natAbs * z8y.natAbs
    if z8_2 > S_NAT * S_NAT then
      (false, ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0)
    else
      let sNum := q2 - z2
      let scLo : Nat := (pt.lam * sNum) / SC_DIV
      let scHi : Nat := scLo + 1
      let scLoI : Int := Int.ofNat scLo
      let scIntCeil : Nat := scLo / S_NAT + 1
      let rPowHi := powHi52 8 (pt.rUb * 65536) (K + 1) S_NAT
      let omr := Q_NAT - pt.rUb
      let brNum := (K + 3) * Q_NAT * omr + pt.rUb * Q_NAT
      let brCeil := divCeilNat brNum (omr * omr)
      let scR := (scHi * rPowHi) / S_NAT + 1
      let tPt := divCeilNat (scR * brCeil * eHalfNum) eHalfDen
      let st : SampleState := ⟨scLoI, zxS, zyS, z8x, z8y, pt.ux * QS_VAL, pt.uy * QS_VAL⟩
      (true, st, pt.lam, scIntCeil, tPt)

def initSlice (K : Nat) : List DualSample → Bool × List SampleState × Nat × Nat × Nat × Nat
  | [] => (true, [], 0, 0, 0, 0)
  | pt :: rest =>
      let (ok1, st, lam, scI, tPt) := initOneSample K pt
      if !ok1 then (false, [], 0, 0, 0, 0)
      else
        let (ok2, sts, lamR, scR, tR, cntR) := initSlice K rest
        if !ok2 then (false, [], 0, 0, 0, 0)
        else (true, st :: sts, lam + lamR, scI + scR, tPt + tR, cntR + 1)

def initSampleBlocks (K : Nat) :
    List (List DualSample) → Bool × List (List SampleState) × Nat × Nat × Nat × Nat
  | [] => (true, [], 0, 0, 0, 0)
  | blk :: rest =>
      let (ok1, sblk, lam1, sc1, t1, c1) := initSlice K blk
      if !ok1 then (false, [], 0, 0, 0, 0)
      else
        let (ok2, srest, lam2, sc2, t2, c2) := initSampleBlocks K rest
        if !ok2 then (false, [], 0, 0, 0, 0)
        else (true, sblk :: srest, lam1 + lam2, sc1 + sc2, t1 + t2, c1 + c2)

@[inline] def modeErr52 (K mCnt scIntSum : Nat) : Nat :=
  3 * mCnt + 2 * K * scIntSum

def stepSliceBaby : List SampleState → (Int × Int × List SampleState)
  | [] => (0, 0, [])
  | st :: rest =>
      let d1 := divPow2Floor (st.scLo * st.wx) S_NAT
      let d2 := divPow2Floor (st.scLo * (-st.wy)) S_NAT
      let (nwx, nwy) := cMulS st.wx st.wy st.zxS st.zyS
      let (duR, dvR, rest') := stepSliceBaby rest
      (d1 + duR, d2 + dvR, ⟨st.scLo, st.zxS, st.zyS, st.z8x, st.z8y, nwx, nwy⟩ :: rest')

def stepBlocksBaby : List (List SampleState) → (Int × Int × List (List SampleState))
  | [] => (0, 0, [])
  | blk :: rest =>
      let (du1, dv1, blk') := stepSliceBaby blk
      let (du2, dv2, rest') := stepBlocksBaby rest
      (du1 + du2, dv1 + dv2, blk' :: rest')

def advanceSliceGiant : List SampleState → List SampleState
  | [] => []
  | st :: rest =>
      let (nwx, nwy) := cMulS st.wx st.wy st.z8x st.z8y
      ⟨st.scLo, st.zxS, st.zyS, st.z8x, st.z8y, nwx, nwy⟩ :: advanceSliceGiant rest

def advanceBlocksGiant : List (List SampleState) → List (List SampleState)
  | [] => []
  | blk :: rest => advanceSliceGiant blk :: advanceBlocksGiant rest

def dropNat : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropNat n xs

structure CapRes where
  du0    : Int
  du2    : Int
  dv2    : Int
  du3    : Int
  dv3    : Int
  rFin52 : Nat

def capChunk (K errN : Nat) :
    Nat → Nat → List Nat → List (List SampleState) → CapRes
  | 0, _, _, _ => ⟨0, 0, 0, 0, 0, 0⟩
  | n + 1, k, bks, blks =>
      let (du, dv, blks') := stepBlocksBaby blks
      let (bk, bks') := match bks with
        | [] => (0, [])
        | b :: bs => (b, bs)
      let rest := capChunk K errN n (k + 1) bks' blks'
      if k == 0 then { rest with du0 := du }
      else if k == 2 then { rest with du2 := du, dv2 := dv }
      else if k == 3 then { rest with du3 := du, dv3 := dv }
      else if 4 ≤ k && k ≤ K then
        let nrm := normCeil du dv + errN
        { rest with rFin52 := divCeilNat (nrm * bk) Q_NAT + rest.rFin52 }
      else rest

def capLoop (K errN : Nat) :
    Nat → Nat → List Nat → List (List SampleState) → CapRes
  | 0, _, _, _ => ⟨0, 0, 0, 0, 0, 0⟩
  | blkRem + 1, k, bks, baseBlks =>
      let rem := K + 1 - k
      if rem == 0 then ⟨0, 0, 0, 0, 0, 0⟩
      else
        let step := if rem ≥ 8 then 8 else rem
        let cur := capChunk K errN step k bks baseBlks
        if rem ≤ 8 then cur
        else
          let nextBase := advanceBlocksGiant baseBlks
          let rest := capLoop K errN blkRem (k + 8) (dropNat 8 bks) nextBase
          if k == 0 then
            { rest with du0 := cur.du0, du2 := cur.du2, dv2 := cur.dv2, du3 := cur.du3, dv3 := cur.dv3,
                        rFin52 := cur.rFin52 + rest.rFin52 }
          else
            { rest with rFin52 := cur.rFin52 + rest.rFin52 }

def checkCap (bkList : List Nat) (K : Nat) (ptsBlocks : List (List DualSample)) (s : CapBound) : Bool :=
  if K < 4 || K > maxK then false
  else
    let (ok, blks, lamSum, scIntSum, tail52, mCnt) := initSampleBlocks K ptsBlocks
    if !ok then false
    else
      let errN := modeErr52 K mCnt scIntSum
      let nBlocks := (K + 8) / 8
      let acc := capLoop K errN nBlocks 0 bkList blks
      let sSum52 : Int := Int.ofNat (lamSum * 65536)
      let errI : Int := Int.ofNat errN
      let du0Lo : Int := acc.du0 - errI
      let rhsBase52 : Int := sSum52 - du0Lo + Int.ofNat acc.rFin52 + Int.ofNat tail52
      let dc2 := (acc.du2 - s.c2 * QS_VAL).natAbs + errN
      let dc3r := (acc.du3 - s.c3r * QS_VAL).natAbs + errN
      let dc3i := (acc.dv3 - s.c3i * QS_VAL).natAbs + errN
      let c3Err := divCeilNat ((dc3r + dc3i) * 331) 100
      let rhsV20Need52 : Int := rhsBase52 + Int.ofNat (dc2 + c3Err)
      let okV20 := decide (rhsV20Need52 ≤ s.rhsV20 * QS_VAL)
      let a2NormHi := normCeil acc.du2 acc.dv2 + errN
      let rhsUncNeed52 : Int := rhsBase52 + Int.ofNat a2NormHi
      let okUnc :=
        (if s.c3rUnc > 0 then decide (s.c3rUnc * QS_VAL ≤ acc.du3 - errI) else decide (s.c3rUnc == 0)) &&
        decide (rhsUncNeed52 ≤ s.rhsUnc * QS_VAL)
      okV20 && okUnc

@[inline] def objWeight (cd sd : Int) (k : Nat) (rlo rhi : Nat) : Int × Int × Nat :=
  let ampLo := rlo / (k + 1)
  let ampHi := divCeilNat rhi (k + 1)
  let ampMid : Int := Int.ofNat ((ampLo + ampHi) / 2)
  let ampRad : Nat := (ampHi - ampLo + 1) / 2
  let wu := divPow2Floor (ampMid * cd) Q_NAT
  let wv := divPow2Floor (ampMid * sd) Q_NAT
  (wu, wv, ampRad + 2)

structure MinRes where
  du0    : Int
  wu0    : Int
  wErr0  : Nat
  du2    : Int
  dv2    : Int
  wu2    : Int
  wv2    : Int
  wErr2  : Nat
  du3    : Int
  dv3    : Int
  wu3    : Int
  wv3    : Int
  wErr3  : Nat
  rFin52 : Nat
  rHiEnd : Nat

def minChunk (cd sd : Int) (K dErr : Nat) :
    Nat → Nat → Nat → Nat → List Nat → List (List SampleState) → MinRes
  | 0, _, _, rhi, _, _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, rhi⟩
  | n + 1, k, rlo, rhi, bks, blks =>
      let (du, dv, blks') := stepBlocksBaby blks
      let (bk, bks') := match bks with
        | [] => (0, [])
        | b :: bs => (b, bs)
      let (wu, wv, wErr) := objWeight cd sd k rlo rhi
      let rest := minChunk cd sd K dErr n (k + 1) (mulLo52 rlo r0Lo52) (mulHi52 rhi r0Hi52) bks' blks'
      if k == 0 then { rest with du0 := du, wu0 := wu, wErr0 := wErr }
      else if k == 2 then { rest with du2 := du, dv2 := dv, wu2 := wu, wv2 := wv, wErr2 := wErr }
      else if k == 3 then { rest with du3 := du, dv3 := dv, wu3 := wu, wv3 := wv, wErr3 := wErr }
      else if 4 ≤ k && k ≤ K then
        let nrm := normCeil (wu + du) (wv + dv) + wErr + dErr
        { rest with rFin52 := divCeilNat (nrm * bk) Q_NAT + rest.rFin52 }
      else rest

def minLoop (cd sd : Int) (K dErr : Nat) :
    Nat → Nat → Nat → Nat → List Nat → List (List SampleState) → MinRes
  | 0, _, _, rhi, _, _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, rhi⟩
  | blkRem + 1, k, rloBase, rhiBase, bks, baseBlks =>
      let rem := K + 1 - k
      if rem == 0 then ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, rhiBase⟩
      else
        let step := if rem ≥ 8 then 8 else rem
        let cur := minChunk cd sd K dErr step k rloBase rhiBase bks baseBlks
        if rem ≤ 8 then cur
        else
          let nextBase := advanceBlocksGiant baseBlks
          let rest := minLoop cd sd K dErr blkRem (k + 8)
            (mulLo52 rloBase r0Lo8) (mulHi52 rhiBase r0Hi8) (dropNat 8 bks) nextBase
          if k == 0 then
            { rest with
              du0 := cur.du0, wu0 := cur.wu0, wErr0 := cur.wErr0,
              du2 := cur.du2, dv2 := cur.dv2, wu2 := cur.wu2, wv2 := cur.wv2, wErr2 := cur.wErr2,
              du3 := cur.du3, dv3 := cur.dv3, wu3 := cur.wu3, wv3 := cur.wv3, wErr3 := cur.wErr3,
              rFin52 := cur.rFin52 + rest.rFin52 }
          else
            { rest with rFin52 := cur.rFin52 + rest.rFin52 }

def checkMinorant (bkList : List Nat) (K : Nat) (cd sd : Int)
    (ptsBlocks : List (List DualSample)) (s : MinorantBound) : Bool :=
  if K < 4 || K > maxK then false
  else if s.cd != cd || s.sd != sd then false
  else if cd.natAbs * cd.natAbs + sd.natAbs * sd.natAbs > Q_NAT * Q_NAT then false
  else
    let (ok, blks, lamSum, scIntSum, tail52, mCnt) := initSampleBlocks K ptsBlocks
    if !ok then false
    else
      let dErr := modeErr52 K mCnt scIntSum
      let nBlocks := (K + 8) / 8
      let acc := minLoop cd sd K dErr nBlocks 0 r0Lo52 r0Hi52 bkList blks
      let omr0Lo := S_NAT - r0Hi52
      let t0Num := eHalfNum * (K + 3) * acc.rHiEnd * S_NAT
      let t0Den := eHalfDen * (K + 2) * omr0Lo
      let t0_52 := divCeilNat t0Num t0Den
      let p2Mid := acc.wu2 + acc.du2
      let q2Mid := acc.wv2 + acc.dv2
      let p3Mid := acc.wu3 + acc.du3
      let q3Mid := acc.wv3 + acc.dv3
      let ep2 := normCeil (p2Mid - s.p2 * QS_VAL) (q2Mid - s.q2 * QS_VAL) + acc.wErr2 + dErr
      let ep3 := normCeil (p3Mid - s.p3 * QS_VAL) (q3Mid - s.q3 * QS_VAL) + acc.wErr3 + dErr
      let coeffErr52 := ep2 + divCeilNat (ep3 * 331) 100
      let sSum52 : Int := Int.ofNat (lamSum * 65536)
      let e0Lo52 : Int :=
        acc.wu0 + acc.du0 - Int.ofNat (acc.wErr0 + dErr) - sSum52
        - Int.ofNat acc.rFin52 - Int.ofNat t0_52 - Int.ofNat tail52 - Int.ofNat coeffErr52
      let okE0 := decide (s.e0 * QS_VAL ≤ e0Lo52)
      let okN2 := decide (normCeil s.p2 s.q2 ≤ s.p2n)
      let okN3 := decide (normCeil s.p3 s.q3 ≤ s.p3n)
      okE0 && okN2 && okN3


def pythDen : Int := 10000

def circlePoint (q t : Nat) : Int × Int × Nat :=
  let tI : Int := Int.ofNat t
  let d2 : Int := pythDen * pythDen
  let c0 : Int := d2 - tI * tI
  let s0 : Int := 2 * pythDen * tI
  let den : Nat := 100000000 + t * t
  match q % 4 with
  | 0 => (c0, s0, den)
  | 1 => (-s0, c0, den)
  | 2 => (-c0, -s0, den)
  | _ => (s0, -c0, den)

def checkTanFnAux (tanFn : Nat → Nat) : Nat → Bool
  | 0 => decide (tanFn 0 == 0)
  | i + 1 => decide (tanFn i < tanFn (i + 1)) && checkTanFnAux tanFn i

def checkTanFn (tanFn : Nat → Nat) : Bool :=
  decide (tanFn 90 == 10000) && checkTanFnAux tanFn 90

def gridPoint (tanFn : Nat → Nat) (j : Nat) : Int × Int × Nat :=
  let jMod := j % 360
  circlePoint (jMod / 90) (tanFn (jMod % 90))

@[inline] def linMinQ (c : Int) (xL xH : BoxRat) : Int :=
  let p1 := c * xL.num
  let p2 := c * xH.num
  let mn := if p1 ≤ p2 then p1 else p2
  let d : Int := Int.ofNat xL.den
  if mn ≥ 0 then mn / d else -(((-mn) + d - 1) / d)

@[inline] def boxMaxAbsQ (xL xH : BoxRat) : Nat :=
  let m := max xL.num.natAbs xH.num.natAbs
  divCeilNat (m * Q_NAT) xL.den

def evalMinorantOnBox (m : MinorantBound) (conj : Bool) (cx cy : Int)
    (ux uy : Int) (den : Nat) (a2L a2H u3L u3H v3L v3H : BoxRat) : Int :=
  let dI : Int := Int.ofNat den
  let scaleS (num : Int) (dn : Int) : Int :=
    if num ≥ 0 then (num * S_INT) / dn else -(((-num) * S_INT + dn - 1) / dn)
  let c1 := scaleS ux dI
  let s1 := scaleS uy dI
  let d2 := dI * dI
  let c2 := scaleS (ux * ux - uy * uy) d2
  let s2 := scaleS (2 * ux * uy) d2
  let d3 := d2 * dI
  let c3 := scaleS (ux * (ux * ux - 3 * uy * uy)) d3
  let s3 := scaleS (uy * (3 * ux * ux - uy * uy)) d3
  let cd := m.cd
  let sd := if conj then -m.sd else m.sd
  let p2 := m.p2
  let q2 := if conj then -m.q2 else m.q2
  let p3 := m.p3
  let q3 := if conj then -m.q3 else m.q3
  let Aa2_lo := divPow2Floor (p2 * c2 + q2 * s2) S_NAT
  let Au3_lo := divPow2Floor (p3 * c3 + q3 * s3) S_NAT
  let Av3_lo := divPow2Floor (-p3 * s3 + q3 * c3) S_NAT
  let okSlack :=
    decide (p2.natAbs + q2.natAbs ≤ S_NAT) &&
    decide (p3.natAbs + q3.natAbs ≤ S_NAT)
  if !okSlack then -Q_INT * 100
  else
    let ctd := divPow2Floor (c1 * cd - s1 * sd) S_NAT
    let std := divPow2Floor (s1 * cd + c1 * sd) S_NAT
    let cTermNum := cx * ctd + cy * std + 3 * (cx.natAbs + cy.natAbs)
    let cTermHi : Int :=
      if cTermNum ≥ 0 then (cTermNum + cDen - 1) / cDen else -((-cTermNum) / cDen)
    let tA2 := linMinQ Aa2_lo a2L a2H - 2
    let tU3 := linMinQ Au3_lo u3L u3H - 7
    let tV3 := linMinQ Av3_lo v3L v3H - 7
    m.e0 + tA2 + tU3 + tV3 - cTermHi

def checkSingleArc (tanFn : Nat → Nat) (minFn : Nat → MinorantBound) (nMins : Nat)
    (cx cy : Int) (a2L a2H u3L u3H v3L v3H : BoxRat)
    (st a2MaxQ a3MaxQ cNormQ : Nat) (targetHiQ : Int) (idx mc : Nat) : Bool :=
  let ri := mc / 2
  let conj := (mc % 2) == 1
  if ri ≥ nMins then false
  else
    let m := minFn ri
    let j0 := idx * st
    let j1 := (idx + 1) * st
    let (u0x, u0y, d0) := gridPoint tanFn j0
    let (u1x, u1y, d1) := gridPoint tanFn j1
    let dd : Int := Int.ofNat (d0 * d1)
    let dot : Int := u0x * u1x + u0y * u1y
    if dot ≤ 0 || dd ≤ dot then false
    else
      let t2Num : Nat := (dd - dot).toNat
      let t2Den : Nat := (dd + dot).toNat
      let k2Q : Nat :=
        cNormQ +
        divCeilNat (4 * a2MaxQ * m.p2n) Q_NAT +
        divCeilNat (9 * a3MaxQ * m.p3n) Q_NAT
      let penQ : Int := Int.ofNat (divCeilNat (k2Q * t2Num) (2 * t2Den))
      let v0 := evalMinorantOnBox m conj cx cy u0x u0y d0 a2L a2H u3L u3H v3L v3H
      let v1 := evalMinorantOnBox m conj cx cy u1x u1y d1 a2L a2H u3L u3H v3L v3H
      let vmin := if v0 ≤ v1 then v0 else v1
      decide (vmin - penQ ≥ targetHiQ)

def checkArcSlice (tanFn : Nat → Nat) (minFn : Nat → MinorantBound) (nMins : Nat)
    (cx cy : Int) (a2L a2H u3L u3H v3L v3H : BoxRat)
    (st a2MaxQ a3MaxQ cNormQ : Nat) (targetHiQ : Int) : Nat → List Nat → Bool
  | _, [] => true
  | idx, mc :: rest =>
      if checkSingleArc tanFn minFn nMins cx cy a2L a2H u3L u3H v3L v3H
          st a2MaxQ a3MaxQ cNormQ targetHiQ idx mc then
        checkArcSlice tanFn minFn nMins cx cy a2L a2H u3L u3H v3L v3H
          st a2MaxQ a3MaxQ cNormQ targetHiQ (idx + 1) rest
      else false

def checkArcBlocks (tanFn : Nat → Nat) (minFn : Nat → MinorantBound) (nMins : Nat)
    (cx cy : Int) (a2L a2H u3L u3H v3L v3H : BoxRat)
    (st a2MaxQ a3MaxQ cNormQ : Nat) (targetHiQ : Int) :
    Nat → Nat → List (List Nat) → Bool
  | cur, targetEnd, [] => decide (cur == targetEnd)
  | cur, targetEnd, blk :: rest =>
      if checkArcSlice tanFn minFn nMins cx cy a2L a2H u3L u3H v3L v3H
          st a2MaxQ a3MaxQ cNormQ targetHiQ cur blk then
        checkArcBlocks tanFn minFn nMins cx cy a2L a2H u3L u3H v3L v3H
          st a2MaxQ a3MaxQ cNormQ targetHiQ (cur + blk.length) targetEnd rest
      else false

def checkLeafBox (tanFn : Nat → Nat) (minFn : Nat → MinorantBound) (nMins : Nat)
    (cx cy stride : Int) (blocks : List (List Nat))
    (a2L a2H u3L u3H v3L v3H : BoxRat) : Bool :=
  if !(stride == 1 || stride == 2 || stride == 4) then false
  else if cx * cx + cy * cy ≥ rhoOriginScaled * rhoOriginScaled then false
  else
    let st := stride.toNat
    let nArcs := 360 / st
    let a2MaxQ := boxMaxAbsQ a2L a2H
    let u3MaxQ := boxMaxAbsQ u3L u3H
    let v3MaxQ := boxMaxAbsQ v3L v3H
    let a3MaxQ := normCeil (Int.ofNat u3MaxQ) (Int.ofNat v3MaxQ)
    let cNormQ := divCeilNat (normCeil cx cy * Q_NAT) cDen.toNat
    let targetHiQ : Int := Int.ofNat (divCeilNat (targetNum.toNat * Q_NAT) targetDen.toNat)
    checkArcBlocks tanFn minFn nMins cx cy a2L a2H u3L u3H v3L v3H
      st a2MaxQ a3MaxQ cNormQ targetHiQ 0 nArcs blocks

def checkPrunedBox (capFn : Nat → CapBound) (nCaps capIdx : Nat) (su sv : Int)
    (a2L a2H u3L u3H v3L v3H : BoxRat) : Bool :=
  if capIdx ≥ nCaps || !((su == 1 || su == -1) && (sv == 1 || sv == -1)) then false
  else
    let cap := capFn capIdx
    let c2 := cap.c2
    let c3r := if su == 1 then cap.c3r else -cap.c3r
    let c3i := if sv == 1 then cap.c3i else -cap.c3i
    let lhs := linMinQ c2 a2L a2H + linMinQ c3r u3L u3H + linMinQ c3i v3L v3H
    decide (cap.rhsV20 < lhs)

def checkA3Cap (capFn : Nat → CapBound) (nCaps a3Idx : Nat) : Bool :=
  if a3Idx ≥ nCaps then false
  else
    let c := capFn a3Idx
    decide (0 < c.c3rUnc) && decide (c.rhsUnc * C3Den < c.c3rUnc * C3Num)

def checkOriginRadius (minFn : Nat → MinorantBound) (nMins origIdx : Nat) : Bool :=
  if origIdx ≥ nMins then false
  else
    let m := minFn origIdx
    if m.cd != Q_INT || m.sd != 0 then false
    else
      let c3p3 : Int := Int.ofNat (divCeilNat (m.p3n * 331) 100)
      let rhoQ : Int := m.e0 - Int.ofNat m.p2n - c3p3
      decide (rhoOriginScaled * Q_INT ≤ rhoQ * cDen)

end C57a.Bloch
