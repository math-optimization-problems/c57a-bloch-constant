module

public import Bloch.GeometrySoundness
public import Bloch.Shards.CapShard_0001
public import Bloch.Shards.MinShard_0001
public import Bloch.Shards.MinShard_0002
public import Bloch.Shards.MinShard_0003
public import Bloch.Shards.MinShard_0004
public import Bloch.Shards.MinShard_0005
public import Bloch.Shards.MinShard_0006
public import Bloch.Shards.MinShard_0007
public import Bloch.Shards.MinShard_0008
public import Bloch.Shards.LeafShard_0001
public import Bloch.Shards.LeafShard_0002
public import Bloch.Shards.LeafShard_0003
public import Bloch.Shards.LeafShard_0004

@[expose] public section

namespace C57a.Bloch

theorem allMinsValid : ∀ i, i < nMins → ∃ K cd sd ptsBlks, checkMinorant bkTable K cd sd ptsBlks (minLookup i) = true := by
  intro i hi; unfold nMins at hi
  if h4 : i < 112 then
    if h2 : i < 56 then
      if h1 : i < 28 then exact minShardValid_0001 i (by omega) h1
      else exact minShardValid_0002 i (by omega) h2
    else
      if h3 : i < 84 then exact minShardValid_0003 i (by omega) h3
      else exact minShardValid_0004 i (by omega) h4
  else
    if h6 : i < 168 then
      if h5 : i < 140 then exact minShardValid_0005 i (by omega) h5
      else exact minShardValid_0006 i (by omega) h6
    else
      if h7 : i < 196 then exact minShardValid_0007 i (by omega) h7
      else exact minShardValid_0008 i (by omega) hi

structure DomainBox where
  a2L : BoxRat
  a2H : BoxRat
  u3L : BoxRat
  u3H : BoxRat
  v3L : BoxRat
  v3H : BoxRat
  deriving Inhabited

inductive DomainPartition where
  | leaf (id : Nat) : DomainPartition
  | pruned (id : Nat) : DomainPartition
  | splitA2 (mid : BoxRat) (lo hi : DomainPartition) : DomainPartition
  | splitU3 (mid : BoxRat) (lo hi : DomainPartition) : DomainPartition
  | splitV3 (mid : BoxRat) (lo hi : DomainPartition) : DomainPartition
  deriving Inhabited

def ratLe (x y : BoxRat) : Bool :=
  decide (0 < x.den ∧ 0 < y.den ∧ x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den)

theorem boxRatVal_le {x y : BoxRat} (h : ratLe x y = true) : boxRatVal x ≤ boxRatVal y := by
  unfold ratLe at h; obtain ⟨hx, hy, hxy⟩ := decide_eq_true_iff.mp h; unfold boxRatVal
  have hdx : (0 : ℝ) < (x.den : ℝ) := by exact_mod_cast hx
  have hdy : (0 : ℝ) < (y.den : ℝ) := by exact_mod_cast hy
  rw [div_le_div_iff₀ hdx hdy]
  have hxyR : ((x.num * Int.ofNat y.den : Int) : ℝ) ≤ ((y.num * Int.ofNat x.den : Int) : ℝ) := by exact_mod_cast hxy
  simpa [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast] using hxyR

def boxContains (outer inner : DomainBox) : Bool :=
  ratLe outer.a2L inner.a2L && ratLe inner.a2H outer.a2H &&
  ratLe outer.u3L inner.u3L && ratLe inner.u3H outer.u3H &&
  ratLe outer.v3L inner.v3L && ratLe inner.v3H outer.v3H

def boxDensOk (b : DomainBox) : Bool :=
  decide ((b.a2L.den = b.a2H.den ∧ 0 < b.a2L.den) ∧
    (b.u3L.den = b.u3H.den ∧ 0 < b.u3L.den) ∧
    (b.v3L.den = b.v3H.den ∧ 0 < b.v3L.den))

private theorem boxDensOk_spec {b : DomainBox} (h : boxDensOk b = true) :
    (b.a2L.den = b.a2H.den ∧ 0 < b.a2L.den) ∧
    (b.u3L.den = b.u3H.den ∧ 0 < b.u3L.den) ∧
    (b.v3L.den = b.v3H.den ∧ 0 < b.v3L.den) :=
  decide_eq_true_iff.mp h

def leafBoxPage0 : Nat → Option DomainBox | 0 => some ⟨⟨(-16), 16⟩, ⟨(-15), 16⟩, ⟨0, 3200⟩, ⟨331, 3200⟩, ⟨0, 1600⟩, ⟨331, 1600⟩⟩ | 1 => some ⟨⟨(-16), 16⟩, ⟨(-15), 16⟩, ⟨331, 3200⟩, ⟨662, 3200⟩, ⟨0, 3200⟩, ⟨331, 3200⟩⟩ | 2 => some ⟨⟨(-16), 16⟩, ⟨(-15), 16⟩, ⟨331, 3200⟩, ⟨662, 3200⟩, ⟨331, 3200⟩, ⟨662, 3200⟩⟩ | 3 => some ⟨⟨(-15), 16⟩, ⟨(-14), 16⟩, ⟨0, 1600⟩, ⟨331, 1600⟩, ⟨0, 1600⟩, ⟨331, 1600⟩⟩ | 4 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨0, 1600⟩, ⟨331, 1600⟩, ⟨331, 1600⟩, ⟨662, 1600⟩⟩ | 5 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨662, 3200⟩, ⟨993, 3200⟩, ⟨0, 3200⟩, ⟨331, 3200⟩⟩ | 6 => some ⟨⟨(-31), 32⟩, ⟨(-30), 32⟩, ⟨662, 3200⟩, ⟨993, 3200⟩, ⟨0, 3200⟩, ⟨331, 3200⟩⟩ | 7 => some ⟨⟨(-16), 16⟩, ⟨(-15), 16⟩, ⟨662, 3200⟩, ⟨993, 3200⟩, ⟨331, 3200⟩, ⟨662, 3200⟩⟩ | 8 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨1986, 6400⟩, ⟨2317, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 9 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨1986, 6400⟩, ⟨2317, 6400⟩, ⟨331, 6400⟩, ⟨662, 6400⟩⟩ | 10 => some ⟨⟨(-64), 64⟩, ⟨(-63), 64⟩, ⟨2317, 6400⟩, ⟨2648, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 11 => some ⟨⟨(-63), 64⟩, ⟨(-62), 64⟩, ⟨2317, 6400⟩, ⟨2648, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | _ => none
def leafBoxPage1 : Nat → Option DomainBox | 0 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨2317, 6400⟩, ⟨2648, 6400⟩, ⟨331, 6400⟩, ⟨662, 6400⟩⟩ | 1 => some ⟨⟨(-31), 32⟩, ⟨(-30), 32⟩, ⟨993, 3200⟩, ⟨1324, 3200⟩, ⟨0, 3200⟩, ⟨331, 3200⟩⟩ | 2 => some ⟨⟨(-16), 16⟩, ⟨(-15), 16⟩, ⟨993, 3200⟩, ⟨1324, 3200⟩, ⟨331, 3200⟩, ⟨662, 3200⟩⟩ | 3 => some ⟨⟨(-15), 16⟩, ⟨(-14), 16⟩, ⟨331, 1600⟩, ⟨662, 1600⟩, ⟨0, 1600⟩, ⟨331, 1600⟩⟩ | 4 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨331, 1600⟩, ⟨662, 1600⟩, ⟨331, 1600⟩, ⟨662, 1600⟩⟩ | 5 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨0, 800⟩, ⟨331, 800⟩, ⟨0, 800⟩, ⟨331, 800⟩⟩ | 6 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨0, 800⟩, ⟨331, 800⟩, ⟨331, 800⟩, ⟨662, 800⟩⟩ | 7 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨0, 800⟩, ⟨331, 800⟩, ⟨331, 800⟩, ⟨662, 800⟩⟩ | 8 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨1324, 3200⟩, ⟨1655, 3200⟩, ⟨0, 3200⟩, ⟨331, 3200⟩⟩ | 9 => some ⟨⟨(-31), 32⟩, ⟨(-30), 32⟩, ⟨1324, 3200⟩, ⟨1655, 3200⟩, ⟨0, 3200⟩, ⟨331, 3200⟩⟩ | 10 => some ⟨⟨(-64), 64⟩, ⟨(-63), 64⟩, ⟨6620, 12800⟩, ⟨6951, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 11 => some ⟨⟨(-64), 64⟩, ⟨(-63), 64⟩, ⟨6951, 12800⟩, ⟨7282, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | _ => none
def leafBoxPage2 : Nat → Option DomainBox | 0 => some ⟨⟨(-64), 64⟩, ⟨(-63), 64⟩, ⟨3310, 6400⟩, ⟨3641, 6400⟩, ⟨331, 12800⟩, ⟨662, 12800⟩⟩ | 1 => some ⟨⟨(-63), 64⟩, ⟨(-62), 64⟩, ⟨3310, 6400⟩, ⟨3641, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 2 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨3641, 6400⟩, ⟨3972, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 3 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨1655, 3200⟩, ⟨1986, 3200⟩, ⟨331, 6400⟩, ⟨662, 6400⟩⟩ | 4 => some ⟨⟨(-31), 32⟩, ⟨(-30), 32⟩, ⟨1655, 3200⟩, ⟨1986, 3200⟩, ⟨0, 3200⟩, ⟨331, 3200⟩⟩ | 5 => some ⟨⟨(-16), 16⟩, ⟨(-15), 16⟩, ⟨662, 1600⟩, ⟨993, 1600⟩, ⟨331, 3200⟩, ⟨662, 3200⟩⟩ | 6 => some ⟨⟨(-15), 16⟩, ⟨(-14), 16⟩, ⟨662, 1600⟩, ⟨993, 1600⟩, ⟨0, 1600⟩, ⟨331, 1600⟩⟩ | 7 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨662, 1600⟩, ⟨993, 1600⟩, ⟨331, 1600⟩, ⟨662, 1600⟩⟩ | 8 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨1986, 3200⟩, ⟨2317, 3200⟩, ⟨0, 3200⟩, ⟨331, 3200⟩⟩ | 9 => some ⟨⟨(-31), 32⟩, ⟨(-30), 32⟩, ⟨1986, 3200⟩, ⟨2317, 3200⟩, ⟨0, 3200⟩, ⟨331, 3200⟩⟩ | 10 => some ⟨⟨(-16), 16⟩, ⟨(-15), 16⟩, ⟨1986, 3200⟩, ⟨2317, 3200⟩, ⟨331, 3200⟩, ⟨662, 3200⟩⟩ | 11 => some ⟨⟨(-64), 64⟩, ⟨(-63), 64⟩, ⟨4634, 6400⟩, ⟨4965, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | _ => none
def leafBoxPage3 : Nat → Option DomainBox | 0 => some ⟨⟨(-63), 64⟩, ⟨(-62), 64⟩, ⟨4634, 6400⟩, ⟨4965, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 1 => some ⟨⟨(-128), 128⟩, ⟨(-127), 128⟩, ⟨9930, 12800⟩, ⟨10261, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 2 => some ⟨⟨(-127), 128⟩, ⟨(-126), 128⟩, ⟨9930, 12800⟩, ⟨10261, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 3 => some ⟨⟨(-128), 128⟩, ⟨(-127), 128⟩, ⟨10261, 12800⟩, ⟨10592, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 4 => some ⟨⟨(-127), 128⟩, ⟨(-126), 128⟩, ⟨10261, 12800⟩, ⟨10592, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 5 => some ⟨⟨(-64), 64⟩, ⟨(-63), 64⟩, ⟨4965, 6400⟩, ⟨5296, 6400⟩, ⟨331, 12800⟩, ⟨662, 12800⟩⟩ | 6 => some ⟨⟨(-126), 128⟩, ⟨(-125), 128⟩, ⟨9930, 12800⟩, ⟨10261, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 7 => some ⟨⟨(-125), 128⟩, ⟨(-124), 128⟩, ⟨9930, 12800⟩, ⟨10261, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 8 => some ⟨⟨(-126), 128⟩, ⟨(-125), 128⟩, ⟨10261, 12800⟩, ⟨10592, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 9 => some ⟨⟨(-125), 128⟩, ⟨(-124), 128⟩, ⟨10261, 12800⟩, ⟨10592, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 10 => some ⟨⟨(-126), 128⟩, ⟨(-125), 128⟩, ⟨9930, 12800⟩, ⟨10261, 12800⟩, ⟨331, 12800⟩, ⟨662, 12800⟩⟩ | 11 => some ⟨⟨(-125), 128⟩, ⟨(-124), 128⟩, ⟨9930, 12800⟩, ⟨10261, 12800⟩, ⟨331, 12800⟩, ⟨662, 12800⟩⟩ | _ => none
def leafBoxPage4 : Nat → Option DomainBox | 0 => some ⟨⟨(-63), 64⟩, ⟨(-62), 64⟩, ⟨10261, 12800⟩, ⟨10592, 12800⟩, ⟨331, 12800⟩, ⟨662, 12800⟩⟩ | 1 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨2317, 3200⟩, ⟨2648, 3200⟩, ⟨331, 6400⟩, ⟨662, 6400⟩⟩ | 2 => some ⟨⟨(-62), 64⟩, ⟨(-61), 64⟩, ⟨9268, 12800⟩, ⟨9599, 12800⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 3 => some ⟨⟨(-62), 64⟩, ⟨(-61), 64⟩, ⟨9599, 12800⟩, ⟨9930, 12800⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 4 => some ⟨⟨(-61), 64⟩, ⟨(-60), 64⟩, ⟨4634, 6400⟩, ⟨4965, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 5 => some ⟨⟨(-31), 32⟩, ⟨(-30), 32⟩, ⟨4965, 6400⟩, ⟨5296, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 6 => some ⟨⟨(-62), 64⟩, ⟨(-61), 64⟩, ⟨4634, 6400⟩, ⟨4965, 6400⟩, ⟨331, 6400⟩, ⟨662, 6400⟩⟩ | 7 => some ⟨⟨(-61), 64⟩, ⟨(-60), 64⟩, ⟨4634, 6400⟩, ⟨4965, 6400⟩, ⟨331, 6400⟩, ⟨662, 6400⟩⟩ | 8 => some ⟨⟨(-31), 32⟩, ⟨(-30), 32⟩, ⟨4965, 6400⟩, ⟨5296, 6400⟩, ⟨331, 6400⟩, ⟨662, 6400⟩⟩ | 9 => some ⟨⟨(-16), 16⟩, ⟨(-15), 16⟩, ⟨2317, 3200⟩, ⟨2648, 3200⟩, ⟨331, 3200⟩, ⟨662, 3200⟩⟩ | 10 => some ⟨⟨(-15), 16⟩, ⟨(-14), 16⟩, ⟨993, 1600⟩, ⟨1324, 1600⟩, ⟨0, 1600⟩, ⟨331, 1600⟩⟩ | 11 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨993, 1600⟩, ⟨1324, 1600⟩, ⟨331, 1600⟩, ⟨662, 1600⟩⟩ | _ => none
def leafBoxPage5 : Nat → Option DomainBox | 0 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨0, 800⟩, ⟨331, 800⟩⟩ | 1 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨331, 800⟩, ⟨662, 800⟩⟩ | 2 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨331, 800⟩, ⟨662, 800⟩⟩ | 3 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨0, 400⟩, ⟨331, 400⟩, ⟨0, 400⟩, ⟨331, 400⟩⟩ | 4 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨0, 800⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨993, 800⟩⟩ | 5 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨0, 800⟩, ⟨331, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩⟩ | 6 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨0, 800⟩, ⟨331, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩⟩ | 7 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨662, 800⟩, ⟨993, 800⟩⟩ | 8 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩⟩ | 9 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩⟩ | 10 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨0, 400⟩, ⟨331, 400⟩, ⟨331, 400⟩, ⟨662, 400⟩⟩ | 11 => some ⟨⟨(-128), 128⟩, ⟨(-127), 128⟩, ⟨10592, 12800⟩, ⟨10923, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | _ => none
def leafBoxPage6 : Nat → Option DomainBox | 0 => some ⟨⟨(-127), 128⟩, ⟨(-126), 128⟩, ⟨21184, 25600⟩, ⟨21515, 25600⟩, ⟨0, 25600⟩, ⟨331, 25600⟩⟩ | 1 => some ⟨⟨(-254), 256⟩, ⟨(-253), 256⟩, ⟨21515, 25600⟩, ⟨21846, 25600⟩, ⟨0, 25600⟩, ⟨331, 25600⟩⟩ | 2 => some ⟨⟨(-253), 256⟩, ⟨(-252), 256⟩, ⟨21515, 25600⟩, ⟨21846, 25600⟩, ⟨0, 25600⟩, ⟨331, 25600⟩⟩ | 3 => some ⟨⟨(-127), 128⟩, ⟨(-126), 128⟩, ⟨10592, 12800⟩, ⟨10923, 12800⟩, ⟨331, 25600⟩, ⟨662, 25600⟩⟩ | 4 => some ⟨⟨(-256), 256⟩, ⟨(-255), 256⟩, ⟨21846, 25600⟩, ⟨22177, 25600⟩, ⟨0, 25600⟩, ⟨331, 25600⟩⟩ | 5 => some ⟨⟨(-255), 256⟩, ⟨(-254), 256⟩, ⟨21846, 25600⟩, ⟨22177, 25600⟩, ⟨0, 25600⟩, ⟨331, 25600⟩⟩ | 6 => some ⟨⟨(-128), 128⟩, ⟨(-127), 128⟩, ⟨21846, 25600⟩, ⟨22177, 25600⟩, ⟨331, 25600⟩, ⟨662, 25600⟩⟩ | 7 => some ⟨⟨(-128), 128⟩, ⟨(-127), 128⟩, ⟨22177, 25600⟩, ⟨22508, 25600⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 8 => some ⟨⟨(-127), 128⟩, ⟨(-126), 128⟩, ⟨10923, 12800⟩, ⟨11254, 12800⟩, ⟨0, 12800⟩, ⟨331, 12800⟩⟩ | 9 => some ⟨⟨(-64), 64⟩, ⟨(-63), 64⟩, ⟨10592, 12800⟩, ⟨10923, 12800⟩, ⟨331, 12800⟩, ⟨662, 12800⟩⟩ | 10 => some ⟨⟨(-128), 128⟩, ⟨(-127), 128⟩, ⟨10923, 12800⟩, ⟨11254, 12800⟩, ⟨331, 12800⟩, ⟨662, 12800⟩⟩ | 11 => some ⟨⟨(-127), 128⟩, ⟨(-126), 128⟩, ⟨10923, 12800⟩, ⟨11254, 12800⟩, ⟨331, 12800⟩, ⟨662, 12800⟩⟩ | _ => none
def leafBoxPage7 : Nat → Option DomainBox | 0 => some ⟨⟨(-63), 64⟩, ⟨(-62), 64⟩, ⟨5296, 6400⟩, ⟨5627, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 1 => some ⟨⟨(-64), 64⟩, ⟨(-63), 64⟩, ⟨11254, 12800⟩, ⟨11585, 12800⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 2 => some ⟨⟨(-64), 64⟩, ⟨(-63), 64⟩, ⟨11585, 12800⟩, ⟨11916, 12800⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 3 => some ⟨⟨(-63), 64⟩, ⟨(-62), 64⟩, ⟨5627, 6400⟩, ⟨5958, 6400⟩, ⟨0, 6400⟩, ⟨331, 6400⟩⟩ | 4 => some ⟨⟨(-64), 64⟩, ⟨(-63), 64⟩, ⟨5296, 6400⟩, ⟨5627, 6400⟩, ⟨331, 6400⟩, ⟨662, 6400⟩⟩ | 5 => some ⟨⟨(-63), 64⟩, ⟨(-62), 64⟩, ⟨5296, 6400⟩, ⟨5627, 6400⟩, ⟨331, 6400⟩, ⟨662, 6400⟩⟩ | 6 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨5627, 6400⟩, ⟨5958, 6400⟩, ⟨331, 6400⟩, ⟨662, 6400⟩⟩ | 7 => some ⟨⟨(-31), 32⟩, ⟨(-30), 32⟩, ⟨2648, 3200⟩, ⟨2979, 3200⟩, ⟨0, 3200⟩, ⟨331, 3200⟩⟩ | 8 => some ⟨⟨(-32), 32⟩, ⟨(-31), 32⟩, ⟨2648, 3200⟩, ⟨2979, 3200⟩, ⟨331, 3200⟩, ⟨662, 3200⟩⟩ | 9 => some ⟨⟨(-31), 32⟩, ⟨(-30), 32⟩, ⟨2648, 3200⟩, ⟨2979, 3200⟩, ⟨331, 3200⟩, ⟨662, 3200⟩⟩ | 10 => some ⟨⟨(-16), 16⟩, ⟨(-15), 16⟩, ⟨2979, 3200⟩, ⟨3310, 3200⟩, ⟨0, 1600⟩, ⟨331, 1600⟩⟩ | 11 => some ⟨⟨(-15), 16⟩, ⟨(-14), 16⟩, ⟨1324, 1600⟩, ⟨1655, 1600⟩, ⟨0, 1600⟩, ⟨331, 1600⟩⟩ | _ => none
def leafBoxPage8 : Nat → Option DomainBox | 0 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨1655, 1600⟩, ⟨1986, 1600⟩, ⟨0, 1600⟩, ⟨331, 1600⟩⟩ | 1 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨331, 1600⟩, ⟨662, 1600⟩⟩ | 2 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨0, 800⟩, ⟨331, 800⟩⟩ | 3 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨331, 800⟩, ⟨662, 800⟩⟩ | 4 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨993, 800⟩, ⟨1324, 800⟩, ⟨0, 400⟩, ⟨331, 400⟩⟩ | 5 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨331, 400⟩, ⟨662, 400⟩, ⟨0, 400⟩, ⟨331, 400⟩⟩ | 6 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨662, 800⟩, ⟨993, 800⟩⟩ | 7 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩⟩ | 8 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩⟩ | 9 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨993, 800⟩, ⟨1324, 800⟩, ⟨662, 800⟩, ⟨993, 800⟩⟩ | 10 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨993, 800⟩, ⟨1324, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩⟩ | 11 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨993, 800⟩, ⟨1324, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩⟩ | _ => none
def leafBoxPage9 : Nat → Option DomainBox | 0 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨331, 400⟩, ⟨662, 400⟩, ⟨331, 400⟩, ⟨662, 400⟩⟩ | 1 => some ⟨⟨(-1), 2⟩, ⟨0, 2⟩, ⟨0, 200⟩, ⟨331, 200⟩, ⟨0, 200⟩, ⟨331, 200⟩⟩ | 2 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨0, 800⟩, ⟨331, 800⟩, ⟨1324, 800⟩, ⟨1655, 800⟩⟩ | 3 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨0, 800⟩, ⟨331, 800⟩, ⟨1324, 800⟩, ⟨1655, 800⟩⟩ | 4 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨0, 800⟩, ⟨331, 800⟩, ⟨1655, 800⟩, ⟨1986, 800⟩⟩ | 5 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨1324, 800⟩, ⟨1655, 800⟩⟩ | 6 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨1324, 800⟩, ⟨1655, 800⟩⟩ | 7 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨1655, 800⟩, ⟨1986, 800⟩⟩ | 8 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨0, 400⟩, ⟨331, 400⟩, ⟨662, 400⟩, ⟨993, 400⟩⟩ | 9 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨0, 400⟩, ⟨331, 400⟩, ⟨993, 400⟩, ⟨1324, 400⟩⟩ | 10 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩, ⟨1655, 800⟩⟩ | 11 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨1655, 800⟩, ⟨1986, 800⟩⟩ | _ => none
def leafBoxPage10 : Nat → Option DomainBox | 0 => some ⟨⟨(-7), 8⟩, ⟨(-6), 8⟩, ⟨993, 800⟩, ⟨1324, 800⟩, ⟨1324, 800⟩, ⟨1655, 800⟩⟩ | 1 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨331, 400⟩, ⟨662, 400⟩, ⟨662, 400⟩, ⟨993, 400⟩⟩ | 2 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨331, 400⟩, ⟨662, 400⟩, ⟨993, 400⟩, ⟨1324, 400⟩⟩ | 3 => some ⟨⟨(-1), 2⟩, ⟨0, 2⟩, ⟨0, 200⟩, ⟨331, 200⟩, ⟨331, 200⟩, ⟨662, 200⟩⟩ | 4 => some ⟨⟨(-2), 2⟩, ⟨(-1), 2⟩, ⟨662, 400⟩, ⟨993, 400⟩, ⟨0, 400⟩, ⟨331, 400⟩⟩ | 5 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨662, 400⟩, ⟨993, 400⟩, ⟨662, 800⟩, ⟨993, 800⟩⟩ | 6 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨1324, 800⟩, ⟨1655, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩⟩ | 7 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨1655, 800⟩, ⟨1986, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩⟩ | 8 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨662, 400⟩, ⟨993, 400⟩, ⟨331, 400⟩, ⟨662, 400⟩⟩ | 9 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨993, 400⟩, ⟨1324, 400⟩, ⟨0, 400⟩, ⟨331, 400⟩⟩ | 10 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨993, 400⟩, ⟨1324, 400⟩, ⟨0, 400⟩, ⟨331, 400⟩⟩ | 11 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨993, 400⟩, ⟨1324, 400⟩, ⟨331, 400⟩, ⟨662, 400⟩⟩ | _ => none
def leafBoxPage11 : Nat → Option DomainBox | 0 => some ⟨⟨(-1), 2⟩, ⟨0, 2⟩, ⟨331, 200⟩, ⟨662, 200⟩, ⟨0, 200⟩, ⟨331, 200⟩⟩ | 1 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨1324, 800⟩, ⟨1655, 800⟩, ⟨1324, 800⟩, ⟨1655, 800⟩⟩ | 2 => some ⟨⟨(-3), 4⟩, ⟨(-2), 4⟩, ⟨662, 400⟩, ⟨993, 400⟩, ⟨662, 400⟩, ⟨993, 400⟩⟩ | 3 => some ⟨⟨(-1), 2⟩, ⟨0, 2⟩, ⟨662, 400⟩, ⟨993, 400⟩, ⟨331, 200⟩, ⟨662, 200⟩⟩ | 4 => some ⟨⟨(-1), 2⟩, ⟨0, 2⟩, ⟨993, 400⟩, ⟨1324, 400⟩, ⟨662, 400⟩, ⟨993, 400⟩⟩ | _ => none
def leafBoxLookup (k : Nat) : Option DomainBox := match k / 12 with | 0 => leafBoxPage0 (k % 12) | 1 => leafBoxPage1 (k % 12) | 2 => leafBoxPage2 (k % 12) | 3 => leafBoxPage3 (k % 12) | 4 => leafBoxPage4 (k % 12) | 5 => leafBoxPage5 (k % 12) | 6 => leafBoxPage6 (k % 12) | 7 => leafBoxPage7 (k % 12) | 8 => leafBoxPage8 (k % 12) | 9 => leafBoxPage9 (k % 12) | 10 => leafBoxPage10 (k % 12) | 11 => leafBoxPage11 (k % 12) | _ => none
def prunedBoxPage0 : Nat → Option DomainBox | 0 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨0, 800⟩, ⟨331, 800⟩, ⟨1655, 800⟩, ⟨1986, 800⟩⟩ | 1 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨331, 800⟩, ⟨662, 800⟩, ⟨1655, 800⟩, ⟨1986, 800⟩⟩ | 2 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨0, 400⟩, ⟨331, 400⟩, ⟨993, 400⟩, ⟨1324, 400⟩⟩ | 3 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨1324, 800⟩, ⟨1655, 800⟩⟩ | 4 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨662, 800⟩, ⟨993, 800⟩, ⟨1655, 800⟩, ⟨1986, 800⟩⟩ | 5 => some ⟨⟨(-8), 8⟩, ⟨(-7), 8⟩, ⟨993, 800⟩, ⟨1324, 800⟩, ⟨1324, 800⟩, ⟨1655, 800⟩⟩ | 6 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨993, 800⟩, ⟨1324, 800⟩, ⟨1655, 800⟩, ⟨1986, 800⟩⟩ | _ => none
def prunedBoxPage1 : Nat → Option DomainBox | 0 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨331, 400⟩, ⟨662, 400⟩, ⟨993, 400⟩, ⟨1324, 400⟩⟩ | 1 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨993, 400⟩, ⟨1324, 400⟩, ⟨331, 400⟩, ⟨662, 400⟩⟩ | 2 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨1324, 800⟩, ⟨1655, 800⟩, ⟨1655, 800⟩, ⟨1986, 800⟩⟩ | 3 => some ⟨⟨(-4), 4⟩, ⟨(-3), 4⟩, ⟨1655, 800⟩, ⟨1986, 800⟩, ⟨662, 400⟩, ⟨993, 400⟩⟩ | 4 => some ⟨⟨(-2), 2⟩, ⟨(-1), 2⟩, ⟨662, 400⟩, ⟨993, 400⟩, ⟨993, 400⟩, ⟨1324, 400⟩⟩ | 5 => some ⟨⟨(-2), 2⟩, ⟨(-1), 2⟩, ⟨993, 400⟩, ⟨1324, 400⟩, ⟨331, 200⟩, ⟨662, 200⟩⟩ | 6 => some ⟨⟨(-1), 2⟩, ⟨0, 2⟩, ⟨993, 400⟩, ⟨1324, 400⟩, ⟨993, 400⟩, ⟨1324, 400⟩⟩ | _ => none
def prunedBoxLookup (k : Nat) : Option DomainBox := match k / 7 with | 0 => prunedBoxPage0 (k % 7) | 1 => prunedBoxPage1 (k % 7) | _ => none

def checkPartition (b : DomainBox) : DomainPartition → Bool
  | .leaf k => match leafBoxLookup k with | some spec => boxDensOk spec && boxContains spec b | none => false
  | .pruned k => match prunedBoxLookup k with | some spec => boxDensOk spec && boxContains spec b | none => false
  | .splitA2 mid lo hi => checkPartition { b with a2H := mid } lo && checkPartition { b with a2L := mid } hi
  | .splitU3 mid lo hi => checkPartition { b with u3H := mid } lo && checkPartition { b with u3L := mid } hi
  | .splitV3 mid lo hi => checkPartition { b with v3H := mid } lo && checkPartition { b with v3L := mid } hi

def rootBox : DomainBox :=
  ⟨⟨(-1), 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨331, 100⟩, ⟨0, 1⟩, ⟨331, 100⟩⟩

def blochPartition : DomainPartition :=
  (.splitU3 ⟨331, 200⟩
  (.splitV3 ⟨331, 200⟩
    (.splitA2 ⟨(-1), 2⟩
      (.splitU3 ⟨331, 400⟩
        (.splitV3 ⟨331, 400⟩
          (.splitA2 ⟨(-3), 4⟩
            (.splitU3 ⟨331, 800⟩
              (.splitV3 ⟨331, 800⟩ (.splitA2 ⟨(-7), 8⟩ (.splitU3 ⟨331, 1600⟩ (.splitV3 ⟨331, 1600⟩ (.splitA2 ⟨(-15), 16⟩ (.splitU3 ⟨331, 3200⟩ (.leaf 0) (.splitV3 ⟨331, 3200⟩ (.leaf 1) (.leaf 2))) (.leaf 3)) (.leaf 4)) (.splitV3 ⟨331, 1600⟩ (.splitA2 ⟨(-15), 16⟩ (.splitU3 ⟨993, 3200⟩ (.splitV3 ⟨331, 3200⟩ (.splitA2 ⟨(-31), 32⟩ (.leaf 5) (.leaf 6)) (.leaf 7)) (.splitV3 ⟨331, 3200⟩ (.splitA2 ⟨(-31), 32⟩ (.splitU3 ⟨2317, 6400⟩ (.splitV3 ⟨331, 6400⟩ (.leaf 8) (.leaf 9)) (.splitV3 ⟨331, 6400⟩ (.splitA2 ⟨(-63), 64⟩ (.leaf 10) (.leaf 11)) (.leaf 12))) (.leaf 13)) (.leaf 14))) (.leaf 15)) (.leaf 16))) (.leaf 17)) (.splitA2 ⟨(-7), 8⟩ (.leaf 18) (.leaf 19)))
              (.splitV3 ⟨331, 800⟩
                (.splitA2 ⟨(-7), 8⟩
                  (.splitU3 ⟨993, 1600⟩
                    (.splitV3 ⟨331, 1600⟩ (.splitA2 ⟨(-15), 16⟩ (.splitV3 ⟨331, 3200⟩ (.splitU3 ⟨1655, 3200⟩ (.splitA2 ⟨(-31), 32⟩ (.leaf 20) (.leaf 21)) (.splitA2 ⟨(-31), 32⟩ (.splitV3 ⟨331, 6400⟩ (.splitU3 ⟨3641, 6400⟩ (.splitA2 ⟨(-63), 64⟩ (.splitV3 ⟨331, 12800⟩ (.splitU3 ⟨6951, 12800⟩ (.leaf 22) (.leaf 23)) (.leaf 24)) (.leaf 25)) (.leaf 26)) (.leaf 27)) (.leaf 28))) (.leaf 29)) (.leaf 30)) (.leaf 31))
                    (.splitV3 ⟨331, 1600⟩ (.splitA2 ⟨(-15), 16⟩ (.splitU3 ⟨2317, 3200⟩ (.splitV3 ⟨331, 3200⟩ (.splitA2 ⟨(-31), 32⟩ (.leaf 32) (.leaf 33)) (.leaf 34)) (.splitV3 ⟨331, 3200⟩ (.splitA2 ⟨(-31), 32⟩ (.splitV3 ⟨331, 6400⟩ (.splitU3 ⟨4965, 6400⟩ (.splitA2 ⟨(-63), 64⟩ (.leaf 35) (.leaf 36)) (.splitA2 ⟨(-63), 64⟩ (.splitV3 ⟨331, 12800⟩ (.splitU3 ⟨10261, 12800⟩ (.splitA2 ⟨(-127), 128⟩ (.leaf 37) (.leaf 38)) (.splitA2 ⟨(-127), 128⟩ (.leaf 39) (.leaf 40))) (.leaf 41)) (.splitV3 ⟨331, 12800⟩ (.splitU3 ⟨10261, 12800⟩ (.splitA2 ⟨(-125), 128⟩ (.leaf 42) (.leaf 43)) (.splitA2 ⟨(-125), 128⟩ (.leaf 44) (.leaf 45))) (.splitU3 ⟨10261, 12800⟩ (.splitA2 ⟨(-125), 128⟩ (.leaf 46) (.leaf 47)) (.leaf 48))))) (.leaf 49)) (.splitV3 ⟨331, 6400⟩ (.splitU3 ⟨4965, 6400⟩ (.splitA2 ⟨(-61), 64⟩ (.splitU3 ⟨9599, 12800⟩ (.leaf 50) (.leaf 51)) (.leaf 52)) (.leaf 53)) (.splitU3 ⟨4965, 6400⟩ (.splitA2 ⟨(-61), 64⟩ (.leaf 54) (.leaf 55)) (.leaf 56)))) (.leaf 57))) (.leaf 58)) (.leaf 59)))
                  (.leaf 60))
                (.splitA2 ⟨(-7), 8⟩ (.leaf 61) (.leaf 62))))
            (.leaf 63))
          (.splitA2 ⟨(-3), 4⟩ (.splitU3 ⟨331, 800⟩ (.splitV3 ⟨993, 800⟩ (.leaf 64) (.splitA2 ⟨(-7), 8⟩ (.leaf 65) (.leaf 66))) (.splitV3 ⟨993, 800⟩ (.leaf 67) (.splitA2 ⟨(-7), 8⟩ (.leaf 68) (.leaf 69)))) (.leaf 70)))
        (.splitV3 ⟨331, 400⟩
          (.splitA2 ⟨(-3), 4⟩ (.splitU3 ⟨993, 800⟩ (.splitV3 ⟨331, 800⟩ (.splitA2 ⟨(-7), 8⟩ (.splitV3 ⟨331, 1600⟩ (.splitU3 ⟨1655, 1600⟩ (.splitA2 ⟨(-15), 16⟩ (.splitU3 ⟨2979, 3200⟩ (.splitV3 ⟨331, 3200⟩ (.splitA2 ⟨(-31), 32⟩ (.splitV3 ⟨331, 6400⟩ (.splitU3 ⟨5627, 6400⟩ (.splitA2 ⟨(-63), 64⟩ (.splitV3 ⟨331, 12800⟩ (.splitU3 ⟨10923, 12800⟩ (.splitA2 ⟨(-127), 128⟩ (.leaf 71) (.splitV3 ⟨331, 25600⟩ (.splitU3 ⟨21515, 25600⟩ (.leaf 72) (.splitA2 ⟨(-253), 256⟩ (.leaf 73) (.leaf 74))) (.leaf 75))) (.splitA2 ⟨(-127), 128⟩ (.splitU3 ⟨22177, 25600⟩ (.splitV3 ⟨331, 25600⟩ (.splitA2 ⟨(-255), 256⟩ (.leaf 76) (.leaf 77)) (.leaf 78)) (.leaf 79)) (.leaf 80))) (.splitU3 ⟨10923, 12800⟩ (.leaf 81) (.splitA2 ⟨(-127), 128⟩ (.leaf 82) (.leaf 83)))) (.leaf 84)) (.splitA2 ⟨(-63), 64⟩ (.splitU3 ⟨11585, 12800⟩ (.leaf 85) (.leaf 86)) (.leaf 87))) (.splitU3 ⟨5627, 6400⟩ (.splitA2 ⟨(-63), 64⟩ (.leaf 88) (.leaf 89)) (.leaf 90))) (.leaf 91)) (.splitA2 ⟨(-31), 32⟩ (.leaf 92) (.leaf 93))) (.leaf 94)) (.leaf 95)) (.leaf 96)) (.leaf 97)) (.leaf 98)) (.leaf 99)) (.leaf 100)) (.leaf 101))
          (.splitA2 ⟨(-3), 4⟩ (.splitU3 ⟨993, 800⟩ (.splitV3 ⟨993, 800⟩ (.leaf 102) (.splitA2 ⟨(-7), 8⟩ (.leaf 103) (.leaf 104))) (.splitV3 ⟨993, 800⟩ (.leaf 105) (.splitA2 ⟨(-7), 8⟩ (.leaf 106) (.leaf 107)))) (.leaf 108))))
      (.leaf 109))
    (.splitA2 ⟨(-1), 2⟩ (.splitU3 ⟨331, 400⟩ (.splitV3 ⟨993, 400⟩ (.splitA2 ⟨(-3), 4⟩ (.splitU3 ⟨331, 800⟩ (.splitV3 ⟨1655, 800⟩ (.splitA2 ⟨(-7), 8⟩ (.leaf 110) (.leaf 111)) (.splitA2 ⟨(-7), 8⟩ (.pruned 0) (.leaf 112))) (.splitV3 ⟨1655, 800⟩ (.splitA2 ⟨(-7), 8⟩ (.leaf 113) (.leaf 114)) (.splitA2 ⟨(-7), 8⟩ (.pruned 1) (.leaf 115)))) (.leaf 116)) (.splitA2 ⟨(-3), 4⟩ (.pruned 2) (.leaf 117))) (.splitV3 ⟨993, 400⟩ (.splitA2 ⟨(-3), 4⟩ (.splitU3 ⟨993, 800⟩ (.splitV3 ⟨1655, 800⟩ (.splitA2 ⟨(-7), 8⟩ (.pruned 3) (.leaf 118)) (.splitA2 ⟨(-7), 8⟩ (.pruned 4) (.leaf 119))) (.splitV3 ⟨1655, 800⟩ (.splitA2 ⟨(-7), 8⟩ (.pruned 5) (.leaf 120)) (.pruned 6))) (.leaf 121)) (.splitA2 ⟨(-3), 4⟩ (.pruned 7) (.leaf 122)))) (.leaf 123)))
  (.splitV3 ⟨331, 200⟩ (.splitA2 ⟨(-1), 2⟩ (.splitU3 ⟨993, 400⟩ (.splitV3 ⟨331, 400⟩ (.leaf 124) (.splitA2 ⟨(-3), 4⟩ (.splitV3 ⟨993, 800⟩ (.leaf 125) (.splitU3 ⟨1655, 800⟩ (.leaf 126) (.leaf 127))) (.leaf 128))) (.splitV3 ⟨331, 400⟩ (.splitA2 ⟨(-3), 4⟩ (.leaf 129) (.leaf 130)) (.splitA2 ⟨(-3), 4⟩ (.pruned 8) (.leaf 131)))) (.leaf 132)) (.splitA2 ⟨(-1), 2⟩ (.splitU3 ⟨993, 400⟩ (.splitV3 ⟨993, 400⟩ (.splitA2 ⟨(-3), 4⟩ (.splitU3 ⟨1655, 800⟩ (.splitV3 ⟨1655, 800⟩ (.leaf 133) (.pruned 9)) (.pruned 10)) (.leaf 134)) (.pruned 11)) (.pruned 12)) (.splitU3 ⟨993, 400⟩ (.leaf 135) (.splitV3 ⟨993, 400⟩ (.leaf 136) (.pruned 13))))))

theorem blochPartition_valid : checkPartition rootBox blochPartition = true := by decide +kernel

private theorem leafPageValid_0 (r : Nat) {spec : DomainBox} (hget : leafBoxPage0 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage0 at hget; match r with
  | 0 => cases hget; exact ⟨0, (-1070), 2, leafArcs_0, leafValid_0⟩
  | 1 => cases hget; exact ⟨10, (-1080), 2, leafArcs_1, leafValid_1⟩
  | 2 => cases hget; exact ⟨30, (-1040), 2, leafArcs_2, leafValid_2⟩
  | 3 => cases hget; exact ⟨0, (-1010), 2, leafArcs_3, leafValid_3⟩
  | 4 => cases hget; exact ⟨20, (-970), 2, leafArcs_4, leafValid_4⟩
  | 5 => cases hget; exact ⟨20, (-1080), 2, leafArcs_5, leafValid_5⟩
  | 6 => cases hget; exact ⟨20, (-1070), 2, leafArcs_6, leafValid_6⟩
  | 7 => cases hget; exact ⟨30, (-1040), 2, leafArcs_7, leafValid_7⟩
  | 8 => cases hget; exact ⟨20, (-1100), 2, leafArcs_8, leafValid_8⟩
  | 9 => cases hget; exact ⟨20, (-1090), 2, leafArcs_9, leafValid_9⟩
  | 10 => cases hget; exact ⟨20, (-1110), 2, leafArcs_10, leafValid_10⟩
  | 11 => cases hget; exact ⟨20, 1110, 2, leafArcs_11, leafValid_11⟩
  | _ + 12 => cases hget
private theorem leafPageValid_1 (r : Nat) {spec : DomainBox} (hget : leafBoxPage1 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage1 at hget; match r with
  | 0 => cases hget; exact ⟨40, (-940), 2, leafArcs_12, leafValid_12⟩
  | 1 => cases hget; exact ⟨30, (-1030), 2, leafArcs_13, leafValid_13⟩
  | 2 => cases hget; exact ⟨30, (-1010), 2, leafArcs_14, leafValid_14⟩
  | 3 => cases hget; exact ⟨30, (-980), 2, leafArcs_15, leafValid_15⟩
  | 4 => cases hget; exact ⟨30, (-930), 2, leafArcs_16, leafValid_16⟩
  | 5 => cases hget; exact ⟨10, (-840), 2, leafArcs_17, leafValid_17⟩
  | 6 => cases hget; exact ⟨20, (-880), 2, leafArcs_18, leafValid_18⟩
  | 7 => cases hget; exact ⟨0, (-770), 2, leafArcs_19, leafValid_19⟩
  | 8 => cases hget; exact ⟨30, (-1080), 2, leafArcs_20, leafValid_20⟩
  | 9 => cases hget; exact ⟨30, (-1060), 2, leafArcs_21, leafValid_21⟩
  | 10 => cases hget; exact ⟨50, (-960), 2, leafArcs_22, leafValid_22⟩
  | 11 => cases hget; exact ⟨50, (-970), 2, leafArcs_23, leafValid_23⟩
  | _ + 12 => cases hget
private theorem leafPageValid_2 (r : Nat) {spec : DomainBox} (hget : leafBoxPage2 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage2 at hget; match r with
  | 0 => cases hget; exact ⟨50, (-1020), 2, leafArcs_24, leafValid_24⟩
  | 1 => cases hget; exact ⟨50, (-940), 2, leafArcs_25, leafValid_25⟩
  | 2 => cases hget; exact ⟨50, (-990), 2, leafArcs_26, leafValid_26⟩
  | 3 => cases hget; exact ⟨50, (-1020), 2, leafArcs_27, leafValid_27⟩
  | 4 => cases hget; exact ⟨50, (-940), 2, leafArcs_28, leafValid_28⟩
  | 5 => cases hget; exact ⟨50, (-1010), 2, leafArcs_29, leafValid_29⟩
  | 6 => cases hget; exact ⟨50, (-830), 2, leafArcs_30, leafValid_30⟩
  | 7 => cases hget; exact ⟨70, (-900), 2, leafArcs_31, leafValid_31⟩
  | 8 => cases hget; exact ⟨50, (-1010), 1, leafArcs_32, leafValid_32⟩
  | 9 => cases hget; exact ⟨50, (-940), 2, leafArcs_33, leafValid_33⟩
  | 10 => cases hget; exact ⟨70, (-980), 2, leafArcs_34, leafValid_34⟩
  | 11 => cases hget; exact ⟨50, (-1030), 2, leafArcs_35, leafValid_35⟩
  | _ + 12 => cases hget
private theorem leafPageValid_3 (r : Nat) {spec : DomainBox} (hget : leafBoxPage3 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage3 at hget; match r with
  | 0 => cases hget; exact ⟨50, (-1000), 2, leafArcs_36, leafValid_36⟩
  | 1 => cases hget; exact ⟨50, (-1040), 2, leafArcs_37, leafValid_37⟩
  | 2 => cases hget; exact ⟨50, (-1020), 2, leafArcs_38, leafValid_38⟩
  | 3 => cases hget; exact ⟨50, (-1050), 2, leafArcs_39, leafValid_39⟩
  | 4 => cases hget; exact ⟨50, (-1030), 2, leafArcs_40, leafValid_40⟩
  | 5 => cases hget; exact ⟨50, (-1050), 2, leafArcs_41, leafValid_41⟩
  | 6 => cases hget; exact ⟨50, (-1020), 2, leafArcs_42, leafValid_42⟩
  | 7 => cases hget; exact ⟨130, (-260), 2, leafArcs_43, leafValid_43⟩
  | 8 => cases hget; exact ⟨50, (-1020), 2, leafArcs_44, leafValid_44⟩
  | 9 => cases hget; exact ⟨140, (-280), 2, leafArcs_45, leafValid_45⟩
  | 10 => cases hget; exact ⟨50, (-1020), 2, leafArcs_46, leafValid_46⟩
  | 11 => cases hget; exact ⟨130, (-260), 2, leafArcs_47, leafValid_47⟩
  | _ + 12 => cases hget
private theorem leafPageValid_4 (r : Nat) {spec : DomainBox} (hget : leafBoxPage4 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage4 at hget; match r with
  | 0 => cases hget; exact ⟨140, (-300), 2, leafArcs_48, leafValid_48⟩
  | 1 => cases hget; exact ⟨50, (-1020), 2, leafArcs_49, leafValid_49⟩
  | 2 => cases hget; exact ⟨30, (-1070), 1, leafArcs_50, leafValid_50⟩
  | 3 => cases hget; exact ⟨130, (-280), 2, leafArcs_51, leafValid_51⟩
  | 4 => cases hget; exact ⟨120, (-330), 2, leafArcs_52, leafValid_52⟩
  | 5 => cases hget; exact ⟨130, (-260), 2, leafArcs_53, leafValid_53⟩
  | 6 => cases hget; exact ⟨50, (-1020), 2, leafArcs_54, leafValid_54⟩
  | 7 => cases hget; exact ⟨120, (-330), 2, leafArcs_55, leafValid_55⟩
  | 8 => cases hget; exact ⟨130, (-270), 2, leafArcs_56, leafValid_56⟩
  | 9 => cases hget; exact ⟨70, (-950), 2, leafArcs_57, leafValid_57⟩
  | 10 => cases hget; exact ⟨70, (-780), 2, leafArcs_58, leafValid_58⟩
  | 11 => cases hget; exact ⟨90, (-850), 2, leafArcs_59, leafValid_59⟩
  | _ + 12 => cases hget
private theorem leafPageValid_5 (r : Nat) {spec : DomainBox} (hget : leafBoxPage5 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage5 at hget; match r with
  | 0 => cases hget; exact ⟨50, (-750), 2, leafArcs_60, leafValid_60⟩
  | 1 => cases hget; exact ⟨80, (-770), 2, leafArcs_61, leafValid_61⟩
  | 2 => cases hget; exact ⟨70, (-630), 2, leafArcs_62, leafValid_62⟩
  | 3 => cases hget; exact ⟨80, (-160), 2, leafArcs_63, leafValid_63⟩
  | 4 => cases hget; exact ⟨30, (-710), 2, leafArcs_64, leafValid_64⟩
  | 5 => cases hget; exact ⟨30, (-740), 2, leafArcs_65, leafValid_65⟩
  | 6 => cases hget; exact ⟨70, (-630), 2, leafArcs_66, leafValid_66⟩
  | 7 => cases hget; exact ⟨90, (-630), 1, leafArcs_67, leafValid_67⟩
  | 8 => cases hget; exact ⟨70, (-630), 2, leafArcs_68, leafValid_68⟩
  | 9 => cases hget; exact ⟨70, (-550), 2, leafArcs_69, leafValid_69⟩
  | 10 => cases hget; exact ⟨80, (-400), 2, leafArcs_70, leafValid_70⟩
  | 11 => cases hget; exact ⟨50, (-1050), 1, leafArcs_71, leafValid_71⟩
  | _ + 12 => cases hget
private theorem leafPageValid_6 (r : Nat) {spec : DomainBox} (hget : leafBoxPage6 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage6 at hget; match r with
  | 0 => cases hget; exact ⟨140, (-250), 1, leafArcs_72, leafValid_72⟩
  | 1 => cases hget; exact ⟨50, (-1040), 2, leafArcs_73, leafValid_73⟩
  | 2 => cases hget; exact ⟨140, (-290), 2, leafArcs_74, leafValid_74⟩
  | 3 => cases hget; exact ⟨50, (-1040), 2, leafArcs_75, leafValid_75⟩
  | 4 => cases hget; exact ⟨50, (-1060), 2, leafArcs_76, leafValid_76⟩
  | 5 => cases hget; exact ⟨50, (-1050), 2, leafArcs_77, leafValid_77⟩
  | 6 => cases hget; exact ⟨50, (-1050), 2, leafArcs_78, leafValid_78⟩
  | 7 => cases hget; exact ⟨150, (-250), 2, leafArcs_79, leafValid_79⟩
  | 8 => cases hget; exact ⟨150, (-260), 2, leafArcs_80, leafValid_80⟩
  | 9 => cases hget; exact ⟨50, (-1050), 2, leafArcs_81, leafValid_81⟩
  | 10 => cases hget; exact ⟨50, (-1050), 2, leafArcs_82, leafValid_82⟩
  | 11 => cases hget; exact ⟨150, (-300), 2, leafArcs_83, leafValid_83⟩
  | _ + 12 => cases hget
private theorem leafPageValid_7 (r : Nat) {spec : DomainBox} (hget : leafBoxPage7 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage7 at hget; match r with
  | 0 => cases hget; exact ⟨140, (-270), 2, leafArcs_84, leafValid_84⟩
  | 1 => cases hget; exact ⟨150, (-300), 2, leafArcs_85, leafValid_85⟩
  | 2 => cases hget; exact ⟨150, (-380), 2, leafArcs_86, leafValid_86⟩
  | 3 => cases hget; exact ⟨150, (-300), 2, leafArcs_87, leafValid_87⟩
  | 4 => cases hget; exact ⟨50, (-1040), 2, leafArcs_88, leafValid_88⟩
  | 5 => cases hget; exact ⟨140, (-310), 2, leafArcs_89, leafValid_89⟩
  | 6 => cases hget; exact ⟨150, (-380), 2, leafArcs_90, leafValid_90⟩
  | 7 => cases hget; exact ⟨150, (-220), 2, leafArcs_91, leafValid_91⟩
  | 8 => cases hget; exact ⟨120, (-820), 2, leafArcs_92, leafValid_92⟩
  | 9 => cases hget; exact ⟨150, (-300), 2, leafArcs_93, leafValid_93⟩
  | 10 => cases hget; exact ⟨150, (-470), 2, leafArcs_94, leafValid_94⟩
  | 11 => cases hget; exact ⟨150, (-300), 2, leafArcs_95, leafValid_95⟩
  | _ + 12 => cases hget
private theorem leafPageValid_8 (r : Nat) {spec : DomainBox} (hget : leafBoxPage8 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage8 at hget; match r with
  | 0 => cases hget; exact ⟨150, (-570), 2, leafArcs_96, leafValid_96⟩
  | 1 => cases hget; exact ⟨150, (-550), 2, leafArcs_97, leafValid_97⟩
  | 2 => cases hget; exact ⟨150, (-300), 2, leafArcs_98, leafValid_98⟩
  | 3 => cases hget; exact ⟨150, (-550), 2, leafArcs_99, leafValid_99⟩
  | 4 => cases hget; exact ⟨200, (-330), 2, leafArcs_100, leafValid_100⟩
  | 5 => cases hget; exact ⟨100, 0, 2, leafArcs_101, leafValid_101⟩
  | 6 => cases hget; exact ⟨130, (-570), 2, leafArcs_102, leafValid_102⟩
  | 7 => cases hget; exact ⟨120, (-600), 2, leafArcs_103, leafValid_103⟩
  | 8 => cases hget; exact ⟨70, (-550), 2, leafArcs_104, leafValid_104⟩
  | 9 => cases hget; exact ⟨180, (-460), 2, leafArcs_105, leafValid_105⟩
  | 10 => cases hget; exact ⟨150, (-550), 2, leafArcs_106, leafValid_106⟩
  | 11 => cases hget; exact ⟨150, (-380), 2, leafArcs_107, leafValid_107⟩
  | _ + 12 => cases hget
private theorem leafPageValid_9 (r : Nat) {spec : DomainBox} (hget : leafBoxPage9 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage9 at hget; match r with
  | 0 => cases hget; exact ⟨70, (-380), 2, leafArcs_108, leafValid_108⟩
  | 1 => cases hget; exact ⟨100, 0, 2, leafArcs_109, leafValid_109⟩
  | 2 => cases hget; exact ⟨30, (-690), 2, leafArcs_110, leafValid_110⟩
  | 3 => cases hget; exact ⟨(-10), (-630), 2, leafArcs_111, leafValid_111⟩
  | 4 => cases hget; exact ⟨(-10), (-550), 2, leafArcs_112, leafValid_112⟩
  | 5 => cases hget; exact ⟨60, (-660), 2, leafArcs_113, leafValid_113⟩
  | 6 => cases hget; exact ⟨70, (-550), 2, leafArcs_114, leafValid_114⟩
  | 7 => cases hget; exact ⟨70, (-550), 2, leafArcs_115, leafValid_115⟩
  | 8 => cases hget; exact ⟨0, (-400), 2, leafArcs_116, leafValid_116⟩
  | 9 => cases hget; exact ⟨30, (-400), 2, leafArcs_117, leafValid_117⟩
  | 10 => cases hget; exact ⟨70, (-550), 2, leafArcs_118, leafValid_118⟩
  | 11 => cases hget; exact ⟨70, (-470), 2, leafArcs_119, leafValid_119⟩
  | _ + 12 => cases hget
private theorem leafPageValid_10 (r : Nat) {spec : DomainBox} (hget : leafBoxPage10 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage10 at hget; match r with
  | 0 => cases hget; exact ⟨120, (-490), 2, leafArcs_120, leafValid_120⟩
  | 1 => cases hget; exact ⟨70, (-380), 2, leafArcs_121, leafValid_121⟩
  | 2 => cases hget; exact ⟨70, (-350), 2, leafArcs_122, leafValid_122⟩
  | 3 => cases hget; exact ⟨30, (-110), 2, leafArcs_123, leafValid_123⟩
  | 4 => cases hget; exact ⟨230, (-120), 2, leafArcs_124, leafValid_124⟩
  | 5 => cases hget; exact ⟨220, (-310), 2, leafArcs_125, leafValid_125⟩
  | 6 => cases hget; exact ⟨180, (-400), 2, leafArcs_126, leafValid_126⟩
  | 7 => cases hget; exact ⟨230, (-300), 2, leafArcs_127, leafValid_127⟩
  | 8 => cases hget; exact ⟨150, (-300), 2, leafArcs_128, leafValid_128⟩
  | 9 => cases hget; exact ⟨300, 0, 2, leafArcs_129, leafValid_129⟩
  | 10 => cases hget; exact ⟨200, (-80), 2, leafArcs_130, leafValid_130⟩
  | 11 => cases hget; exact ⟨170, (-200), 2, leafArcs_131, leafValid_131⟩
  | _ + 12 => cases hget
private theorem leafPageValid_11 (r : Nat) {spec : DomainBox} (hget : leafBoxPage11 r = some spec) : ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxPage11 at hget; match r with
  | 0 => cases hget; exact ⟨100, 0, 2, leafArcs_132, leafValid_132⟩
  | 1 => cases hget; exact ⟨140, (-450), 1, leafArcs_133, leafValid_133⟩
  | 2 => cases hget; exact ⟨150, (-300), 2, leafArcs_134, leafValid_134⟩
  | 3 => cases hget; exact ⟨70, (-80), 2, leafArcs_135, leafValid_135⟩
  | 4 => cases hget; exact ⟨100, (-50), 2, leafArcs_136, leafValid_136⟩
  | _ + 5 => cases hget
private theorem leafBoxSpecValid (k : Nat) {spec : DomainBox} (hget : leafBoxLookup k = some spec) :
    ∃ cx cy stride blks, checkLeafBox tanLookup minLookup nMins cx cy stride blks spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold leafBoxLookup at hget; generalize k / 12 = q at hget; match q with
  | 0 => exact leafPageValid_0 (k % 12) hget
  | 1 => exact leafPageValid_1 (k % 12) hget
  | 2 => exact leafPageValid_2 (k % 12) hget
  | 3 => exact leafPageValid_3 (k % 12) hget
  | 4 => exact leafPageValid_4 (k % 12) hget
  | 5 => exact leafPageValid_5 (k % 12) hget
  | 6 => exact leafPageValid_6 (k % 12) hget
  | 7 => exact leafPageValid_7 (k % 12) hget
  | 8 => exact leafPageValid_8 (k % 12) hget
  | 9 => exact leafPageValid_9 (k % 12) hget
  | 10 => exact leafPageValid_10 (k % 12) hget
  | 11 => exact leafPageValid_11 (k % 12) hget
  | _ + 12 => cases hget
private theorem prunedPageValid_0 (r : Nat) {spec : DomainBox} (hget : prunedBoxPage0 r = some spec) : ∃ capIdx su sv, checkPrunedBox capLookup nCaps capIdx su sv spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold prunedBoxPage0 at hget; match r with
  | 0 => cases hget; exact ⟨8, 1, 1, prunedValid_0⟩
  | 1 => cases hget; exact ⟨8, 1, 1, prunedValid_1⟩
  | 2 => cases hget; exact ⟨9, 1, 1, prunedValid_2⟩
  | 3 => cases hget; exact ⟨7, 1, 1, prunedValid_3⟩
  | 4 => cases hget; exact ⟨7, 1, 1, prunedValid_4⟩
  | 5 => cases hget; exact ⟨5, 1, 1, prunedValid_5⟩
  | 6 => cases hget; exact ⟨5, 1, 1, prunedValid_6⟩
  | _ + 7 => cases hget
private theorem prunedPageValid_1 (r : Nat) {spec : DomainBox} (hget : prunedBoxPage1 r = some spec) : ∃ capIdx su sv, checkPrunedBox capLookup nCaps capIdx su sv spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold prunedBoxPage1 at hget; match r with
  | 0 => cases hget; exact ⟨7, 1, 1, prunedValid_7⟩
  | 1 => cases hget; exact ⟨1, 1, 1, prunedValid_8⟩
  | 2 => cases hget; exact ⟨5, 1, 1, prunedValid_9⟩
  | 3 => cases hget; exact ⟨3, 1, 1, prunedValid_10⟩
  | 4 => cases hget; exact ⟨6, 1, 1, prunedValid_11⟩
  | 5 => cases hget; exact ⟨2, 1, 1, prunedValid_12⟩
  | 6 => cases hget; exact ⟨4, 1, 1, prunedValid_13⟩
  | _ + 7 => cases hget
private theorem prunedBoxSpecValid (k : Nat) {spec : DomainBox} (hget : prunedBoxLookup k = some spec) :
    ∃ capIdx su sv, checkPrunedBox capLookup nCaps capIdx su sv spec.a2L spec.a2H spec.u3L spec.u3H spec.v3L spec.v3H = true := by
  unfold prunedBoxLookup at hget; generalize k / 7 = q at hget; match q with
  | 0 => exact prunedPageValid_0 (k % 7) hget
  | 1 => exact prunedPageValid_1 (k % 7) hget
  | _ + 2 => cases hget

private theorem boxContains_bounds {spec b : DomainBox} (h : boxContains spec b = true)
    {a2 u3 v3 : ℝ}
    (ha2L : boxRatVal b.a2L ≤ a2) (ha2H : a2 ≤ boxRatVal b.a2H)
    (hu3L : boxRatVal b.u3L ≤ u3) (hu3H : u3 ≤ boxRatVal b.u3H)
    (hv3L : boxRatVal b.v3L ≤ v3) (hv3H : v3 ≤ boxRatVal b.v3H) :
    boxRatVal spec.a2L ≤ a2 ∧ a2 ≤ boxRatVal spec.a2H ∧
    boxRatVal spec.u3L ≤ u3 ∧ u3 ≤ boxRatVal spec.u3H ∧
    boxRatVal spec.v3L ≤ v3 ∧ v3 ≤ boxRatVal spec.v3H := by
  unfold boxContains at h; simp only [Bool.and_eq_true] at h
  refine ⟨(boxRatVal_le h.1.1.1.1.1).trans ha2L, ha2H.trans (boxRatVal_le h.1.1.1.1.2),
    (boxRatVal_le h.1.1.1.2).trans hu3L, hu3H.trans (boxRatVal_le h.1.1.2),
    (boxRatVal_le h.1.2).trans hv3L, hv3H.trans (boxRatVal_le h.2)⟩

private theorem partition_sound {F : ℂ → ℂ} (hF : InBlochClass F)
    (ha2im : (taylorCoeff (deriv F) 2).im = 0)
    (ha3le : ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100)
    (hOrig : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / Real.sqrt 3), (rhoOriginScaled : ℝ) / (cDen : ℝ) ≤ ‖F z‖) :
    ∀ (t : DomainPartition) (b : DomainBox), checkPartition b t = true →
      boxRatVal b.a2L ≤ (taylorCoeff (deriv F) 2).re →
      (taylorCoeff (deriv F) 2).re ≤ boxRatVal b.a2H →
      boxRatVal b.u3L ≤ (taylorCoeff (deriv F) 3).re →
      (taylorCoeff (deriv F) 3).re ≤ boxRatVal b.u3H →
      boxRatVal b.v3L ≤ (taylorCoeff (deriv F) 3).im →
      (taylorCoeff (deriv F) 3).im ≤ boxRatVal b.v3H →
      HasSchlichtDisk F ((targetNum : ℝ) / (targetDen : ℝ))
  | .leaf k, b, ht, ha2L, ha2H, hu3L, hu3H, hv3L, hv3H => by
    unfold checkPartition at ht
    cases hget : leafBoxLookup k with
    | none => simp [hget] at ht
    | some spec =>
      simp only [hget, Bool.and_eq_true] at ht
      obtain ⟨hdA2, hdU3, hdV3⟩ := boxDensOk_spec ht.1
      have hb := boxContains_bounds ht.2 ha2L ha2H hu3L hu3H hv3L hv3H
      obtain ⟨cx, cy, stride, blks, hleaf⟩ := leafBoxSpecValid k hget
      exact checkLeafBox_sound bkTable_valid tanLookup_valid allMinsValid hdA2 hdU3 hdV3 hleaf
        hF ha2im ha3le hOrig hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  | .pruned k, b, ht, ha2L, ha2H, hu3L, hu3H, hv3L, hv3H => by
    unfold checkPartition at ht
    cases hget : prunedBoxLookup k with
    | none => simp [hget] at ht
    | some spec =>
      simp only [hget, Bool.and_eq_true] at ht
      obtain ⟨hdA2, hdU3, hdV3⟩ := boxDensOk_spec ht.1
      have hb := boxContains_bounds ht.2 ha2L ha2H hu3L hu3H hv3L hv3H
      obtain ⟨capIdx, su, sv, hpr⟩ := prunedBoxSpecValid k hget
      exact False.elim (checkPrunedBox_sound bkTable_valid allCapsValid hpr hdA2 hdU3 hdV3
        hF ha2im ha3le hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2)
  | .splitA2 mid lo hi, b, ht, ha2L, ha2H, hu3L, hu3H, hv3L, hv3H => by
    unfold checkPartition at ht; obtain ⟨hlo, hhi⟩ := Bool.and_eq_true _ _ |>.mp ht
    by_cases hmid : (taylorCoeff (deriv F) 2).re ≤ boxRatVal mid
    · exact partition_sound hF ha2im ha3le hOrig lo { b with a2H := mid } hlo ha2L hmid hu3L hu3H hv3L hv3H
    · exact partition_sound hF ha2im ha3le hOrig hi { b with a2L := mid } hhi (not_le.mp hmid).le ha2H hu3L hu3H hv3L hv3H
  | .splitU3 mid lo hi, b, ht, ha2L, ha2H, hu3L, hu3H, hv3L, hv3H => by
    unfold checkPartition at ht; obtain ⟨hlo, hhi⟩ := Bool.and_eq_true _ _ |>.mp ht
    by_cases hmid : (taylorCoeff (deriv F) 3).re ≤ boxRatVal mid
    · exact partition_sound hF ha2im ha3le hOrig lo { b with u3H := mid } hlo ha2L ha2H hu3L hmid hv3L hv3H
    · exact partition_sound hF ha2im ha3le hOrig hi { b with u3L := mid } hhi ha2L ha2H (not_le.mp hmid).le hu3H hv3L hv3H
  | .splitV3 mid lo hi, b, ht, ha2L, ha2H, hu3L, hu3H, hv3L, hv3H => by
    unfold checkPartition at ht; obtain ⟨hlo, hhi⟩ := Bool.and_eq_true _ _ |>.mp ht
    by_cases hmid : (taylorCoeff (deriv F) 3).im ≤ boxRatVal mid
    · exact partition_sound hF ha2im ha3le hOrig lo { b with v3H := mid } hlo ha2L ha2H hu3L hu3H hv3L hmid
    · exact partition_sound hF ha2im ha3le hOrig hi { b with v3L := mid } hhi ha2L ha2H hu3L hu3H (not_le.mp hmid).le hv3H

theorem cover_root_box {F : ℂ → ℂ} (hF : InBlochClass F)
    (ha2im : (taylorCoeff (deriv F) 2).im = 0)
    (ha3le : ‖taylorCoeff (deriv F) 3‖ ≤ 331 / 100)
    (hOrig : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / Real.sqrt 3), (rhoOriginScaled : ℝ) / (cDen : ℝ) ≤ ‖F z‖)
    (ha2L : -1 ≤ (taylorCoeff (deriv F) 2).re) (ha2H : (taylorCoeff (deriv F) 2).re ≤ 0)
    (hu3L : 0 ≤ (taylorCoeff (deriv F) 3).re) (hu3H : (taylorCoeff (deriv F) 3).re ≤ 331 / 100)
    (hv3L : 0 ≤ (taylorCoeff (deriv F) 3).im) (hv3H : (taylorCoeff (deriv F) 3).im ≤ 331 / 100) :
    HasSchlichtDisk F ((targetNum : ℝ) / (targetDen : ℝ)) := by
  have hA2L : boxRatVal rootBox.a2L ≤ (taylorCoeff (deriv F) 2).re := by unfold rootBox boxRatVal; norm_num; exact ha2L
  have hA2H : (taylorCoeff (deriv F) 2).re ≤ boxRatVal rootBox.a2H := by unfold rootBox boxRatVal; norm_num; exact ha2H
  have hU3L : boxRatVal rootBox.u3L ≤ (taylorCoeff (deriv F) 3).re := by unfold rootBox boxRatVal; norm_num; exact hu3L
  have hU3H : (taylorCoeff (deriv F) 3).re ≤ boxRatVal rootBox.u3H := by unfold rootBox boxRatVal; norm_num; exact hu3H
  have hV3L : boxRatVal rootBox.v3L ≤ (taylorCoeff (deriv F) 3).im := by unfold rootBox boxRatVal; norm_num; exact hv3L
  have hV3H : (taylorCoeff (deriv F) 3).im ≤ boxRatVal rootBox.v3H := by unfold rootBox boxRatVal; norm_num; exact hv3H
  exact partition_sound hF ha2im ha3le hOrig blochPartition rootBox blochPartition_valid hA2L hA2H hU3L hU3H hV3L hV3H

end C57a.Bloch
