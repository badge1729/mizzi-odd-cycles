import Std

/-! A standalone proof of the conjecture in section 7 of Russell Mizzi,
"Lifting and Folding: A Framework for Unstable Graphs and TF-Cousins",
arXiv:2603.27559v4. Checked using Lean 4.14.0 and its standard library.
The public statements and their axiom reports appear at the end. -/

/- A simple cycle of length n is represented by its ordered vertices at
   indices 0,...,n-1 and its repeated initial vertex at index n.
   Values of the function at subsequent indices are immaterial. -/
namespace Mizzi.Lift

universe u v
variable {V : Type u} {A : Type v}

structure IsCycle (E : V → V → Prop) (n : Nat) (f : Nat → V) : Prop where
  length_ge : 3 ≤ n
  closed : f n = f 0
  edges : ∀ i, i < n → E (f i) (f (i + 1))
  injective : ∀ i j, i < n → j < n → f i = f j → i = j

def HasCycle (E : V → V → Prop) (n : Nat) : Prop :=
  ∃ f, IsCycle E n f

def HasTwoDisjointCycles (E : V → V → Prop) (n : Nat) : Prop :=
  ∃ f g, IsCycle E n f ∧ IsCycle E n g ∧
    ∀ i j, i < n → j < n → f i ≠ g j

/- A path for each starting label. Its endpoint is the starting vertex
   of the path indexed by its image under the return map. All vertices
   strictly before the endpoints are distinct across labels and layers. -/
structure PathFamily (E : V → V → Prop) (k : Nat) (ret : A → A) where
  path : A → Nat → V
  step : ∀ a i, i < k → E (path a i) (path a (i + 1))
  finish : ∀ a, path a k = path (ret a) 0
  separate : ∀ a b i j, i < k → j < k →
    path a i = path b j → a = b ∧ i = j

variable {E : V → V → Prop} {k : Nat} {ret : A → A}

theorem fixedCycle (P : PathFamily E k ret) (hk : 3 ≤ k)
    {a : A} (ha : ret a = a) : IsCycle E k (P.path a) where
  length_ge := hk
  closed := by rw [P.finish, ha]
  edges := P.step a
  injective i j hi hj h := (P.separate a a i j hi hj h).2

theorem fixedPair (P : PathFamily E k ret) (hk : 3 ≤ k)
    {a b : A} (hab : a ≠ b) (ha : ret a = a) (hb : ret b = b) :
    HasTwoDisjointCycles E k := by
  refine ⟨P.path a, P.path b, fixedCycle P hk ha, fixedCycle P hk hb, ?_⟩
  intro i j hi hj h
  exact hab (P.separate a b i j hi hj h).1

def joinedPath (P : PathFamily E k ret) (a b : A) (i : Nat) : V :=
  if i < k then P.path a i else P.path b (i - k)

theorem transpositionIsCycle (P : PathFamily E k ret) (hk : 3 ≤ k)
    {a b : A} (hab : a ≠ b) (ha : ret a = b) (hb : ret b = a) :
    IsCycle E (2 * k) (joinedPath P a b) := by
  have hpos : 0 < k := by omega
  constructor
  · omega
  · have hN : ¬ 2 * k < k := by omega
    have hsub : 2 * k - k = k := by omega
    simp only [joinedPath, if_neg hN, hsub, P.finish, hb, if_pos hpos]
  · intro i hi
    by_cases h1 : i + 1 < k
    · have h0 : i < k := by omega
      simpa only [joinedPath, if_pos h0, if_pos h1] using P.step a i h0
    · by_cases h0 : i < k
      · have he : i + 1 = k := by omega
        have edge := P.step a i h0
        rw [he, P.finish, ha] at edge
        simpa only [joinedPath, if_pos h0, if_neg h1, he, Nat.sub_self,
          if_neg (Nat.lt_irrefl k)] using edge
      · have hsub : i + 1 - k = (i - k) + 1 := by omega
        have hlt : i - k < k := by omega
        simpa only [joinedPath, if_neg h0, if_neg h1, hsub] using P.step b (i - k) hlt
  · intro i j hi hj h
    by_cases hil : i < k
    · by_cases hjl : j < k
      · simp only [joinedPath, if_pos hil, if_pos hjl] at h
        exact (P.separate a a i j hil hjl h).2
      · simp only [joinedPath, if_pos hil, if_neg hjl] at h
        exact (hab (P.separate a b i (j-k) hil (by omega) h).1).elim
    · by_cases hjl : j < k
      · simp only [joinedPath, if_neg hil, if_pos hjl] at h
        exact (hab (P.separate b a (i-k) j (by omega) hjl h).1.symm).elim
      · simp only [joinedPath, if_neg hil, if_neg hjl] at h
        have he := (P.separate b b (i-k) (j-k) (by omega) (by omega) h).2
        omega

theorem transpositionCycle (P : PathFamily E k ret) (hk : 3 ≤ k)
    {a b : A} (hab : a ≠ b) (ha : ret a = b) (hb : ret b = a) :
    HasCycle E (2 * k) :=
  ⟨joinedPath P a b, transpositionIsCycle P hk hab ha hb⟩

/- Follow chosen adjacent-orbit edges in integer coordinates. If forward
   rotation on one endpoint is countered by backward rotation on the other,
   the coordinate after a step is the edge sum minus the previous coordinate. -/
def zig (s : Nat → Int) (x : Int) : Nat → Int
  | 0 => x
  | i + 1 => s i - zig s x i

theorem zig_affine (s : Nat → Int) (x : Int) (i : Nat) :
    zig s x i = if i % 2 = 0 then zig s 0 i + x else zig s 0 i - x := by
  induction i with
  | zero => simp [zig]
  | succ i ih =>
    simp only [zig]
    rw [ih]
    split <;> split <;> omega

def residue {m : Nat} (hm : 0 < m) (x : Int) : Fin m :=
  ⟨(x % (m : Int)).toNat, by
    have hpos : (0 : Int) < m := by omega
    have hn := Int.emod_nonneg x (by omega : (m : Int) ≠ 0)
    have hl := Int.emod_lt_of_pos x hpos
    omega⟩

@[simp] theorem residue_value {m : Nat} (hm : 0 < m) (x : Int) :
    (((residue hm x).val : Nat) : Int) = x % (m : Int) := by
  have hn := Int.emod_nonneg x (by omega : (m : Int) ≠ 0)
  change (((x % (m : Int)).toNat : Nat) : Int) = _
  omega

def reflect {m : Nat} (hm : 0 < m) (c : Int) (a : Fin m) : Fin m :=
  residue hm (c - (a.val : Int))

/- Integer-indexed vertices on the selected cycle of permutation orbits.
   The separation condition says that two equal vertices belong to the
   same layer and that a nonzero coordinate difference is at least m in
   absolute value. This holds whenever the orbit lengths are at least m.
   The last layer repeats layer zero, with period exactly m. -/
structure OrbitCycle (E : V → V → Prop) (k m : Nat) where
  vertex : Nat → Int → V
  sum : Nat → Int
  edge : ∀ i x, i < k → E (vertex i x) (vertex (i + 1) (sum i - x))
  returnToStart : ∀ x, vertex k x = vertex 0 (x % (m : Int))
  distinct : ∀ i j x y, i < k → j < k → vertex i x = vertex j y →
    i = j ∧ (x = y ∨ (m : Int) ≤ x - y ∨ (m : Int) ≤ y - x)

def OrbitCycle.toPathFamily {m : Nat} (S : OrbitCycle E k m)
    (hm : 0 < m) (ho : k % 2 = 1) :
    PathFamily E k (reflect hm (zig S.sum 0 k)) where
  path a i := S.vertex i (zig S.sum (a.val : Int) i)
  step a i hi := S.edge i (zig S.sum (a.val : Int) i) hi
  finish a := by
    change S.vertex k (zig S.sum (a.val : Int) k) = S.vertex 0 _
    rw [S.returnToStart, zig_affine S.sum (a.val : Int) k]
    simp [ho, zig, reflect]
  separate a b i j hi hj h := by
    obtain ⟨hij, hd⟩ := S.distinct i j _ _ hi hj h
    subst j
    refine ⟨Fin.ext ?_, rfl⟩
    have ha := a.isLt
    have hb := b.isLt
    rw [zig_affine S.sum (a.val : Int) i, zig_affine S.sum (b.val : Int) i] at hd
    by_cases even : i % 2 = 0
    · simp only [if_pos even] at hd
      omega
    · simp only [if_neg even] at hd
      omega

theorem zig_shift (s : Nat → Int) (i : Nat) :
    zig (fun j => s j - 1) 0 i =
      if i % 2 = 0 then zig s 0 i else zig s 0 i - 1 := by
  induction i with
  | zero => simp [zig]
  | succ i ih =>
    simp only [zig]
    rw [ih]
    split <;> split <;> omega

/- The same orbit coordinates work after a column twist. Each edge sum
   decreases by one, so an odd circuit has return constant c - 1. -/
def OrbitCycle.twist {m : Nat} (S : OrbitCycle E k m) (rotation : V → V)
    (advance : ∀ i x, i < k →
      rotation (S.vertex (i + 1) x) = S.vertex (i + 1) (x + 1)) :
    OrbitCycle (fun x y => E x (rotation y)) k m where
  vertex := S.vertex
  sum i := S.sum i - 1
  edge i x hi := by
    change E (S.vertex i x) (rotation (S.vertex (i + 1) (S.sum i - 1 - x)))
    rw [advance i _ hi]
    have he : S.sum i - 1 - x + 1 = S.sum i - x := by omega
    rw [he]
    exact S.edge i x hi
  returnToStart := S.returnToStart
  distinct := S.distinct

theorem twist_constant {m : Nat} (S : OrbitCycle E k m) (rotation : V → V)
    (advance : ∀ i x, i < k →
      rotation (S.vertex (i + 1) x) = S.vertex (i + 1) (x + 1))
    (odd : k % 2 = 1) :
    zig (S.twist rotation advance).sum 0 k = zig S.sum 0 k - 1 := by
  change zig (fun i => S.sum i - 1) 0 k = _
  rw [zig_shift]
  simp [odd]

/- Abstract integer powers of a permutation. -/
structure Rotation (V : Type u) where
  act : Int → V → V
  zero : ∀ v, act 0 v = v
  add : ∀ s t v, act (s + t) v = act s (act t v)

namespace Rotation
variable (R : Rotation V)

theorem fixed_negative {v : V} {t : Int} (h : R.act t v = v) :
    R.act (-t) v = v := by
  calc R.act (-t) v = R.act (-t) (R.act t v) := congrArg (R.act (-t)) h.symm
       _ = R.act (-t+t) v := (R.add ..).symm
       _ = v := by rw [show -t+t=0 by omega, R.zero]

theorem repeat_fixed {v : V} {t : Int} (h : R.act t v = v) (q : Int) :
    R.act (t*q) v = v := by
  have pos : ∀ n : Nat, R.act (t*(n:Int)) v = v := by
    intro n
    induction n with
    | zero => simp [R.zero]
    | succ n ih =>
      rw [Int.ofNat_succ, Int.mul_add, Int.mul_one, R.add, h, ih]
  cases q with
  | ofNat n => exact pos n
  | negSucc n =>
    have hn : Int.negSucc n = -((n+1 : Nat) : Int) := rfl
    rw [hn, Int.mul_neg]
    exact R.fixed_negative (pos (n+1))

theorem reduce_coordinate {v : V} {period : Nat} (h : R.act period v = v)
    (x : Int) : R.act x v = R.act (x % (period : Int)) v := by
  calc R.act x v = R.act (x % (period:Int) + (period:Int) * (x / (period:Int))) v :=
         congrArg (fun t => R.act t v) (Int.emod_add_ediv ..).symm
       _ = R.act (x % (period:Int)) v := by rw [R.add, R.repeat_fixed h]

theorem difference_fixed {v : V} {x y : Int} (h : R.act x v = R.act y v) :
    R.act (x-y) v = v := by
  calc R.act (x-y) v = R.act (-y + x) v := by congr 1 <;> omega
       _ = R.act (-y) (R.act x v) := R.add .. 
       _ = R.act (-y) (R.act y v) := congrArg (R.act (-y)) h
       _ = R.act (-y+y) v := (R.add ..).symm
       _ = v := by rw [show -y+y=0 by omega, R.zero]
end Rotation

/- A circuit in the quotient by the permutation, rotated so its initial
   orbit has smallest size m. The adjacent representatives themselves
   need not be adjacent. Only their orbits have to share an edge. -/
structure QuotientCircuit (R : Rotation V) (E : V → V → Prop) (k m : Nat) where
  base : Nat → V
  closed : base k = base 0
  period : R.act (m : Int) (base 0) = base 0
  shortest : ∀ i t, i < k → (0 : Int) < t → t < (m:Int) →
    R.act t (base i) ≠ base i
  disjoint : ∀ i j x y, i < k → j < k →
    R.act x (base i) = R.act y (base j) → i = j
  adjacent : ∀ i, i < k → ∃ x y, E (R.act x (base i)) (R.act y (base (i+1)))

namespace QuotientCircuit
variable {R : Rotation V} {m : Nat} (Q : QuotientCircuit R E k m)

private theorem hasSum (balanced : ∀ v w t, E v w →
    E (R.act t v) (R.act (-t) w)) (i : Nat) (hi : i < k) :
    ∃ s : Int, ∀ x, E (R.act x (Q.base i)) (R.act (s - x) (Q.base (i+1))) := by
  obtain ⟨u,v,h⟩ := Q.adjacent i hi
  refine ⟨u+v, fun x => ?_⟩
  have edge := balanced _ _ (x-u) h
  rw [← R.add, ← R.add] at edge
  have h₁ : x-u+u=x := by omega
  have h₂ : -(x-u)+v=u+v-x := by omega
  rwa [h₁, h₂] at edge

noncomputable def toOrbitCycle (balanced : ∀ v w t, E v w →
    E (R.act t v) (R.act (-t) w)) : OrbitCycle E k m where
  vertex i x := R.act x (Q.base i)
  sum i := if hi : i < k then Classical.choose (Q.hasSum balanced i hi) else 0
  edge i x hi := by
    simp only [dif_pos hi]
    exact Classical.choose_spec (Q.hasSum balanced i hi) x
  returnToStart x := by
    change R.act x (Q.base k) = _
    rw [Q.closed, R.reduce_coordinate Q.period]
  distinct i j x y hi hj h := by
    have hij := Q.disjoint _ _ _ _ hi hj h
    subst j
    refine ⟨rfl, ?_⟩
    by_cases he : x = y
    · exact Or.inl he
    by_cases hxy : x > y
    · by_cases hb : (m:Int) ≤ x-y
      · exact Or.inr (Or.inl hb)
      · exact (Q.shortest i (x-y) hi (by omega) (by omega) (R.difference_fixed h)).elim
    · by_cases hb : (m:Int) ≤ y-x
      · exact Or.inr (Or.inr hb)
      · exact (Q.shortest i (y-x) hi (by omega) (by omega) (R.difference_fixed h.symm)).elim

theorem advance (balanced : ∀ v w t, E v w → E (R.act t v) (R.act (-t) w))
    (i : Nat) (x : Int) :
    R.act 1 ((Q.toOrbitCycle balanced).vertex i x) =
    (Q.toOrbitCycle balanced).vertex i (x+1) := by
  change R.act 1 (R.act x _) = R.act (x+1) _
  rw [← R.add, Int.add_comm]
end QuotientCircuit


end Mizzi.Lift

namespace Mizzi.OddWalk

universe u
variable {V : Type u} {E : V → V → Prop}

def SymmetricEdges (E : V → V → Prop) := ∀ x y, E x y → E y x

def Walk (E : V → V → Prop) (n : Nat) (x y : V) : Prop :=
  ∃ f : Nat → V, f 0 = x ∧ f n = y ∧ ∀ i, i < n → E (f i) (f (i+1))

namespace Walk
variable {x y z : V} {m n : Nat}

theorem refl (x : V) : Walk E 0 x x :=
  ⟨fun _ => x, rfl, rfl, by omega⟩

theorem edge (h : E x y) : Walk E 1 x y := by
  refine ⟨fun i => if i = 0 then x else y, by simp, by simp, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  simpa [hi0] using h

theorem reverse (hs : SymmetricEdges E) (w : Walk E n x y) : Walk E n y x := by
  obtain ⟨f,h0,hn,h⟩ := w
  refine ⟨fun i => f (n-i), by simpa using hn, by simpa using h0, ?_⟩
  intro i hi
  have hi' : n-(i+1)<n := by omega
  have ht : n-i=n-(i+1)+1 := by omega
  simpa only [ht] using hs _ _ (h _ hi')

theorem append (w : Walk E n x y) (v : Walk E m y z) : Walk E (n+m) x z := by
  obtain ⟨f,hf0,hfn,hf⟩ := w
  obtain ⟨g,hg0,hgm,hg⟩ := v
  let p i := if i < n then f i else g (i-n)
  have first : ∀ i, i ≤ n → p i = f i := by
    intro i hi
    by_cases hlt : i < n
    · simp [p,hlt]
    · have he : i = n := by omega
      simp [p,he,hg0,hfn]
  have second : ∀ i, n ≤ i → p i = g (i-n) := by
    intro i hi
    have hh : ¬ i<n := by omega
    simp [p,hh]
  refine ⟨p, (first 0 (by omega)).trans hf0, ?_, ?_⟩
  · rw [second _ (by omega), show n+m-n=m by omega, hgm]
  · intro i hi
    by_cases h : i<n
    · rw [first i (by omega), first (i+1) (by omega)]
      exact hf i h
    · rw [second i (by omega), second (i+1) (by omega), show i+1-n=(i-n)+1 by omega]
      exact hg _ (by omega)

end Walk

def Reach (E : V → V → Prop) (x y : V) := ∃ n, Walk E n x y

def components (E : V → V → Prop) (hs : SymmetricEdges E) : Setoid V where
  r := Reach E
  iseqv := {
    refl := fun x => ⟨0, Walk.refl x⟩
    symm := by rintro x y ⟨n,w⟩; exact ⟨n,w.reverse hs⟩
    trans := by rintro x y z ⟨n,w⟩ ⟨m,v⟩; exact ⟨n+m,w.append v⟩
  }

noncomputable def root (hs : SymmetricEdges E) (x : V) : V :=
  Classical.choose (Quotient.exists_rep (Quotient.mk (components E hs) x))

theorem root_reaches (hs : SymmetricEdges E) (x : V) : Reach E (root hs x) x := by
  exact @Quotient.exact _ (components E hs) _ _
    (Classical.choose_spec (Quotient.exists_rep (Quotient.mk (components E hs) x)))

theorem root_agrees (hs : SymmetricEdges E) {x y : V} (h : E x y) :
    root hs x = root hs y := by
  have q : Quotient.mk (components E hs) x = Quotient.mk (components E hs) y :=
    Quotient.sound (show Reach E x y from ⟨1,Walk.edge h⟩)
  exact congrArg (fun a : Quotient (components E hs) => Classical.choose (Quotient.exists_rep a)) q

def Bipartite (E : V → V → Prop) :=
  ∃ color : V → Bool, ∀ x y, E x y → color x ≠ color y

theorem odd_closed (hs : SymmetricEdges E) (hn : ¬ Bipartite E) :
    ∃ n, n % 2 = 1 ∧ ∃ x, Walk E n x x := by
  classical
  apply Classical.byContradiction
  intro h
  apply hn
  let d (x : V) := Classical.choose (root_reaches hs x)
  have way x : Walk E (d x) (root hs x) x := Classical.choose_spec (root_reaches hs x)
  refine ⟨fun x => decide (d x % 2 = 0), ?_⟩
  intro x y e he
  have w := (way x).append (Walk.edge e)
  have v := (way y).reverse hs
  rw [← root_agrees hs e] at v
  have loop := w.append v
  have par : d x % 2 = d y % 2 := by
    by_cases h0 : d x % 2 = 0 <;> by_cases h1 : d y % 2 = 0 <;>
      simp_all <;> omega
  exact h ⟨_, by omega, _, loop⟩

-- Extract a minimum witness from a nonempty set of natural numbers.
theorem least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ t < n, ¬ P t := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ t, t < n ∧ P t
    · obtain ⟨t,ht,hp⟩ := small
      exact ih t ht hp
    · exact ⟨n,hn,by intro t ht hp; exact small ⟨t,ht,hp⟩⟩

theorem odd_simple_cycle (hs : SymmetricEdges E) (noLoops : ∀ x, ¬ E x x)
    (hn : ¬ Bipartite E) :
    ∃ n, n % 2 = 1 ∧ Mizzi.Lift.HasCycle E n := by
  classical
  obtain ⟨n,⟨odd,x,f,h0,hn,edges⟩,minimal⟩ := least (odd_closed hs hn)
  have closed : f n = f 0 := hn.trans h0.symm
  have n3 : 3 ≤ n := by
    apply Classical.byContradiction
    intro hh
    have n1 : n = 1 := by omega
    subst n
    have e := edges 0 (by omega)
    change E (f 0) (f 1) at e
    rw [closed] at e
    exact noLoops _ e
  have norepeat : ∀ i j, i < j → j < n → f i ≠ f j := by
    intro i j hij hj eq
    have subpath (a b : Nat) (hab : a ≤ b) (hb : b ≤ n) :
        Walk E (b-a) (f a) (f b) := by
      refine ⟨fun t => f (a+t), by simp, ?_, ?_⟩
      · exact congrArg f (by omega)
      · intro t ht
        exact edges (a+t) (by omega)
    have middle := subpath i j (by omega) (by omega)
    rw [← eq] at middle
    by_cases shortOdd : (j-i)%2=1
    · exact minimal (j-i) (by omega) ⟨shortOdd,_,middle⟩
    · have tail := subpath j n (by omega) (by omega)
      have initial := subpath 0 i (by omega) (by omega)
      rw [closed] at tail
      rw [Nat.sub_zero,eq] at initial
      have rest := tail.append initial
      exact minimal ((n-j)+i) (by omega) ⟨by omega,_,rest⟩
  refine ⟨n,odd,f,n3,closed,edges,?_⟩
  intro i j hi hj he
  by_cases a : i < j
  · exact (norepeat i j a hj he).elim
  by_cases b : j < i
  · exact (norepeat j i b hi he.symm).elim
  omega

end Mizzi.OddWalk

namespace Mizzi.OrbitGraph
open Mizzi.Lift Mizzi.OddWalk

universe u w
variable {V : Type u} {I : Type w} {E : V → V → Prop} {R : Rotation V}

def shift (n a i : Nat) := if a+i<n then a+i else a+i-n

theorem shift_lt {n a i : Nat} (ha : a<n) (hi : i≤n) : shift n a i<n := by
  unfold shift
  split <;> omega

theorem rotated {A : I → I → Prop} {n : Nat} {f : Nat → I}
    (c : IsCycle A n f) (a : Nat) (ha : a<n) :
    IsCycle A n (fun i => f (shift n a i)) := by
  constructor
  · exact c.length_ge
  · have hN : ¬a+n<n := by omega
    simp [shift,hN,ha]
  · intro i hi
    let s := shift n a i
    have hs : s<n := shift_lt ha (by omega)
    have edge := c.edges s hs
    change A (f s) (f (shift n a (i+1)))
    by_cases wrap : s+1 = n
    · have hnext : shift n a (i+1) = 0 := by
        unfold s shift at *
        split at wrap <;> split <;> omega
      rw [wrap,c.closed] at edge
      simpa only [hnext] using edge
    · have hnext : shift n a (i+1) = s+1 := by
        unfold s shift at *
        split at wrap <;> split <;> omega
      simpa only [hnext] using edge
  · intro i j hi hj he
    have same := c.injective _ _ (shift_lt ha (by omega : i≤n))
      (shift_lt ha (by omega : j≤n)) he
    unfold shift at same
    split at same <;> split at same <;> omega

def Adj (R : Rotation V) (E : V → V → Prop) (repr : I → V) (i j : I) :=
  ∃ x y, E (R.act x (repr i)) (R.act y (repr j))

theorem quotientCircuit_of_nonbipartite
    (repr : I → V) (period : I → Nat)
    (fixes : ∀ i, R.act (period i : Int) (repr i) = repr i)
    (first : ∀ i t, (0:Int)<t → t<(period i:Int) → R.act t (repr i) ≠ repr i)
    (disjoint : ∀ i j x y, R.act x (repr i) = R.act y (repr j) → i = j)
    (symm : SymmetricEdges E) (noLoops : ∀ i, ¬ Adj R E repr i i)
    (nonbipartite : ¬ Bipartite (Adj R E repr)) :
    ∃ k i, k % 2 = 1 ∧ 3 ≤ k ∧ Nonempty (QuotientCircuit R E k (period i)) := by
  classical
  have symmetric : SymmetricEdges (Adj R E repr) := by
    rintro i j ⟨x,y,h⟩
    exact ⟨y,x,symm _ _ h⟩
  obtain ⟨k,odd,f,cycle⟩ := odd_simple_cycle symmetric noLoops nonbipartite
  have nonempty : ∃ m, ∃ q<k, period (f q) = m :=
    ⟨_,0,by have hk := cycle.length_ge; omega,rfl⟩
  obtain ⟨m,⟨a,ha,hm⟩,minimal⟩ := least nonempty
  let h i := f (shift k a i)
  have rot : IsCycle (Adj R E repr) k h := rotated cycle a ha
  have firstIndex : h 0 = f a := by simp [h,shift,ha]
  refine ⟨k,f a,odd,cycle.length_ge,?_⟩
  constructor
  refine {
    base := fun i => repr (h i)
    closed := congrArg repr rot.closed
    period := ?_
    shortest := ?_
    disjoint := ?_
    adjacent := rot.edges
  }
  · simpa only [firstIndex] using fixes (f a)
  · intro i t hi hpos hlt
    have lower : m ≤ period (h i) := by
      by_cases good : m ≤ period (h i)
      · exact good
      · exact (minimal (period (h i)) (by omega)
          ⟨shift k a i,shift_lt ha (by omega),rfl⟩).elim
    apply first (h i) t hpos
    omega
  · intro i j x y hi hj he
    exact rot.injective i j hi hj (disjoint _ _ _ _ he)


def Moving (R : Rotation V) (v : V) := R.act 1 v ≠ v

theorem moving_rotated (R : Rotation V) (v : V) (t : Int) :
    Moving R (R.act t v) ↔ Moving R v := by
  unfold Moving
  have commute : R.act 1 (R.act t v) = R.act t (R.act 1 v) := by
    rw [← R.add, ← R.add, Int.add_comm]
  rw [commute]
  constructor
  · exact fun h e => h (congrArg _ e)
  · intro h e
    have same := congrArg (R.act (-t)) e
    have cancel (w : V) : R.act (-t) (R.act t w) = w := by
      rw [← R.add,show -t+t=0 by omega,R.zero]
    simp only [cancel] at same
    exact h same

def orbitSetoid (R : Rotation V) : Setoid {v : V // Moving R v} where
  r x y := ∃ t, R.act t x.val = y.val
  iseqv := {
    refl := fun x => ⟨0,R.zero x.val⟩
    symm := by
      rintro x y ⟨t,h⟩
      refine ⟨-t,?_⟩
      rw [← h,← R.add,show -t+t=0 by omega,R.zero]
    trans := by
      rintro x y z ⟨t,h⟩ ⟨s,h'⟩
      exact ⟨s+t,by rw [R.add,h,h']⟩
  }

abbrev Index (R : Rotation V) := Quotient (orbitSetoid R)

noncomputable def rep (R : Rotation V) (i : Index R) : {v : V // Moving R v} :=
  Classical.choose (Quotient.exists_rep i)

theorem rep_class (i : Index R) : Quotient.mk (orbitSetoid R) (rep R i) = i :=
  Classical.choose_spec (Quotient.exists_rep i)

theorem disjoint_reps (i j : Index R) (x y : Int)
    (h : R.act x (rep R i).val = R.act y (rep R j).val) : i = j := by
  have same := congrArg (R.act (-y)) h
  rw [← R.add,← R.add,show -y+y=0 by omega,R.zero] at same
  rw [← rep_class i,← rep_class j]
  exact Quotient.sound (show ∃ t, R.act t (rep R i).val = (rep R j).val from ⟨_,same⟩)

abbrev Periodic (R : Rotation V) := ∀ v, ∃ n : Nat, 0<n ∧ R.act (n:Int) v = v

noncomputable def period (R : Rotation V) (per : Periodic R) (v : V) : Nat :=
  Classical.choose (least (per v))

theorem period_spec (per : Periodic R) (v : V) :
    0 < period R per v ∧ R.act (period R per v : Int) v = v ∧
    ∀ t : Int, 0<t → t < (period R per v : Int) → R.act t v ≠ v := by
  obtain ⟨hp,hm⟩ := Classical.choose_spec (least (per v))
  refine ⟨hp.1,hp.2,?_⟩
  intro t ht hlt eq
  have hi : ((t.toNat:Nat):Int) = t := by omega
  apply hm t.toNat
  · change t.toNat < period R per v
    omega
  · exact ⟨by omega, hi ▸ eq⟩

def InvariantColor (R : Rotation V) (E : V → V → Prop) :=
  ∃ color : V → Bool, (∀ v t, color (R.act t v) = color v) ∧
    ∀ v w, Moving R v → Moving R w → E v w → color v ≠ color w

private theorem quotient_nonbipartite (noColor : ¬ InvariantColor R E) :
    ¬ Bipartite (Adj R E (fun i => (rep R i).val)) := by
  classical
  rintro ⟨color,proper⟩
  let cls (v : V) (hv : Moving R v) : Index R := Quotient.mk (orbitSetoid R) ⟨v,hv⟩
  let c (v : V) := if hv : Moving R v then color (cls v hv) else false
  apply noColor
  refine ⟨c,?_,?_⟩
  · intro v t
    by_cases h : Moving R v
    · have h' := (moving_rotated R v t).2 h
      simp only [c,dif_pos h,dif_pos h']
      exact congrArg color (Quotient.sound (show ∃ s, R.act s (R.act t v) = v from
        ⟨-t,by rw [← R.add,show -t+t=0 by omega,R.zero]⟩))
    · have h' : ¬ Moving R (R.act t v) := by simpa only [moving_rotated] using h
      simp [c,h,h']
  · intro v w hv hw e
    simp only [c,dif_pos hv,dif_pos hw]
    apply proper
    obtain ⟨x,hx⟩ : ∃ x, R.act x (rep R (cls v hv)).val = v :=
      @Quotient.exact _ (orbitSetoid R) _ _ (rep_class (cls v hv))
    obtain ⟨y,hy⟩ : ∃ y, R.act y (rep R (cls w hw)).val = w :=
      @Quotient.exact _ (orbitSetoid R) _ _ (rep_class (cls w hw))
    exact ⟨x,y,by rwa [hx,hy]⟩

theorem moving_quotient_circuit (per : Periodic R) (symm : SymmetricEdges E)
    (independent : ∀ v t, Moving R v → ¬ E v (R.act t v))
    (noColor : ¬ InvariantColor R E) :
    ∃ k v, Moving R v ∧ k % 2 = 1 ∧ 3 ≤ k ∧
      Nonempty (QuotientCircuit R E k (period R per v)) := by
  let r (i : Index R) := (rep R i).val
  have noLoop : ∀ i, ¬ Adj R E r i i := by
    rintro i ⟨x,y,h⟩
    have move : Moving R (R.act x (r i)) := (moving_rotated R _ _).2 (rep R i).property
    apply independent (R.act x (r i)) (y-x) move
    simpa only [← R.add,show y-x+x=y by omega] using h
  obtain ⟨k,i,odd,hk,q⟩ := quotientCircuit_of_nonbipartite r
    (fun i => period R per (r i)) (fun i => (period_spec per (r i)).2.1)
    (fun i => (period_spec per (r i)).2.2) disjoint_reps symm noLoop
    (quotient_nonbipartite noColor)
  exact ⟨k,r i,(rep R i).property,odd,hk,q⟩

end Mizzi.OrbitGraph

namespace Mizzi.Normalize
open Mizzi.Lift
universe u v

structure Bijection (V : Type u) (W : Type v) where
  f : V → W
  inv : W → V
  left : ∀ x, inv (f x) = x
  right : ∀ y, f (inv y) = y

structure RelIso {V : Type u} {W : Type v}
    (E : V → V → Prop) (F : W → W → Prop) extends Bijection V W where
  adj : ∀ x y, E x y ↔ F (f x) (f y)

variable {V : Type u} {W : Type v}

/-- A TF-isomorphism identifies the second graph with a column twist. -/
theorem tf_twist {E : V → V → Prop} {F : W → W → Prop}
    (a b : Bijection V W) (tf : ∀ x y, E x y ↔ F (a.f x) (b.f y)) :
    ∀ x y, F (a.f x) (a.f y) ↔ E x (b.inv (a.f y)) := by
  intro x y
  simpa only [b.right] using (tf x (b.inv (a.f y))).symm

theorem twist_slide {E : V → V → Prop} (sym : ∀ x y, E x y ↔ E y x)
    (p : V → V) (twistedSym : ∀ x y, E x (p y) ↔ E y (p x)) :
    ∀ x y, E (p x) y ↔ E x (p y) := by
  intro x y
  exact (sym (p x) y).trans (twistedSym y x)

def Balanced (R : Rotation V) (E : V → V → Prop) : Prop :=
  ∀ x y t, E x y → E (R.act t x) (R.act (-t) y)

def twist (R : Rotation V) (E : V → V → Prop) (s : Int) : V → V → Prop :=
  fun x y => E x (R.act s y)

theorem slide {R : Rotation V} {E : V → V → Prop} (h : Balanced R E)
    (t : Int) (x y : V) : E (R.act t x) y ↔ E x (R.act t y) := by
  constructor
  · intro e
    have f := h _ _ (-t) e
    rw [← R.add, show -t+t=0 by omega, R.zero, Int.neg_neg] at f
    exact f
  · intro e
    have f := h _ _ t e
    rw [← R.add, show -t+t=0 by omega, R.zero] at f
    exact f

/-- Relabeling both coordinates by a uniform power q shifts the twist
    exponent by 2q, preserving the ordinary isomorphism class. -/
def oddPowerIso {R : Rotation V} {E : V → V → Prop} (h : Balanced R E)
    (q s : Int) : RelIso (twist R E (2*q+s)) (twist R E s) where
  f := R.act q
  inv := R.act (-q)
  left x := by rw [← R.add, show -q+q=0 by omega, R.zero]
  right x := by rw [← R.add, show q+ -q=0 by omega, R.zero]
  adj x y := by
    unfold twist
    rw [slide h q, ← R.add, ← R.add, show q+s+q=2*q+s by omega]

def rescale (R : Rotation V) (d : Int) : Rotation V where
  act t := R.act (t*d)
  zero x := by simp [R.zero]
  add a b x := by simp [Int.add_mul, R.add]

theorem balanced_rescale {R : Rotation V} {E : V → V → Prop}
    (h : Balanced R E) (d : Int) : Balanced (rescale R d) E := by
  intro x y t e
  simpa [rescale] using h x y (t*d) e

theorem split_power_of_two (n : Nat) (hn : 0 < n) :
    ∃ a q : Nat, n = (2^a)*(2*q+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases even : n%2 = 0
    · obtain ⟨a,q,hq⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨a+1,q,?_⟩
      calc
        n = 2*(n/2) := by omega
        _ = 2*((2^a)*(2*q+1)) := by rw [hq]
        _ = 2^(a+1)*(2*q+1) := by rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc]
    · exact ⟨0,n/2,by simp; omega⟩

/-- For any positive common period, one can select a balanced action of
    2-power period and a column twist isomorphic to the original twist. -/
theorem power_two_normalization {R : Rotation V} {E : V → V → Prop}
    (h : Balanced R E) (n : Nat) (hn : 0 < n)
    (period : ∀ x, R.act (n : Int) x = x) :
    ∃ (a : Nat) (T : Rotation V), Balanced T E ∧
      (∀ x, T.act ((2^a : Nat) : Int) x = x) ∧
      Nonempty (RelIso (twist T E 1) (twist R E 1)) := by
  obtain ⟨a,q,hq⟩ := split_power_of_two n hn
  let d := 2*(q : Int)+1
  refine ⟨a, rescale R d, balanced_rescale h d, ?_, ?_⟩
  · intro x
    change R.act (((2^a : Nat) : Int)*d) x = x
    have he : ((2^a : Nat) : Int)*d = (n : Int) := by
      rw [hq]
      simp [d]
    rw [he, period]
  · have e := oddPowerIso h (q : Int) 1
    have he : twist (rescale R d) E 1 = twist R E d := by
      funext x y
      change E x (R.act (1*d) y) = E x (R.act d y)
      rw [Int.one_mul]
    rw [he]
    exact ⟨e⟩


def Moving (R : Rotation V) (v : V) : Prop := R.act 1 v ≠ v

theorem moving_act (R : Rotation V) (t : Int) (x : V) :
    Moving R (R.act t x) ↔ Moving R x := by
  have commute : R.act 1 (R.act t x) = R.act t (R.act 1 x) := by
    rw [← R.add, Int.add_comm, R.add]
  change (R.act 1 (R.act t x) ≠ _) ↔ _
  rw [commute]
  constructor
  · intro h he
    exact h (congrArg (R.act t) he)
  · intro h he
    have he' := congrArg (R.act (-t)) he
    simp only [← R.add, show -t+t=0 by omega, R.zero] at he'
    rw [show -t+(t+1)=1 by omega] at he'
    exact h he'

theorem fixed_all {R : Rotation V} {x : V} (h : ¬Moving R x) (t : Int) :
    R.act t x = x := by
  have hh : R.act 1 x = x := by
    apply Classical.byContradiction
    exact h
  simpa only [Int.one_mul] using R.repeat_fixed hh t

/-- Invariant shifts on vertices are an ordinary isomorphism from a twist
    if their sums match its exponent on each edge between moving vertices. -/
def gaugeIso {R : Rotation V} {E : V → V → Prop} (bal : Balanced R E)
    (s : V → Int) (t : Int) (invar : ∀ q x, s (R.act q x) = s x)
    (edgeSum : ∀ x y, E x y → Moving R x → Moving R y → s x + s y = t) :
    RelIso (twist R E t) E where
  f x := R.act (s x) x
  inv x := R.act (-s x) x
  left x := by dsimp; rw [invar, ← R.add, show -s x+s x=0 by omega, R.zero]
  right x := by dsimp; rw [invar, ← R.add, show s x + -s x=0 by omega, R.zero]
  adj x y := by
    unfold twist
    rw [slide bal (s x), ← R.add]
    by_cases mx : Moving R x
    · by_cases my : Moving R y
      · have same (q : Int) (e : E x (R.act q y)) : s x+s y=t := by
          simpa only [invar] using edgeSum _ _ e mx ((moving_act R q y).2 my)
        constructor <;> intro e
        · rwa [same t e]
        · rwa [←same (s x+s y) e]
      · rw [fixed_all my, fixed_all my]
    · rw [←slide bal, ←slide bal, fixed_all mx, fixed_all mx]

def gaugeWeight (c : Bool) (t : Int) := if c then 1 else t-1

theorem gauge_weight_sum {a b : Bool} (hab : a ≠ b) (t : Int) :
    gaugeWeight a t + gaugeWeight b t = t := by
  cases a <;> cases b <;> simp_all [gaugeWeight] <;> omega

/-- A two-coloring of the moving orbit interaction graph gives an ordinary
    isomorphism between the single-step twist and the base graph. -/
def coloringIso {R : Rotation V} {E : V → V → Prop} (bal : Balanced R E)
    (color : V → Bool) (invar : ∀ q x, color (R.act q x) = color x)
    (proper : ∀ x y, E x y → Moving R x → Moving R y → color x ≠ color y)
    (t : Int) : RelIso (twist R E t) E :=
  gaugeIso bal (fun x => gaugeWeight (color x) t) t
    (fun q x => congrArg (fun b => gaugeWeight b t) (invar q x))
    (fun x y h hx hy => gauge_weight_sum (proper x y h hx hy) t)

theorem asymmetric_not_colorable {R : Rotation V} {E : V → V → Prop}
    (bal : Balanced R E) (moved : ∃ x, Moving R x)
    (rigid : ∀ i : RelIso E E, ∀ v, i.f v = v)
    (color : V → Bool) (invar : ∀ q x, color (R.act q x) = color x)
    (proper : ∀ x y, E x y → Moving R x → Moving R y → color x ≠ color y) : False := by
  obtain ⟨v,hv⟩ := moved
  let iso := coloringIso bal color invar proper 0
  let j : RelIso E E := {iso with
    adj := fun x y => by simpa only [twist, R.zero] using iso.adj x y}
  have h := rigid j v
  change R.act (gaugeWeight (color v) 0) v = v at h
  cases e : color v
  · have hneg : R.act (-1) v = v := by simpa [gaugeWeight, e] using h
    have pos := R.fixed_negative hneg
    exact hv (by simpa using pos)
  · apply hv
    simpa [gaugeWeight, e] using h


theorem no_internal_pair {R : Rotation V} {E : V → V → Prop}
    (bal : Balanced R E) (loopless : ∀ x, ¬E x x)
    (twistLoopless : ∀ x, ¬twist R E 1 x x) (v : V) (a b : Int) :
    ¬E (R.act a v) (R.act b v) := by
  intro edge
  let t := (a+b)/2-a
  have e := bal _ _ t edge
  simp only [← R.add] at e
  by_cases even : (a+b)%2=0
  · have h : -t+b=t+a := by dsimp [t]; omega
    rw [h] at e
    exact loopless _ e
  · have h : -t+b=1+(t+a) := by dsimp [t]; omega
    rw [h, R.add 1 (t+a)] at e
    exact twistLoopless _ e

theorem no_internal_odd {R : Rotation V} {E : V → V → Prop}
    (bal : Balanced R E) (loopless : ∀ x, ¬E x x)
    (n : Nat) (hn : n%2=1) (period : ∀ x, R.act (n:Int) x = x)
    (v : V) (a b : Int) : ¬E (R.act a v) (R.act b v) := by
  intro edge
  let d := if (a+b)%2=0 then 0 else (n:Int)
  have even : (a+b+d)%2=0 := by dsimp [d]; split <;> omega
  have fixed : R.act d v = v := by dsimp [d]; split <;> simp [period, R.zero]
  have e : E (R.act a v) (R.act (b+d) v) := by rw [R.add, fixed]; exact edge
  let t := (a+b+d)/2-a
  have f := bal _ _ t e
  simp only [← R.add] at f
  have h : -t+(b+d)=t+a := by dsimp [t]; omega
  rw [h] at f
  exact loopless _ f

theorem odd_local_of_odd_global {R : Rotation V} (x : V) (d n : Nat)
    (hd : 0<d) (dn : R.act (d:Int) x=x)
    (least : ∀ j : Nat, 0 < j → j < d → R.act (j:Int) x ≠ x)
    (hn : n%2=1) (hp : R.act (n:Int) x=x) : d%2=1 := by
  have red := R.reduce_coordinate dn (n:Int)
  rw [hp, ← Int.ofNat_emod] at red
  have rem : n%d=0 := by
    apply Classical.byContradiction
    intro h
    exact least (n%d) (by omega) (Nat.mod_lt n hd) red.symm
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero rem
  by_cases half : d%2=0
  · have two_d : 2 ∣ d := Nat.dvd_of_mod_eq_zero half
    have two_n := Nat.dvd_trans two_d hdvd
    have h0 := Nat.mod_eq_zero_of_dvd two_n
    omega
  · omega

private theorem halve_odd_period {R : Rotation V} {x : V} {d z : Int}
    (hd : d%2=1) (periodD : R.act d x=x) (double : R.act (2*z) x=x) :
    R.act z x=x := by
  let q := (d+1)/2
  have hq : 2*q = d+1 := by dsimp [q]; omega
  have dq := R.repeat_fixed double q
  have prod := R.repeat_fixed periodD z
  have hprod : (2*z)*q = z+d*z := by
    calc
      (2*z)*q = (2*q)*z := by rw [Int.mul_assoc,Int.mul_comm z q,←Int.mul_assoc]
      _ = (d+1)*z := by rw [hq]
      _ = z+d*z := by rw [Int.add_mul,Int.one_mul,Int.add_comm]
  rw [hprod, R.add, prod] at dq
  exact dq

theorem even_local_of_power_two {R : Rotation V} (x : V) (d a : Nat)
    (move : Moving R x) (periodD : R.act (d:Int) x=x)
    (periodPow : R.act ((2^a : Nat) : Int) x=x) : d%2=0 := by
  by_cases even : d%2=0
  · exact even
  · have odd : (d:Int)%2=1 := by omega
    have shrink (b : Nat) (h : R.act ((2^b : Nat):Int) x=x) : R.act 1 x=x := by
      induction b with
      | zero => simpa using h
      | succ b ih =>
        apply ih
        apply halve_odd_period odd periodD
        simpa [Nat.pow_succ, Int.mul_comm] using h
    exact (move (shrink a periodPow)).elim

end Mizzi.Normalize

namespace Mizzi.Phase

open Mizzi.Lift

private theorem residue_eq {m : Nat} (hm : 0 < m) (x y : Int) :
    residue hm x = residue hm y ↔ x % (m : Int) = y % (m : Int) := by
  constructor
  · intro h
    simpa using congrArg (fun v : Fin m => (v.val : Int)) h
  · intro h
    apply Fin.ext
    exact congrArg Int.toNat h

private theorem shifted_residue {m : Nat} (hm : 0 < m) (x : Int) :
    residue hm (x + (m : Int)) = residue hm x :=
  (residue_eq ..).2 Int.add_emod_self

private theorem reflect_residue {m : Nat} (hm : 0 < m) (c x : Int) :
    reflect hm c (residue hm x) = residue hm (c - x) := by
  apply (residue_eq ..).2
  rw [residue_value, Int.sub_emod c (x % (m : Int)), Int.emod_emod,
    ← Int.sub_emod c x]

private theorem distinct_shift {m : Nat} (hm : 0 < m) (x h : Int)
    (hpos : 0 < h) (hlt : h < (m : Int)) :
    residue hm x ≠ residue hm (x+h) := by
  intro e
  have he := (residue_eq ..).1 e
  have he' : (x+0) % (m : Int) = (x+h) % (m : Int) := by simpa using he
  have hzero := Int.emod_add_cancel_left.1 he'
  rw [Int.emod_eq_of_lt (by omega) hlt] at hzero
  simp at hzero
  omega

/-- An even-phase reflection modulo an even modulus has two distinct fixed labels. -/
theorem even_phase_fixed_pair {m : Nat} (hm : 0 < m)
    (he : (m : Int) % 2 = 0) (c : Int) (hc : c % 2 = 0) :
    ∃ a b : Fin m, a ≠ b ∧ reflect hm c a = a ∧ reflect hm c b = b := by
  let x := c / 2
  let h := (m : Int) / 2
  have hpos : 0 < h := by dsimp [h]; omega
  have hlt : h < (m : Int) := by dsimp [h]; omega
  refine ⟨residue hm x, residue hm (x+h), distinct_shift hm x h hpos hlt, ?_, ?_⟩
  · rw [reflect_residue]
    congr 1
    dsimp [x]
    omega
  · rw [reflect_residue, ← shifted_residue hm (c - (x+h))]
    congr 1
    dsimp [x, h]
    omega

/-- An odd-phase reflection modulo an even modulus has a transposed pair. -/
theorem odd_phase_transposition {m : Nat} (hm : 0 < m)
    (he : (m : Int) % 2 = 0) (c : Int) (hc : c % 2 = 1) :
    ∃ a b : Fin m, a ≠ b ∧ reflect hm c a = b ∧ reflect hm c b = a := by
  refine ⟨residue hm 0, residue hm c, ?_, ?_, ?_⟩
  · intro e
    have hc0 := (residue_eq ..).1 e
    have hd := Int.dvd_of_emod_eq_zero he
    have hred := Int.emod_emod_of_dvd c hd
    simp at hc0
    omega
  · rw [reflect_residue, Int.sub_zero]
  · rw [reflect_residue, Int.sub_self]

/-- For an odd modulus at least three a reflection has a fixed point and a
    transposed pair; all three labels are distinct. -/
theorem odd_modulus_labels {m : Nat} (hm : 0 < m) (hthree : 3 ≤ m)
    (ho : (m : Int) % 2 = 1) (c : Int) :
    ∃ u a b : Fin m, u ≠ a ∧ u ≠ b ∧ a ≠ b ∧ reflect hm c u = u ∧
      reflect hm c a = b ∧ reflect hm c b = a := by
  let lifted := if c % 2 = 0 then c else c + (m : Int)
  let x := lifted / 2
  have even : lifted % 2 = 0 := by dsimp [lifted]; split <;> omega
  have twice : x+x = lifted := by dsimp [x]; omega
  have eqref (z : Int) : residue hm (c-z) = residue hm (lifted-z) := by
    dsimp [lifted]
    split
    · rfl
    · rw [show c+(m:Int)-z = (c-z)+(m:Int) by omega, shifted_residue]
  have h1 (y : Int) := distinct_shift hm y 1 (by omega) (by omega)
  have h2 (y : Int) := distinct_shift hm y 2 (by omega) (by omega)
  refine ⟨residue hm x, residue hm (x+1), residue hm (x-1), h1 _, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [show x-1+1 = x by omega] using (h1 (x-1)).symm
  · simpa only [show x-1+2 = x+1 by omega] using (h2 (x-1)).symm
  all_goals
    rw [reflect_residue, eqref]
    congr 1
    omega


/-- The two graphs are represented on one vertex set, with the second
    obtained from the first by twisting the column vertex.  The selected
    orbit cycle and even smallest orbit yield the asymmetric cycle pattern. -/
theorem pair_cycles {V : Type} {E : V → V → Prop} {k m : Nat}
    (S : OrbitCycle E k m) (rotation : V → V)
    (advance : ∀ i x, i < k →
      rotation (S.vertex (i+1) x) = S.vertex (i+1) (x+1))
    (hk : 3 ≤ k) (ho : k%2 = 1) (hm : 0 < m) (he : (m : Int)%2 = 0) :
    let B := fun x y => E x (rotation y)
    (HasTwoDisjointCycles E k ∧ HasCycle B (2*k)) ∨
    (HasTwoDisjointCycles B k ∧ HasCycle E (2*k)) := by
  let T := S.twist rotation advance
  let c := zig S.sum 0 k
  have hT : zig T.sum 0 k = c-1 := twist_constant S rotation advance ho
  have P := S.toPathFamily hm ho
  have R := T.toPathFamily hm ho
  rw [hT] at R
  by_cases even : c%2 = 0
  · obtain ⟨a,b,hab,ha,hb⟩ := even_phase_fixed_pair hm he c even
    obtain ⟨v,w,hvw,hv,hw⟩ := odd_phase_transposition hm he (c-1) (by omega)
    exact Or.inl ⟨fixedPair P hk hab ha hb, transpositionCycle R hk hvw hv hw⟩
  · obtain ⟨a,b,hab,ha,hb⟩ := even_phase_fixed_pair hm he (c-1) (by omega)
    obtain ⟨v,w,hvw,hv,hw⟩ := odd_phase_transposition hm he c (by omega)
    exact Or.inr ⟨fixedPair R hk hab ha hb, transpositionCycle P hk hvw hv hw⟩

/-- On an odd smallest orbit, the same starting labels give both lengths. -/
theorem asymmetric_cycles {V : Type} {E : V → V → Prop} {k m : Nat}
    (S : OrbitCycle E k m) (hk : 3 ≤ k) (ho : k%2 = 1)
    (hm : 0 < m) (hthree : 3 ≤ m) (hmOdd : (m : Int)%2 = 1) :
    HasCycle E k ∧ HasCycle E (2*k) := by
  obtain ⟨u,a,b,_,_,hab,hu,ha,hb⟩ := odd_modulus_labels hm hthree hmOdd (zig S.sum 0 k)
  have P := S.toPathFamily hm ho
  exact ⟨⟨P.path u, fixedCycle P hk hu⟩, transpositionCycle P hk hab ha hb⟩


/-- From an odd circuit of actual moving orbits with even least size. -/
theorem from_even_quotient {V : Type} {R : Rotation V} {E : V → V → Prop} {k m : Nat}
    (Q : QuotientCircuit R E k m)
    (balanced : ∀ v w t, E v w → E (R.act t v) (R.act (-t) w))
    (hk : 3 ≤ k) (ho : k%2 = 1) (hm : 0 < m) (he : (m : Int)%2 = 0) :
    let B := fun x y => E x (R.act 1 y)
    (HasTwoDisjointCycles E k ∧ HasCycle B (2*k)) ∨
    (HasTwoDisjointCycles B k ∧ HasCycle E (2*k)) :=
  pair_cycles (Q.toOrbitCycle balanced) (R.act 1)
    (fun i x _ => Q.advance balanced (i+1) x) hk ho hm he

/-- From an odd circuit of actual moving orbits with odd least size. -/
theorem from_odd_quotient {V : Type} {R : Rotation V} {E : V → V → Prop} {k m : Nat}
    (Q : QuotientCircuit R E k m)
    (balanced : ∀ v w t, E v w → E (R.act t v) (R.act (-t) w))
    (hk : 3 ≤ k) (ho : k%2 = 1) (hm : 0 < m) (hthree : 3 ≤ m) (he : (m : Int)%2 = 1) :
    HasCycle E k ∧ HasCycle E (2*k) :=
  asymmetric_cycles (Q.toOrbitCycle balanced) hk ho hm hthree he

end Mizzi.Phase

namespace Mizzi.Assembly
open Mizzi.Lift Mizzi.Normalize Mizzi.Phase
variable {V : Type} {E : V → V → Prop} {R : Rotation V}

/-- A nonisomorphic single-step twist under a balanced rotation of 2-power
    period has the disjoint-cycle / double-length-cycle pattern. -/
theorem pair (balanced : Balanced R E)
    (symm : OddWalk.SymmetricEdges E) (loopless : ∀ v, ¬ E v v)
    (twistLoopless : ∀ v, ¬ twist R E 1 v v)
    (noniso : ¬ Nonempty (RelIso (twist R E 1) E))
    (a : Nat) (global : ∀ v, R.act ((2^a : Nat) : Int) v = v) :
    ∃ k, k%2 = 1 ∧
      ((HasTwoDisjointCycles E k ∧ HasCycle (twist R E 1) (2*k)) ∨
       (HasTwoDisjointCycles (twist R E 1) k ∧ HasCycle E (2*k))) := by
  have per : OrbitGraph.Periodic R := fun v => ⟨2^a,Nat.pow_pos (by decide : 0<2),global v⟩
  have independent : ∀ v t, OrbitGraph.Moving R v → ¬ E v (R.act t v) := by
    intro v t _
    simpa only [R.zero] using no_internal_pair balanced loopless twistLoopless v 0 t
  have notColored : ¬ OrbitGraph.InvariantColor R E := by
    rintro ⟨c,inv,proper⟩
    exact noniso ⟨coloringIso balanced c (fun t v => inv v t)
      (fun x y h hx hy => proper x y hx hy h) 1⟩
  obtain ⟨k,v,moves,odd,hk,⟨q⟩⟩ :=
    OrbitGraph.moving_quotient_circuit per symm independent notColored
  obtain ⟨positive,fixes,_⟩ := OrbitGraph.period_spec per v
  have even := even_local_of_power_two v (OrbitGraph.period R per v) a moves fixes (global v)
  exact ⟨k,odd,from_even_quotient q balanced hk odd positive (by omega)⟩

/-- An asymmetric graph with a nontrivial balanced rotation of odd order
    has a simple odd circuit in its moving-orbit quotient. -/
theorem asymmetric_quotient (balanced : Balanced R E)
    (symm : OddWalk.SymmetricEdges E) (loopless : ∀ v, ¬ E v v)
    (moved : ∃ v, Moving R v)
    (rigid : ∀ p : RelIso E E, ∀ v, p.f v = v)
    (n : Nat) (nOdd : n%2=1) (global : ∀ v, R.act (n:Int) v = v) :
    ∃ k m, k%2=1 ∧ 3≤k ∧ 3≤m ∧ m%2=1 ∧ Nonempty (QuotientCircuit R E k m) := by
  have per : OrbitGraph.Periodic R := fun v => ⟨n,by omega,global v⟩
  have independent : ∀ v t, OrbitGraph.Moving R v → ¬ E v (R.act t v) := by
    intro v t _
    simpa only [R.zero] using no_internal_odd balanced loopless n nOdd global v 0 t
  have notColored : ¬ OrbitGraph.InvariantColor R E := by
    rintro ⟨c,inv,proper⟩
    exact asymmetric_not_colorable balanced moved rigid c (fun t v => inv v t)
      (fun x y h hx hy => proper x y hx hy h)
  obtain ⟨k,v,moves,odd,hk,⟨q⟩⟩ :=
    OrbitGraph.moving_quotient_circuit per symm independent notColored
  let d := OrbitGraph.period R per v
  obtain ⟨positive,fixes,first⟩ := OrbitGraph.period_spec per v
  have minPeriod : ∀ j : Nat, 0<j → j<d → R.act (j:Int) v ≠ v := by
    intro j hj hlt
    exact first j (by omega) (by exact_mod_cast hlt)
  have dOdd : d%2=1 := odd_local_of_odd_global v d n positive fixes minPeriod nOdd (global v)
  have dNe : d≠1 := by
    intro h
    change R.act (d:Int) v = v at fixes
    rw [h] at fixes
    exact moves fixes
  exact ⟨k,d,odd,hk,by omega,dOdd,⟨q⟩⟩

theorem asymmetric (balanced : Balanced R E)
    (symm : OddWalk.SymmetricEdges E) (loopless : ∀ v, ¬ E v v)
    (moved : ∃ v, Moving R v)
    (rigid : ∀ p : RelIso E E, ∀ v, p.f v = v)
    (n : Nat) (nOdd : n%2=1) (global : ∀ v, R.act (n:Int) v = v) :
    ∃ k, k%2=1 ∧ HasCycle E k ∧ HasCycle E (2*k) := by
  obtain ⟨k,m,odd,hk,hm,hmOdd,⟨q⟩⟩ :=
    asymmetric_quotient balanced symm loopless moved rigid n nOdd global
  exact ⟨k,odd,from_odd_quotient q balanced hk odd (by omega) hm (by omega)⟩

end Mizzi.Assembly

namespace Mizzi.Perm
open Mizzi.Lift Mizzi.Normalize
universe u
variable {V : Type u}

private def iterate (f : V → V) : Nat → V → V
  | 0, x => x
  | n+1, x => f (iterate f n x)

private def power (p : Bijection V V) : Int → V → V
  | .ofNat n => iterate p.f n
  | .negSucc n => iterate p.inv (n+1)

private theorem power_next (p : Bijection V V) (t : Int) (x : V) :
    power p (t+1) x = p.f (power p t x) := by
  cases t with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact (p.right x).symm
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by simp [Int.negSucc_eq]; omega]
      exact (p.right _).symm

private theorem power_prev (p : Bijection V V) (t : Int) (x : V) :
    power p (t-1) x = p.inv (power p t x) := by
  have h := congrArg p.inv (power_next p (t-1) x)
  rw [show t-1+1 = t by omega, p.left] at h
  exact h.symm

private theorem int_steps (P : Int → Prop) (hz : P 0)
    (next : ∀ t, P t → P (t+1)) (prev : ∀ t, P t → P (t-1)) : ∀ t, P t := by
  intro t
  cases t with
  | ofNat n =>
    induction n with
    | zero => exact hz
    | succ n ih => exact next (.ofNat n) ih
  | negSucc n =>
    induction n with
    | zero => exact prev 0 hz
    | succ n ih => exact prev (.negSucc n) ih

def rotation (p : Bijection V V) : Rotation V where
  act := power p
  zero _ := rfl
  add s t x := by
    apply int_steps (fun s => power p (s+t) x = power p s (power p t x)) _ _ _ s
    · simp [power, iterate]
    · intro a ha
      rw [show a+1+t = (a+t)+1 by omega, power_next, power_next, ha]
    · intro a ha
      rw [show a-1+t = (a+t)-1 by omega, power_prev, power_prev, ha]

@[simp] theorem rotation_one (p : Bijection V V) (x : V) : (rotation p).act 1 x = p.f x := rfl

theorem balanced_of_slide {E : V → V → Prop} (p : Bijection V V)
    (slide : ∀ x y, E (p.f x) y ↔ E x (p.f y)) : Balanced (rotation p) E := by
  intro x y t h
  change E (power p t x) (power p (-t) y)
  apply int_steps (fun s => E (power p s x) (power p (-s) y)) _ _ _ t
  · exact h
  · intro s hs
    rw [power_next, show -(s+1) = -s-1 by omega, power_prev, slide, p.right]
    exact hs
  · intro s hs
    rw [power_prev, show -(s-1) = -s+1 by omega, power_next, ← slide, p.right]
    exact hs

private theorem duplicate (n : Nat) (f : Nat → Fin n) :
    ∃ i j : Nat, i < j ∧ f i = f j := by
  induction n with
  | zero => exact Fin.elim0 (f 0)
  | succ n ih =>
    classical
    by_cases hd : ∃ i j : Nat, i < j ∧ f i = f j
    · exact hd
    have cut : ∃ b : Nat, ∀ t, (f (b+t)).val < n := by
      by_cases hit : ∃ a, (f a).val = n
      · obtain ⟨a,ha⟩ := hit
        refine ⟨a+1, fun t => ?_⟩
        have hh := (f (a+1+t)).isLt
        by_cases he : (f (a+1+t)).val = n
        · exact False.elim (hd ⟨a,a+1+t,by omega, Fin.ext (ha.trans he.symm)⟩)
        · omega
      · refine ⟨0, fun t => ?_⟩
        have hh := (f (0+t)).isLt
        have he : (f (0+t)).val ≠ n := fun he => hit ⟨_,he⟩
        omega
    obtain ⟨b,hb⟩ := cut
    obtain ⟨i,j,hij,he⟩ := ih (fun t => ⟨(f (b+t)).val, hb t⟩)
    exact ⟨b+i,b+j,by omega,Fin.ext (congrArg (fun z : Fin n => z.val) he)⟩

theorem point_period {n : Nat} (R : Rotation (Fin n)) (x : Fin n) :
    ∃ m : Nat, 0 < m ∧ R.act m x = x := by
  obtain ⟨i,j,hij,he⟩ := duplicate n (fun t => R.act t x)
  refine ⟨j-i, by omega, ?_⟩
  have hh := R.difference_fixed he.symm
  rw [show (↑(j-i) : Int) = (j : Int) - i by omega]; exact hh

theorem finite_period {n : Nat} (R : Rotation (Fin n)) :
    ∃ m : Nat, 0 < m ∧ ∀ x, R.act m x = x := by
  have build (b : Nat) : ∃ m : Nat, 0 < m ∧ ∀ x : Fin n, x.val < b → R.act m x = x := by
    induction b with
    | zero => exact ⟨1,by decide, fun _ h => by omega⟩
    | succ b ih =>
      obtain ⟨m,hm,hold⟩ := ih
      by_cases hn : b < n
      · let v : Fin n := ⟨b,hn⟩
        obtain ⟨q,hq,hnew⟩ := point_period R v
        refine ⟨m*q,Nat.mul_pos hm hq, fun x hx => ?_⟩
        by_cases hl : x.val < b
        · simpa [Int.ofNat_mul] using R.repeat_fixed (hold x hl) (q : Int)
        · have he : x = v := Fin.ext (by dsimp [v]; omega)
          rw [he]
          simpa [Int.ofNat_mul, Int.mul_comm] using R.repeat_fixed hnew (m : Int)
      · refine ⟨m,hm,fun x _ => hold x ?_⟩
        have := x.isLt
        omega
  obtain ⟨m,hm,hh⟩ := build n
  exact ⟨m,hm,fun x => hh x x.isLt⟩

def compose {W : Type u} (a : Bijection V W) (b : Bijection W V) : Bijection V V where
  f x := b.f (a.f x)
  inv y := a.inv (b.inv y)
  left x := by simp [b.left, a.left]
  right y := by simp [a.right, b.right]

def inverse {W : Type u} (a : Bijection V W) : Bijection W V where
  f := a.inv
  inv := a.f
  left := a.right
  right := a.left

private theorem odd_period {n : Nat} {E : Fin n → Fin n → Prop} (R : Rotation (Fin n))
    (hb : Balanced R E) (asym : ∀ p : RelIso E E, ∀ x, p.f x = x) :
    ∃ m : Nat, 0 < m ∧ m%2=1 ∧ ∀ x, R.act m x = x := by
  obtain ⟨m,⟨hm,hper⟩,hmin⟩ := Mizzi.OddWalk.least (finite_period R)
  refine ⟨m,hm,?_,hper⟩
  by_cases ho : m%2=1
  · exact ho
  let q := m/2
  have hmq : (m : Int) = q+q := by dsimp [q]; omega
  have hinv (x : Fin n) : R.act (- (q : Int)) x = R.act q x := by
    calc R.act (-(q : Int)) x = R.act (-(q : Int)) (R.act m x) := congrArg _ (hper x).symm
         _ = R.act q x := by rw [← R.add, show -(q : Int)+m=q by omega]
  let p : RelIso E E := {
    f := R.act q
    inv := R.act (-(q : Int))
    left := fun x => by rw [← R.add, show -(q : Int)+q=0 by omega, R.zero]
    right := fun x => by rw [← R.add, show (q : Int) + -q=0 by omega, R.zero]
    adj := fun x y => by
      constructor
      · intro he
        simpa only [hinv] using hb x y q he
      · intro he
        change E (R.act q x) (R.act q y) at he
        have hh := hb _ _ (-(q : Int)) he
        rw [← R.add, show -(q : Int)+q=0 by omega, R.zero, ← R.add,
          show -(-(q : Int)) + q = m by omega, hper] at hh
        exact hh
  }
  exact False.elim (hmin q (by dsimp [q]; omega) ⟨by dsimp [q]; omega, asym p⟩)

theorem asymmetric_from_tf {n : Nat} {E : Fin n → Fin n → Prop}
    (a b : Bijection (Fin n) (Fin n))
    (sym : ∀ x y, E x y ↔ E y x)
    (tf : ∀ x y, E x y ↔ E (a.f x) (b.f y))
    (different : ∃ x, a.f x ≠ b.f x)
    (asym : ∀ p : RelIso E E, ∀ x, p.f x = x) :
    ∃ R : Rotation (Fin n), Balanced R E ∧ (∃ x, R.act 1 x ≠ x) ∧
      ∃ m : Nat, 0 < m ∧ m%2=1 ∧ ∀ x, R.act m x = x := by
  let p := compose (inverse b) a
  have swap (x y) : E x y ↔ E (b.f x) (a.f y) := (sym x y).trans ((tf y x).trans (sym _ _))
  have pair (x y) : E x y ↔ E (p.f x) (p.inv y) := by
    simpa [p,compose,inverse,b.right,a.right] using
      (swap (b.inv x) (a.inv y)).symm.trans (tf (b.inv x) (a.inv y))
  have hb := balanced_of_slide p (E:=E) (fun x y => by
    simpa [p.left] using (pair x (p.f y)).symm)
  obtain ⟨x,hx⟩ := different
  refine ⟨rotation p,hb,⟨b.f x,?_⟩,odd_period _ hb asym⟩
  simpa [p,compose,inverse,b.left] using hx


theorem cousin_rot {W : Type u} {E : V → V → Prop} {H : W → W → Prop}
    (a b : Bijection V W) (sym : ∀ x y, E x y ↔ E y x)
    (hsym : ∀ x y, H x y ↔ H y x)
    (tf : ∀ x y, E x y ↔ H (a.f x) (b.f y)) :
    ∃ R : Rotation V, Balanced R E ∧ Nonempty (RelIso (twist R E 1) H) := by
  let p := compose a (inverse b)
  have ht (x y) : H (a.f x) (a.f y) ↔ E x (p.f y) := tf_twist a b tf x y
  have htw (x y) : E x (p.f y) ↔ E y (p.f x) := (ht x y).symm.trans ((hsym _ _).trans (ht y x))
  exact ⟨rotation p,balanced_of_slide p (twist_slide sym p.f htw),
    ⟨{toBijection := a, adj := fun x y => (ht x y).symm}⟩⟩

end Mizzi.Perm

namespace Mizzi.TF
open Mizzi.Lift Mizzi.Normalize
variable {V W X : Type}

def symm {E : V → V → Prop} {F : W → W → Prop} (p : RelIso E F) : RelIso F E where
  f := p.inv
  inv := p.f
  left := p.right
  right := p.left
  adj x y := by simpa only [p.right] using (p.adj (p.inv x) (p.inv y)).symm

def trans {E : V → V → Prop} {F : W → W → Prop} {G : X → X → Prop}
    (p : RelIso E F) (q : RelIso F G) : RelIso E G where
  f x := q.f (p.f x)
  inv x := p.inv (q.inv x)
  left x := by simp [q.left, p.left]
  right x := by simp [p.right, q.right]
  adj x y := (p.adj x y).trans (q.adj (p.f x) (p.f y))

theorem inj {E : V → V → Prop} {F : W → W → Prop} (p : RelIso E F)
    {x y : V} (h : p.f x = p.f y) : x = y := by
  simpa only [p.left] using congrArg p.inv h

theorem cycleMap {E : V → V → Prop} {F : W → W → Prop} {k : Nat}
    (p : RelIso E F) {f : Nat → V} (cycle : IsCycle E k f) :
    IsCycle F k (fun i => p.f (f i)) where
  length_ge := cycle.length_ge
  closed := congrArg p.f cycle.closed
  edges i hi := (p.adj _ _).mp (cycle.edges i hi)
  injective i j hi hj same := cycle.injective i j hi hj (inj p same)

theorem cyclesMap {E : V → V → Prop} {F : W → W → Prop} {k : Nat}
    (p : RelIso E F) : HasCycle E k → HasCycle F k := by
  rintro ⟨f,h⟩
  exact ⟨_,cycleMap p h⟩

theorem disjointMap {E : V → V → Prop} {F : W → W → Prop} {k : Nat}
    (p : RelIso E F) : HasTwoDisjointCycles E k → HasTwoDisjointCycles F k := by
  rintro ⟨f,g,hf,hg,disjoint⟩
  exact ⟨_,_,cycleMap p hf,cycleMap p hg,fun i j hi hj same => disjoint i j hi hj (inj p same)⟩

/-- Every pair of nonisomorphic finite simple graphs related by a two-fold
    isomorphism exhibits the conjectured simple-cycle pattern. -/
theorem cousin {n m : Nat} {E : Fin n → Fin n → Prop} {F : Fin m → Fin m → Prop}
    (esym : ∀ x y, E x y ↔ E y x) (fsym : ∀ x y, F x y ↔ F y x)
    (eLoopless : ∀ x, ¬E x x) (fLoopless : ∀ x, ¬F x x)
    (noniso : ¬Nonempty (RelIso E F))
    (a b : Bijection (Fin n) (Fin m)) (tf : ∀ x y, E x y ↔ F (a.f x) (b.f y)) :
    ∃ k, k%2=1 ∧
      ((HasTwoDisjointCycles E k ∧ HasCycle F (2*k)) ∨
       (HasTwoDisjointCycles F k ∧ HasCycle E (2*k))) := by
  obtain ⟨R,balanced,⟨j⟩⟩ := Perm.cousin_rot a b esym fsym tf
  obtain ⟨d,hd,allFixed⟩ := Perm.finite_period R
  obtain ⟨e,T,bal,period,⟨powerIso⟩⟩ := power_two_normalization balanced d hd allFixed
  let i := trans powerIso j
  have tl x : ¬twist T E 1 x x := fun h => fLoopless _ ((i.adj x x).mp h)
  have ni : ¬Nonempty (RelIso (twist T E 1) E) := by
    rintro ⟨p⟩
    exact noniso ⟨trans (symm p) i⟩
  obtain ⟨k,odd,alt⟩ := Assembly.pair bal (fun x y h => (esym x y).mp h) eLoopless tl ni e period
  refine ⟨k,odd,?_⟩
  rcases alt with ⟨two,one⟩|⟨two,one⟩
  · exact Or.inl ⟨two,cyclesMap i one⟩
  · exact Or.inr ⟨disjointMap i two,one⟩

/-- An asymmetric graph admitting a nondiagonal two-fold automorphism
    contains two simple cycles of lengths k and 2k for some odd k. -/
theorem asymmetric {n : Nat} {E : Fin n → Fin n → Prop}
    (esym : ∀ x y, E x y ↔ E y x) (loopless : ∀ x, ¬E x x)
    (rigid : ∀ p : RelIso E E, ∀ x, p.f x=x)
    (a b : Bijection (Fin n) (Fin n)) (different : ∃ x, a.f x ≠ b.f x)
    (tf : ∀ x y, E x y ↔ E (a.f x) (b.f y)) :
    ∃ k, k%2=1 ∧ HasCycle E k ∧ HasCycle E (2*k) := by
  obtain ⟨R,balanced,moves,d,_,odd,period⟩ := Perm.asymmetric_from_tf a b esym tf different rigid
  exact Assembly.asymmetric balanced (fun x y h => (esym x y).mp h)
    loopless moves rigid d odd period

end Mizzi.TF

namespace Mizzi.TF
open Mizzi.Lift Mizzi.Normalize

def HasDisjointCycles {V : Type} (E : V → V → Prop) (r s : Nat) : Prop :=
  ∃ f g, IsCycle E r f ∧ IsCycle E s g ∧
    ∀ i j, i < r → j < s → f i ≠ g j

/-- A fixed point and a transposition of the return map use three different
    path labels. They give simple cycles of different lengths with disjoint
    vertex sets. -/
theorem disjoint_reflection_orbits {V A : Type} {E : V → V → Prop}
    {k : Nat} {ret : A → A} (P : PathFamily E k ret) (hk : 3 ≤ k)
    {u a b : A} (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    (hu : ret u=u) (ha : ret a=b) (hb : ret b=a) :
    HasDisjointCycles E k (2*k) := by
  refine ⟨P.path u, joinedPath P a b, fixedCycle P hk hu,
    transpositionIsCycle P hk hab ha hb, ?_⟩
  intro i j hi hj h
  by_cases first : j<k
  · simp only [joinedPath, if_pos first] at h
    exact hua (P.separate _ _ _ _ hi first h).1
  · simp only [joinedPath, if_neg first] at h
    exact hub (P.separate _ _ _ _ hi (by omega) h).1

/-- The cycles in the asymmetric assertion may be chosen vertex-disjoint. -/
theorem asymmetric_disjoint {n : Nat} {E : Fin n → Fin n → Prop}
    (esym : ∀ x y, E x y ↔ E y x) (loopless : ∀ x, ¬E x x)
    (rigid : ∀ p : RelIso E E, ∀ x, p.f x=x)
    (a b : Bijection (Fin n) (Fin n)) (different : ∃ x, a.f x ≠ b.f x)
    (tf : ∀ x y, E x y ↔ E (a.f x) (b.f y)) :
    ∃ k, k%2=1 ∧ HasDisjointCycles E k (2*k) := by
  obtain ⟨R,bal,moved,d,_,odd,global⟩ := Perm.asymmetric_from_tf a b esym tf different rigid
  obtain ⟨k,m,kOdd,hk,hm,hmOdd,⟨Q⟩⟩ := Assembly.asymmetric_quotient bal
    (fun x y h => (esym x y).mp h) loopless moved rigid d odd global
  let S := Q.toOrbitCycle bal
  have pos : 0 < m := by omega
  have P := S.toPathFamily pos kOdd
  obtain ⟨u,v,w,huv,huw,hvw,hu,hv,hw⟩ :=
    Phase.odd_modulus_labels pos hm (by omega) (zig S.sum 0 k)
  exact ⟨k,kOdd,disjoint_reflection_orbits P hk huv huw hvw hu hv hw⟩

end Mizzi.TF

/-! Reduction from isomorphisms of canonical double covers to two-fold
isomorphisms of their bases. No assumption about distinct neighborhoods is needed. -/
namespace Mizzi.Cover
open Mizzi.Normalize Mizzi.OddWalk
universe u v
variable {V : Type u} {W : Type v} {E : V → V → Prop} {F : W → W → Prop}

def CDC (E : V → V → Prop) (x y : V × Bool) : Prop := E x.1 y.1 ∧ x.2 ≠ y.2

def Connected (E : V → V → Prop) := ∀ x y, Reach E x y

/-- Induced by a single base automorphism and an optional global layer exchange. -/
def Standard (φ : RelIso (CDC E) (CDC E)) : Prop :=
  ∃ g : RelIso E E, ∃ c : Bool, ∀ x b, φ.f (x,b) = (g.f x, if b then !c else c)

def Unstable (E : V → V → Prop) := ∃ φ : RelIso (CDC E) (CDC E), ¬ Standard φ

private theorem boolean_step {a b c d : Bool} (h : a ≠ b) (h₁ : a ≠ d) (h₂ : b ≠ c) :
    c = a ∧ d = b := by
  revert h h₁ h₂
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem constant_layers (φ : RelIso (CDC E) (CDC F)) (conn : Connected E)
    (nonbip : ¬ Bipartite E) : ∃ c : Bool, ∀ x,
    (φ.f (x,false)).2 = c ∧ (φ.f (x,true)).2 = !c := by
  let l := fun x b => (φ.f (x,b)).2
  have cross (x y) (h : E x y) (b : Bool) : l x b ≠ l y (!b) :=
    ((φ.adj (x,b) (y,!b)).mp ⟨h, by change b ≠ !b; cases b <;> decide⟩).2
  have exists_start : ∃ x, l x false ≠ l x true := by
    apply Classical.byContradiction
    intro h
    apply nonbip
    refine ⟨fun x => l x false, ?_⟩
    intro x y e
    have hy : l y false = l y true := Classical.byContradiction fun hn => h ⟨y,hn⟩
    change l x false ≠ l y false
    rw [hy]
    exact cross x y e false
  obtain ⟨x,hx⟩ := exists_start
  let c := l x false
  have base : l x false = c ∧ l x true = !c := by
    refine ⟨rfl,?_⟩
    dsimp [c]
    cases h0 : l x false <;> cases h1 : l x true <;> simp_all
  refine ⟨c, ?_⟩
  intro y
  obtain ⟨n,f,first,last,edges⟩ := conn x y
  have walk (i : Nat) (hi : i ≤ n) : l (f i) false = c ∧ l (f i) true = !c := by
    induction i with
    | zero => simpa [first] using base
    | succ i ih =>
      obtain ⟨h0,h1⟩ := ih (by omega)
      have edge := edges i (by omega)
      have hne : l (f i) false ≠ l (f i) true := by rw [h0,h1]; cases c <;> decide
      have h := boolean_step hne (cross _ _ edge false) (cross _ _ edge true)
      exact ⟨h.1.trans h0,h.2.trans h1⟩
  simpa only [last] using walk n (by omega)

private def side (c b : Bool) : Bool := if b then !c else c

private theorem side_inj (c b d : Bool) (h : side c b = side c d) : b = d := by
  cases c <;> cases b <;> cases d <;> simp_all [side]

private def layerMap (φ : RelIso (CDC E) (CDC F)) (c : Bool)
    (h : ∀ x b, (φ.f (x,b)).2 = side c b) (b : Bool) : Bijection V W where
  f x := (φ.f (x,b)).1
  inv y := (φ.inv (y,side c b)).1
  left x := by
    have he : ((φ.f (x,b)).1, side c b) = φ.f (x,b) := Prod.ext rfl (h x b).symm
    change (φ.inv ((φ.f (x,b)).1,side c b)).1 = x
    rw [he, φ.left]
  right y := by
    let z := φ.inv (y,side c b)
    have hz : φ.f z = (y,side c b) := φ.right _
    have hb : z.2 = b := side_inj c _ _ ((h z.1 z.2).symm.trans (congrArg Prod.snd hz))
    have he : (z.1,b) = z := Prod.ext rfl hb.symm
    change (φ.f (z.1,b)).1 = y
    rw [he,hz]

structure Splitting (φ : RelIso (CDC E) (CDC F)) where
  a : Bijection V W
  b : Bijection V W
  c : Bool
  low : ∀ x, φ.f (x,false) = (a.f x,c)
  high : ∀ x, φ.f (x,true) = (b.f x,!c)
  tf : ∀ x y, E x y ↔ F (a.f x) (b.f y)

theorem split_cover (φ : RelIso (CDC E) (CDC F)) (conn : Connected E)
    (nonbip : ¬ Bipartite E) : Nonempty (Splitting φ) := by
  obtain ⟨c,hc⟩ := constant_layers φ conn nonbip
  have h (x) (b) : (φ.f (x,b)).2 = side c b := by cases b; exact (hc x).1; exact (hc x).2
  let a := layerMap φ c h false
  let b := layerMap φ c h true
  have h0 (x) : φ.f (x,false) = (a.f x,c) := Prod.ext rfl (hc x).1
  have h1 (x) : φ.f (x,true) = (b.f x,!c) := Prod.ext rfl (hc x).2
  refine ⟨⟨a,b,c,h0,h1,?_⟩⟩
  intro x y
  have eq := φ.adj (x,false) (y,true)
  rw [h0,h1] at eq
  cases c <;> simpa [CDC] using eq

theorem cousinTF (φ : RelIso (CDC E) (CDC F)) (conn : Connected E)
    (nonbip : ¬ Bipartite E) :
    ∃ a b : Bijection V W, ∀ x y, E x y ↔ F (a.f x) (b.f y) := by
  obtain ⟨s⟩ := split_cover φ conn nonbip
  exact ⟨s.a,s.b,s.tf⟩

theorem unstableTF (hu : Unstable E) (conn : Connected E) (nonbip : ¬ Bipartite E) :
    ∃ a b : Bijection V V, (∃ x, a.f x ≠ b.f x) ∧ (∀ x y, E x y ↔ E (a.f x) (b.f y)) := by
  obtain ⟨φ,hφ⟩ := hu
  obtain ⟨s⟩ := split_cover φ conn nonbip
  refine ⟨s.a,s.b,?_,s.tf⟩
  apply Classical.byContradiction
  intro h
  have same (x) : s.a.f x = s.b.f x := Classical.byContradiction fun hn => h ⟨x,hn⟩
  apply hφ
  refine ⟨{ toBijection := s.a, adj := fun x y => by simpa only [same y] using s.tf x y },
    s.c,?_⟩
  intro x b
  cases b
  · exact s.low x
  · simpa only [same x] using s.high x

end Mizzi.Cover

/-! # Mizzi's odd-cycle conjecture for canonical double covers

Reference: Russell Mizzi, "Lifting and Folding: A Framework for Unstable
Graphs and TF-Cousins", arXiv:2603.27559v4, section 7 (16 November 2026).

Every finite graph can be labelled by `Fin n`. The cycle predicates below
describe simple subgraphs and allow chords. The proof also works when vertices
have identical neighborhoods.
-/
namespace Mizzi
open Normalize Lift

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ x y, adj x y ↔ adj y x
  loopless : ∀ x, ¬ adj x x

def Graph.Asymmetric {n} (G : Graph n) := ∀ p : RelIso G.adj G.adj, ∀ x, p.f x = x

/-- The first assertion of the conjecture. Isomorphic double covers of
nonisomorphic base graphs force the two-short-cycles / one-long-cycle pattern. -/
theorem common_double_cover {n m : Nat} (G : Graph n) (H : Graph m)
    (connected : Cover.Connected G.adj) (nonbipartite : ¬ OddWalk.Bipartite G.adj)
    (different : ¬ Nonempty (RelIso G.adj H.adj))
    (covers : Nonempty (RelIso (Cover.CDC G.adj) (Cover.CDC H.adj))) :
    ∃ k : Nat, 3 ≤ k ∧ k % 2 = 1 ∧
      ((HasTwoDisjointCycles G.adj k ∧ HasCycle H.adj (2*k)) ∨
       (HasTwoDisjointCycles H.adj k ∧ HasCycle G.adj (2*k))) := by
  obtain ⟨φ⟩ := covers
  obtain ⟨a,b,tf⟩ := Cover.cousinTF φ connected nonbipartite
  obtain ⟨k,odd,either⟩ := TF.cousin G.symm H.symm G.loopless H.loopless different a b tf
  refine ⟨k,?_,odd,either⟩
  rcases either with ⟨⟨_,_,hf,_,_⟩,_⟩ | ⟨⟨_,_,hf,_,_⟩,_⟩ <;> exact hf.length_ge

/-- The second assertion. Instability is defined on the double cover itself. -/
theorem unstable_asymmetric_disjoint {n : Nat} (G : Graph n)
    (connected : Cover.Connected G.adj) (nonbipartite : ¬ OddWalk.Bipartite G.adj)
    (rigid : G.Asymmetric) (unstable : Cover.Unstable G.adj) :
    ∃ k : Nat, 3 ≤ k ∧ k % 2 = 1 ∧ TF.HasDisjointCycles G.adj k (2*k) := by
  obtain ⟨a,b,different,tf⟩ := Cover.unstableTF unstable connected nonbipartite
  obtain ⟨k,odd,cycles⟩ := TF.asymmetric_disjoint G.symm G.loopless rigid a b different tf
  obtain ⟨f,g,hf,hg,disjoint⟩ := cycles
  exact ⟨k,hf.length_ge,odd,f,g,hf,hg,disjoint⟩

/-- Both required lengths occur in the asymmetric graph. -/
theorem unstable_asymmetric {n : Nat} (G : Graph n)
    (connected : Cover.Connected G.adj) (nonbipartite : ¬ OddWalk.Bipartite G.adj)
    (rigid : G.Asymmetric) (unstable : Cover.Unstable G.adj) :
    ∃ k : Nat, 3 ≤ k ∧ k % 2 = 1 ∧ HasCycle G.adj k ∧ HasCycle G.adj (2*k) := by
  obtain ⟨k,hk,odd,f,g,hf,hg,_⟩ := unstable_asymmetric_disjoint G connected nonbipartite rigid unstable
  exact ⟨k,hk,odd,⟨f,hf⟩,⟨g,hg⟩⟩

/-- A sufficient condition for an asymmetric graph to be stable, expressed
solely in terms of its simple cycle lengths. -/
theorem stability_of_cycle_lengths {n : Nat} (G : Graph n)
    (connected : Cover.Connected G.adj) (nonbipartite : ¬ OddWalk.Bipartite G.adj)
    (rigid : G.Asymmetric)
    (lengths : ∀ k : Nat, 3 ≤ k → k % 2 = 1 → HasCycle G.adj k → ¬ HasCycle G.adj (2*k)) :
    ∀ φ : RelIso (Cover.CDC G.adj) (Cover.CDC G.adj), Cover.Standard φ := by
  intro φ
  apply Classical.byContradiction
  intro nonstandard
  obtain ⟨k,hk,odd,first,second⟩ := unstable_asymmetric G connected nonbipartite rigid ⟨φ,nonstandard⟩
  exact lengths k hk odd first second

#print axioms common_double_cover
#print axioms unstable_asymmetric_disjoint
#print axioms unstable_asymmetric
#print axioms stability_of_cycle_lengths
end Mizzi
