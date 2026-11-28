import Std

/-! Sharp thresholds for stack sorting on the regular paperfolding word.
The public numerical theorems appear at the end. Checked in Lean 4.14.0. -/

namespace StackSort

def ones : List Bool → Nat
  | [] => 0
  | false :: w => ones w
  | true :: w => ones w + 1

/-- Number of ones strictly preceding the last zero, or zero for an all-ones word. -/
def needed : List Bool → Nat
  | [] => 0
  | false :: w => needed w
  | true :: w => if false ∈ w then needed w + 1 else 0

/-- On binary words, a tortoise pass moves the first one to the end. -/
def tortoise : List Bool → List Bool
  | [] => []
  | false :: w => false :: tortoise w
  | true :: w => w ++ [true]

def passes : Nat → List Bool → List Bool
  | 0, w => w
  | k + 1, w => passes k (tortoise w)

def sortWord (w : List Bool) : List Bool :=
  List.replicate (w.length - ones w) false ++ List.replicate (ones w) true

theorem ones_le_length (w : List Bool) : ones w ≤ w.length := by
  induction w with
  | nil => simp [ones]
  | cons b w ih => cases b <;> simp [ones] <;> omega

@[simp] theorem ones_append (u v : List Bool) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons b u ih => cases b <;> simp [ones, ih] <;> omega

@[simp] theorem tortoise_length (w : List Bool) : (tortoise w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [tortoise, ih]

@[simp] theorem tortoise_ones (w : List Bool) : ones (tortoise w) = ones w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [tortoise, ones, ih]

@[simp] theorem needed_append_one (w : List Bool) : needed (w ++ [true]) = needed w := by
  induction w with
  | nil => simp [needed]
  | cons b w ih => cases b <;> simp [needed, ih]

theorem needed_eq_zero_of_no_zero (w : List Bool) (h : false ∉ w) : needed w = 0 := by
  cases w with
  | nil => rfl
  | cons b w =>
    cases b <;> simp_all [needed]

theorem needed_tortoise (w : List Bool) : needed (tortoise w) = needed w - 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simpa [tortoise, needed] using ih
    · by_cases h : false ∈ w
      · simp [tortoise, needed, h]
      · simp [tortoise, needed, h, needed_eq_zero_of_no_zero w h]

theorem needed_passes (k : Nat) (w : List Bool) : needed (passes k w) = needed w - k := by
  induction k generalizing w with
  | zero => simp [passes]
  | succ k ih => rw [passes, ih, needed_tortoise] <;> omega

theorem sortWord_eq_of_counts (u v : List Bool) (hlen : u.length = v.length)
    (ho : ones u = ones v) : sortWord u = sortWord v := by simp [sortWord, hlen, ho]

@[simp] theorem sortWord_tortoise (w : List Bool) : sortWord (tortoise w) = sortWord w :=
  sortWord_eq_of_counts _ _ (tortoise_length _) (tortoise_ones _)

@[simp] theorem sortWord_passes (k : Nat) (w : List Bool) : sortWord (passes k w) = sortWord w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [passes, ih]

private theorem all_ones (w : List Bool) (h : false ∉ w) :
    ones w = w.length ∧ w = List.replicate w.length true := by
  induction w with
  | nil => simp [ones]
  | cons b w ih =>
    cases b
    · simp at h
    · have hw : false ∉ w := by simpa using h
      obtain ⟨hc, hr⟩ := ih hw
      constructor
      · simp [ones, hc]
      · simp [List.replicate_succ, ← hr]

theorem eq_sortWord_of_needed_zero (w : List Bool) (h : needed w = 0) : w = sortWord w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have hs := ih h
      have hb := ones_le_length w
      have he : w.length + 1 - ones w = (w.length - ones w) + 1 := by omega
      simp [sortWord, ones, he, List.replicate_succ] at hs ⊢
      exact hs
    · have hw : false ∉ w := by
        intro hc
        simp [needed, hc] at h
      obtain ⟨hc, hr⟩ := all_ones w hw
      simp [sortWord, ones, hc, List.replicate_succ, ← hr]

private theorem needed_replicates (z o : Nat) :
    needed (List.replicate z false ++ List.replicate o true) = 0 := by
  induction z with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    apply needed_eq_zero_of_no_zero
    simp
  | succ z ih => simpa [List.replicate_succ, needed] using ih

@[simp] theorem needed_sortWord (w : List Bool) : needed (sortWord w) = 0 :=
  needed_replicates _ _

theorem passes_eq_sort_of_needed_le (w : List Bool) (k : Nat) (h : needed w ≤ k) :
    passes k w = sortWord w := by
  have hz : needed (passes k w) = 0 := by rw [needed_passes]; omega
  simpa using eq_sortWord_of_needed_zero (passes k w) hz

theorem passes_ne_sort_of_lt_needed (w : List Bool) (k : Nat) (h : k < needed w) :
    passes k w ≠ sortWord w := by
  intro he
  have hz := congrArg needed he
  rw [needed_passes, needed_sortWord] at hz
  omega

def eraseFirstOne : List Bool → List Bool
  | [] => []
  | false :: w => false :: eraseFirstOne w
  | true :: w => w

def stripOnes : Nat → List Bool → List Bool
  | 0, w => w
  | k + 1, w => stripOnes k (eraseFirstOne w)

theorem eraseFirstOne_counts (u : List Bool) (hu : 0 < ones u) :
    ones (eraseFirstOne u) + 1 = ones u ∧
    (eraseFirstOne u).length + 1 = u.length := by
  induction u with
  | nil => simp [ones] at hu
  | cons x u ih =>
    cases x
    · obtain ⟨hc, hl⟩ := ih hu
      simp [eraseFirstOne, ones, hc, hl]
    · simp [eraseFirstOne, ones]

theorem tortoise_append_of_pos (u a : List Bool) (hu : 0 < ones u) :
    tortoise (u ++ a) = eraseFirstOne u ++ (a ++ [true]) := by
  induction u with
  | nil => simp [ones] at hu
  | cons x u ih =>
    cases x
    · simpa [tortoise, eraseFirstOne] using congrArg (List.cons false) (ih hu)
    · simp [tortoise, eraseFirstOne]

theorem stripOnes_length (k : Nat) (u : List Bool) (hu : k ≤ ones u) :
    (stripOnes k u).length + k = u.length := by
  induction k generalizing u with
  | zero => simp [stripOnes]
  | succ k ih =>
    have ⟨hc, hl⟩ := eraseFirstOne_counts u (by omega)
    have hi := ih (eraseFirstOne u) (by omega)
    simp only [stripOnes]
    omega

theorem passes_append_of_le (k : Nat) (u a : List Bool) (hu : k ≤ ones u) :
    passes k (u ++ a) = (stripOnes k u ++ a) ++ List.replicate k true := by
  induction k generalizing u a with
  | zero => simp [passes, stripOnes]
  | succ k ih =>
    obtain ⟨hc, _⟩ := eraseFirstOne_counts u (by omega)
    rw [passes, tortoise_append_of_pos u a (by omega), ih _ _ (by omega)]
    simp [stripOnes, List.replicate_succ, List.append_assoc]

theorem passes_prefix_cancel (k : Nat) (u v a b : List Bool)
    (hlen : u.length = v.length) (hu : k ≤ ones u) (hv : k ≤ ones v)
    (he : passes k (u ++ a) = passes k (v ++ b)) :
    passes k u = passes k v ∧ a = b := by
  rw [passes_append_of_le k u a hu, passes_append_of_le k v b hv] at he
  have he' := List.append_cancel_right he
  have hlen' : (stripOnes k u).length = (stripOnes k v).length := by
    have ha := stripOnes_length k u hu
    have hb := stripOnes_length k v hv
    omega
  obtain ⟨hp, hs⟩ := List.append_inj he' hlen'
  refine ⟨?_, hs⟩
  have h1 := passes_append_of_le k u [] hu
  have h2 := passes_append_of_le k v [] hv
  simp only [List.append_nil] at h1 h2
  rw [h1, h2, hp]

end StackSort

/-!
Sharp injectivity thresholds for iterated binary tortoise sorting on the regular
paperfolding word. Positions in this file, as in Campbell and Rampersad, start at 1.
-/
namespace Paperfolding
open StackSort

/-- For an index not divisible by 32, its odd part is 3 modulo 4 exactly
when it satisfies one of these five congruences. -/
def lowBit (n : Nat) : Bool :=
  decide (n % 4 = 3 ∨ n % 8 = 6 ∨ n % 16 = 12 ∨ n % 32 = 24 ∨ n % 64 = 48)

def bit (n : Nat) : Bool :=
  if h : n = 0 then false else
  if n % 32 = 0 then bit (n / 32) else lowBit n
termination_by n
decreasing_by omega

/-- Agreement at every positive index with the odd-part definition:
the value depends on whether the odd part is 3 modulo 4. -/
theorem oddPart (e j : Nat) : bit (2^e * (2*j+1)) = decide (j % 2 = 1) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases he : e < 5
    · have casesE : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
      rcases casesE with rfl | rfl | rfl | rfl | rfl <;>
        rw [bit] <;> simp only [lowBit, Nat.reducePow, Nat.pow_zero, Nat.pow_one, Nat.one_mul] <;>
        split <;> try omega
      all_goals split <;> try omega
      all_goals apply Bool.eq_iff_iff.mpr <;> simp <;> omega
    · have hpos : 0 < 2^(e-5) := Nat.two_pow_pos _
      have heq : 2^e = 32 * 2^(e-5) := by
        calc 2^e = 2^(5 + (e-5)) := by congr 1; omega
             _ = 32 * 2^(e-5) := by rw [Nat.pow_add]
      let m := 2^(e-5) * (2*j+1)
      have hm : m > 0 := Nat.mul_pos hpos (by omega)
      have hmul : 2^e * (2*j+1) = 32*m := by rw [heq, Nat.mul_assoc]
      rw [hmul, bit]
      simp only [show 32*m ≠ 0 by omega, ↓reduceDIte, show 32*m%32 = 0 by omega,
        ↓reduceIte, show 32*m/32 = m by omega]
      exact ih (e-5) (by omega)

def window (f : Nat → Bool) (i : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => f i :: window f (i+1) n

@[simp] theorem window_length (f : Nat → Bool) (i n : Nat) :
    (window f i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [window, ih]

theorem window_append (f : Nat → Bool) (i n s : Nat) :
    window f i (n+s) = window f i n ++ window f (i+n) s := by
  induction n generalizing i with
  | zero => simp [window]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [window, List.cons_append, ih]
    rw [show i+1+n = i+(n+1) by omega]

private theorem window_congr (f g : Nat → Bool) (i j n : Nat)
    (h : ∀ t < n, f (i+t) = g (j+t)) : window f i n = window g j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp only [window, List.cons.injEq]
    constructor
    · exact h 0 (by omega)
    · apply ih
      intro t ht
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t+1) (by omega)

/-- Any interval of at most 32 consecutive indices contains at most one
multiple of 32, so one Boolean suffices for its undetermined entry. -/
def sampleBit (b : Bool) (n : Nat) := if n%32 = 0 then b else lowBit n

theorem coveredAt (i n : Nat) (hn : n ≤ 32) :
    ∃ b : Bool, window bit i n = window (sampleBit b) (i%64) n := by
  let r : Fin 64 := ⟨i%64, by omega⟩
  let pos := ((i+31)/32)*32
  refine ⟨bit pos, window_congr _ _ _ r.val _ ?_⟩
  intro t ht
  have hp : (i+t) % 32 = 0 ↔ (r.val+t)%32 = 0 := by dsimp [r]; omega
  by_cases hd : (i+t)%32 = 0
  · have heq : i+t = pos := by dsimp [pos]; omega
    simp [sampleBit, hp.mp hd, heq]
  · have hd' : (r.val+t)%32 ≠ 0 := fun h => hd (hp.mpr h)
    have hz : i+t ≠ 0 := by omega
    rw [bit]
    simp only [hz, ↓reduceDIte, hd, ↓reduceIte, sampleBit, hd', lowBit]
    congr 1
    apply propext
    dsimp [r]
    omega

def samples (n : Nat) : List (List Bool) :=
  (List.range 64).flatMap fun r => [window (sampleBit false) r n, window (sampleBit true) r n]

theorem mem_samples (i n : Nat) (hn : n ≤ 32) : window bit i n ∈ samples n := by
  obtain ⟨b,h⟩ := coveredAt i n hn
  rw [h, samples, List.mem_flatMap]
  exact ⟨i%64, List.mem_range.mpr (by omega), by cases b <;> simp⟩

/-- A finite list certifies that every sample has enough ones and that its
sorted image uniquely identifies it among all samples. -/
def check (k n : Nat) : Bool :=
  let xs := samples n
  xs.all fun u => decide (k ≤ ones u) &&
    xs.all fun v => decide (passes k u ≠ passes k v ∨ u = v)

theorem check_sound (k n : Nat) (hn : n ≤ 32) (hc : check k n = true)
    (i j : Nat) : k ≤ ones (window bit i n) ∧
    (passes k (window bit i n) = passes k (window bit j n) →
       window bit i n = window bit j n) := by
  unfold check at hc
  have h := List.all_eq_true.mp hc _ (mem_samples i n hn)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun he => (h.2 _ (mem_samples j n hn)).resolve_left (not_not_intro he)⟩

def InjectiveAt (k n : Nat) : Prop :=
  ∀ i j : Nat, 0 < i → 0 < j →
    passes k (window bit i n) = passes k (window bit j n) →
    window bit i n = window bit j n

theorem propagate_of_local (k n : Nat)
    (localInfo : ∀ i j, k ≤ ones (window bit i n) ∧
        (passes k (window bit i n) = passes k (window bit j n) → window bit i n = window bit j n)) :
    ∀ m ≥ n, InjectiveAt k m := by
  intro m hm i j _ _ he
  have splitI := window_append bit i n (m-n)
  have splitJ := window_append bit j n (m-n)
  rw [show n+(m-n) = m by omega] at splitI splitJ
  rw [splitI, splitJ] at he ⊢
  have ui := localInfo i j
  have uj := localInfo j i
  obtain ⟨hp,hs⟩ := passes_prefix_cancel k _ _ _ _ (by simp) ui.1 uj.1 he
  rw [ui.2 hp, hs]

/-- A compact decision tree maps a pass image to a representative input.
Only its behavior on the exhaustive finite family of samples matters. -/
inductive Decoder where
  | leaf (residue : Nat) (missing : Bool)
  | branch (skip : Nat) (zero one : Decoder)

def Decoder.read (n : Nat) : Decoder → List Bool → List Bool
  | .leaf r b, _ => window (sampleBit b) r n
  | .branch t l r, w =>
    if w[t]?.getD false then r.read n w else l.read n w

def decoderCheck (d : Decoder) (k n : Nat) : Bool :=
  (samples n).all fun w => decide (k ≤ ones w ∧ d.read n (passes k w) = w)

theorem propagate (k n : Nat) (d : Decoder) (hn : n ≤ 32) (hc : decoderCheck d k n = true) :
    ∀ m ≥ n, InjectiveAt k m := by
  apply propagate_of_local
  intro i j
  have cert (p : Nat) : k ≤ ones (window bit p n) ∧
      d.read n (passes k (window bit p n)) = window bit p n :=
    of_decide_eq_true (List.all_eq_true.mp hc _ (mem_samples p n hn))
  exact ⟨(cert i).1, fun h => (cert i).2.symm.trans ((congrArg (d.read n) h).trans (cert j).2)⟩

/-- The first length from which every longer factor is uniquely recoverable. -/
def Sharp (k n : Nat) : Prop :=
  (∀ m ≥ n, InjectiveAt k m) ∧ ¬ InjectiveAt k (n-1)

theorem collision (k n i j : Nat) (hi : i > 0) (hj : j > 0)
    (he : passes k (window bit i n) = passes k (window bit j n))
    (hne : window bit i n ≠ window bit j n) : ¬ InjectiveAt k n :=
  fun h => hne (h i j hi hj he)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

end Paperfolding

namespace Paperfolding

structure FactorReps (n : Nat) where
  indices : List Nat
  positive : ∀ i ∈ indices, 0 < i
  distinct : (indices.map (fun i => window bit i n)).Nodup
  cover : ∀ i, 0 < i → ∃ j ∈ indices, window bit i n = window bit j n
  size : indices.length = 4*n

private def baseIndices : Nat → List Nat
  | 8 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,41,42,43,44,45,46,47,48]
  | 9 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,32,40,41,42,43,44,45,46,47,48,88,96]
  | 10 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,31,32,39,40,41,42,43,44,45,46,47,48,87,88,95,96]
  | 11 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,30,31,32,38,39,40,41,42,43,44,45,46,47,48,86,87,88,94,95,96]
  | 12 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,29,30,31,32,37,38,39,40,41,42,43,44,45,46,47,48,85,86,87,88,93,94,95,96]
  | 13 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,28,29,30,31,32,36,37,38,39,40,41,42,43,44,45,46,47,48,84,85,86,87,88,92,93,94,95,96]
  | 14 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,27,28,29,30,31,32,35,36,37,38,39,40,41,42,43,44,45,46,47,48,83,84,85,86,87,88,91,92,93,94,95,96]
  | 15 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,82,83,84,85,86,87,88,90,91,92,93,94,95,96]
  | _ => []

/-- All of the representatives below lie within the first 128 positions. -/
def first128Bit (n : Nat) := if n%32=0 then decide (n=96) else lowBit n

theorem first128_correct (n : Nat) (hn : n < 128) : bit n = first128Bit n := by
  by_cases h : n%32=0
  · have hc : n=0 ∨ n=32 ∨ n=64 ∨ n=96 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · rw [bit]; decide
    · exact oddPart 5 0
    · exact oddPart 6 0
    · exact oddPart 5 1
  · have hn0 : n ≠ 0 := by omega
    rw [bit]
    simp [first128Bit,h,hn0]

theorem first128_window (i n : Nat) (h : i+n ≤ 128) :
    window bit i n = window first128Bit i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [window, List.cons.injEq]
    exact ⟨first128_correct i (by omega), ih _ (by omega)⟩

private def pack : List Bool → Nat
  | [] => 1
  | false :: w => 2 * pack w
  | true :: w => 2 * pack w + 1

private theorem pack_pos (w : List Bool) : 0 < pack w := by
  induction w with
  | nil => decide
  | cons x w ih => cases x <;> simp only [pack] <;> omega

private theorem pack_inj (u v : List Bool) (h : pack u = pack v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons x v =>
      have := pack_pos v
      cases x <;> simp only [pack] at h <;> omega
  | cons x u ih =>
    cases v with
    | nil =>
      have := pack_pos u
      cases x <;> simp only [pack] at h <;> omega
    | cons y v =>
      cases x <;> cases y <;> simp only [pack] at h <;> first | omega | exact congrArg _ (ih _ (by omega))

/-- Integer codes for the distinct representative words, in the same order. -/
private def repCodes : Nat → List Nat
  | 8 => [356,306,281,396,454,355,433,472,364,310,283,397,326,291,401,456,484,370,313,412,462,359,435,473,492,374,315,413,334,295,403,457]
  | 9 => [612,562,793,908,710,867,945,728,620,566,795,653,582,803,913,968,740,626,825,924,718,871,947,729,712,984,748,630,827,669,590,807,915,969,985,713]
  | 10 => [1124,1586,1817,1420,1734,1891,1457,1240,1132,1590,1307,1165,1606,1827,1937,1480,1252,1650,1849,1436,1742,1895,1459,1241,1425,1224,1969,1496,1260,1654,1339,1181,1614,1831,1939,1481,1971,1497,1427,1225]
  | 11 => [3172,3634,2841,3468,3782,2915,2481,2264,3180,2614,2331,3213,3654,3875,2961,2504,3300,3698,2873,3484,3790,2919,2483,2265,2851,2449,2248,3939,2993,2520,3308,2678,2363,3229,3662,3879,2963,2505,3943,2995,2521,2855,2451,2249]
  | 12 => [7268,5682,6937,7564,5830,4963,4529,6360,5228,4662,6427,7309,7750,5923,5009,6600,7396,5746,6969,7580,5838,4967,4531,6361,5702,4899,4497,6344,7878,5987,5041,6616,5356,4726,6459,7325,7758,5927,5011,6601,7886,5991,5043,6617,5710,4903,4499,6345]
  | 13 => [11364,13874,15129,11660,9926,9059,12721,10456,9324,12854,14619,15501,11846,10019,13201,14792,11492,13938,15161,11676,9934,9063,12723,10457,11405,9798,8995,12689,14536,15756,11974,10083,13233,10712,9452,12918,14651,15517,11854,10023,13203,14793,15772,11982,10087,13235,10713,11421,9806,8999,12691,14537]
  | 14 => [27748,30258,23321,19852,18118,25443,20913,18648,25708,29238,31003,23693,20038,26403,29585,22984,27876,30322,23353,19868,18126,25447,20915,18649,22811,19597,17990,25379,29073,22728,31513,23948,20166,26467,21425,18904,25836,29302,31035,23709,20046,26407,29587,22985,31545,23964,20174,26471,21427,18905,22843,19613,17998,25383,29075,22729]
  | 15 => [60516,46642,39705,36236,50886,41827,37297,51416,58476,62006,47387,40077,52806,59171,45969,55752,60644,46706,39737,36252,50894,41831,37299,51417,45622,39195,35981,50758,58147,45457,55496,63026,47897,40332,52934,42851,37809,51672,58604,62070,47419,40093,52814,59175,45971,55753,63090,47929,40348,52942,42855,37811,51673,45686,39227,35997,50766,58151,45459,55497]
  | _ => []

/-- Integer codes for all words allowed by the 64 residues and both choices
    of the bit at the exceptional multiple of 32. -/
private def sampleCodes : Nat → List Nat
  | 8 => [456,457,356,356,306,306,281,281,396,396,454,454,355,355,433,433,472,472,364,364,310,310,283,283,397,397,326,326,291,291,401,401,456,456,484,484,370,370,313,313,412,412,462,462,359,359,435,435,473,473,364,492,310,374,283,315,397,413,326,334,291,295,401,403,456,457,356,356,306,306,281,281,396,396,454,454,355,355,433,433,472,472,492,492,374,374,315,315,413,413,334,334,295,295,403,403,457,457,484,484,370,370,313,313,412,412,462,462,359,359,435,435,473,473,364,492,310,374,283,315,397,413,326,334,291,295,401,403]
  | 9 => [712,713,612,612,562,562,793,793,908,908,710,710,867,867,945,945,728,728,620,620,566,566,795,795,653,653,582,582,803,803,913,913,968,968,740,740,626,626,825,825,924,924,718,718,871,871,947,947,729,985,620,748,566,630,795,827,653,669,582,590,803,807,913,915,712,713,612,612,562,562,793,793,908,908,710,710,867,867,945,945,984,984,748,748,630,630,827,827,669,669,590,590,807,807,915,915,969,969,740,740,626,626,825,825,924,924,718,718,871,871,947,947,729,985,620,748,566,630,795,827,653,669,582,590,803,807,913,915]
  | 10 => [1224,1225,1124,1124,1586,1586,1817,1817,1420,1420,1734,1734,1891,1891,1457,1457,1240,1240,1132,1132,1590,1590,1307,1307,1165,1165,1606,1606,1827,1827,1937,1937,1480,1480,1252,1252,1650,1650,1849,1849,1436,1436,1742,1742,1895,1895,1459,1971,1241,1497,1132,1260,1590,1654,1307,1339,1165,1181,1606,1614,1827,1831,1425,1427,1224,1225,1124,1124,1586,1586,1817,1817,1420,1420,1734,1734,1891,1891,1969,1969,1496,1496,1260,1260,1654,1654,1339,1339,1181,1181,1614,1614,1831,1831,1939,1939,1481,1481,1252,1252,1650,1650,1849,1849,1436,1436,1742,1742,1895,1895,1459,1971,1241,1497,1132,1260,1590,1654,1307,1339,1165,1181,1606,1614,1827,1831,1425,1427]
  | 11 => [2248,2249,3172,3172,3634,3634,2841,2841,3468,3468,3782,3782,2915,2915,2481,2481,2264,2264,3180,3180,2614,2614,2331,2331,3213,3213,3654,3654,3875,3875,2961,2961,2504,2504,3300,3300,3698,3698,2873,2873,3484,3484,3790,3790,2919,3943,2483,2995,2265,2521,3180,3308,2614,2678,2331,2363,3213,3229,3654,3662,2851,2855,2449,2451,2248,2249,3172,3172,3634,3634,2841,2841,3468,3468,3782,3782,3939,3939,2993,2993,2520,2520,3308,3308,2678,2678,2363,2363,3229,3229,3662,3662,3879,3879,2963,2963,2505,2505,3300,3300,3698,3698,2873,2873,3484,3484,3790,3790,2919,3943,2483,2995,2265,2521,3180,3308,2614,2678,2331,2363,3213,3229,3654,3662,2851,2855,2449,2451]
  | 12 => [6344,6345,7268,7268,5682,5682,6937,6937,7564,7564,5830,5830,4963,4963,4529,4529,6360,6360,5228,5228,4662,4662,6427,6427,7309,7309,7750,7750,5923,5923,5009,5009,6600,6600,7396,7396,5746,5746,6969,6969,7580,7580,5838,7886,4967,5991,4531,5043,6361,6617,5228,5356,4662,4726,6427,6459,7309,7325,5702,5710,4899,4903,4497,4499,6344,6345,7268,7268,5682,5682,6937,6937,7564,7564,7878,7878,5987,5987,5041,5041,6616,6616,5356,5356,4726,4726,6459,6459,7325,7325,7758,7758,5927,5927,5011,5011,6601,6601,7396,7396,5746,5746,6969,6969,7580,7580,5838,7886,4967,5991,4531,5043,6361,6617,5228,5356,4662,4726,6427,6459,7309,7325,5702,5710,4899,4903,4497,4499]
  | 13 => [14536,14537,11364,11364,13874,13874,15129,15129,11660,11660,9926,9926,9059,9059,12721,12721,10456,10456,9324,9324,12854,12854,14619,14619,15501,15501,11846,11846,10019,10019,13201,13201,14792,14792,11492,11492,13938,13938,15161,15161,11676,15772,9934,11982,9063,10087,12723,13235,10457,10713,9324,9452,12854,12918,14619,14651,11405,11421,9798,9806,8995,8999,12689,12691,14536,14537,11364,11364,13874,13874,15129,15129,15756,15756,11974,11974,10083,10083,13233,13233,10712,10712,9452,9452,12918,12918,14651,14651,15517,15517,11854,11854,10023,10023,13203,13203,14793,14793,11492,11492,13938,13938,15161,15161,11676,15772,9934,11982,9063,10087,12723,13235,10457,10713,9324,9452,12854,12918,14619,14651,11405,11421,9798,9806,8995,8999,12689,12691]
  | 14 => [22728,22729,27748,27748,30258,30258,23321,23321,19852,19852,18118,18118,25443,25443,20913,20913,18648,18648,25708,25708,29238,29238,31003,31003,23693,23693,20038,20038,26403,26403,29585,29585,22984,22984,27876,27876,30322,30322,23353,31545,19868,23964,18126,20174,25447,26471,20915,21427,18649,18905,25708,25836,29238,29302,22811,22843,19597,19613,17990,17998,25379,25383,29073,29075,22728,22729,27748,27748,30258,30258,31513,31513,23948,23948,20166,20166,26467,26467,21425,21425,18904,18904,25836,25836,29302,29302,31035,31035,23709,23709,20046,20046,26407,26407,29587,29587,22985,22985,27876,27876,30322,30322,23353,31545,19868,23964,18126,20174,25447,26471,20915,21427,18649,18905,25708,25836,29238,29302,22811,22843,19597,19613,17990,17998,25379,25383,29073,29075]
  | 15 => [55496,55497,60516,60516,46642,46642,39705,39705,36236,36236,50886,50886,41827,41827,37297,37297,51416,51416,58476,58476,62006,62006,47387,47387,40077,40077,52806,52806,59171,59171,45969,45969,55752,55752,60644,60644,46706,63090,39737,47929,36252,40348,50894,52942,41831,42855,37299,37811,51417,51673,58476,58604,45622,45686,39195,39227,35981,35997,50758,50766,58147,58151,45457,45459,55496,55497,60516,60516,63026,63026,47897,47897,40332,40332,52934,52934,42851,42851,37809,37809,51672,51672,58604,58604,62070,62070,47419,47419,40093,40093,52814,52814,59175,59175,45971,45971,55753,55753,60644,60644,46706,63090,39737,47929,36252,40348,50894,52942,41831,42855,37299,37811,51417,51673,58476,58604,45622,45686,39195,39227,35981,35997,50758,50766,58147,58151,45457,45459]
  | _ => []

private theorem base (n : Nat) (hn : n ≤ 32)
    (hp : (baseIndices n).all (fun j => decide (0 < j ∧ j+n ≤ 128)) = true)
    (ha : ((baseIndices n).map (fun i => pack (window first128Bit i n))) = repCodes n)
    (hd : (repCodes n).Nodup)
    (ht : (samples n).map pack = sampleCodes n)
    (hc : (sampleCodes n).all (fun x => (repCodes n).contains x) = true)
    (hs : (baseIndices n).length = 4*n) : Nonempty (FactorReps n) := by
  have hp' (i) (hi : i ∈ baseIndices n) : 0 < i ∧ i+n ≤ 128 :=
    of_decide_eq_true (List.all_eq_true.mp hp i hi)
  let ws := (baseIndices n).map (fun i => window bit i n)
  have hcodes : ws.map pack = repCodes n := by
    dsimp [ws]
    rw [List.map_map]
    exact (List.map_congr_left (fun i hi => congrArg pack (first128_window i n (hp' i hi).2))).trans ha
  have hnodup : ws.Nodup := by
    apply List.Pairwise.of_map (S := fun a b : Nat => a ≠ b) pack (fun _ _ h e => h (congrArg pack e))
    change (ws.map pack).Nodup; rw [hcodes]; exact hd
  refine ⟨⟨baseIndices n, fun i hi => (hp' i hi).1, hnodup, ?_, hs⟩⟩
  intro i _
  have hm := List.mem_map_of_mem pack (mem_samples i n hn)
  rw [ht] at hm
  have hc' := List.all_eq_true.mp hc _ hm
  obtain ⟨z,hz,he⟩ := List.contains_iff_exists_mem_beq.mp hc'
  rw [← hcodes] at hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  exact ⟨j,hj,pack_inj _ _ (eq_of_beq he)⟩


set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem verified8 : Nonempty (FactorReps 8) := base 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem verified9 : Nonempty (FactorReps 9) := base 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem verified10 : Nonempty (FactorReps 10) := base 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem verified11 : Nonempty (FactorReps 11) := base 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem verified12 : Nonempty (FactorReps 12) := base 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem verified13 : Nonempty (FactorReps 13) := base 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem verified14 : Nonempty (FactorReps 14) := base 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem verified15 : Nonempty (FactorReps 15) := base 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

noncomputable def smallFactorReps (n : Nat) (lo : 8 ≤ n) (hi : n ≤ 15) : FactorReps n := by
  apply Classical.choice
  have casesN : n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 := by omega
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact verified8 | exact verified9 | exact verified10 | exact verified11 | exact verified12 | exact verified13 | exact verified14 | exact verified15

end Paperfolding

namespace Paperfolding
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/- The trees below are finite certificates. Each leaf selects an original input
by its start residue and the bit at its possible multiple of 32. Lean checks
that the selected input is correct on every possible length-N factor. -/
private def decoder2 : Decoder :=
(.branch 7
(.branch 6
(.branch 4
(.branch 2
(.branch 1
(.leaf 32 false)
(.branch 10
(.leaf 60 false)
(.leaf 12 true)))
(.branch 10
(.leaf 60 true)
(.leaf 44 true)))
(.branch 8
(.branch 2
(.branch 10
(.leaf 8 true)
(.leaf 32 true))
(.leaf 56 false))
(.branch 3
(.branch 5
(.leaf 33 true)
(.leaf 49 true))
(.branch 5
(.leaf 57 false)
(.leaf 57 true)))))
(.branch 2
(.branch 4
(.branch 8
(.branch 3
(.branch 9
(.leaf 63 false)
(.leaf 16 true))
(.leaf 7 true))
(.branch 10
(.leaf 4 true)
(.leaf 36 true)))
(.branch 10
(.leaf 40 true)
(.leaf 48 true)))
(.branch 1
(.branch 8
(.branch 3
(.branch 4
(.leaf 63 true)
(.leaf 56 true))
(.leaf 55 false))
(.branch 10
(.leaf 52 false)
(.leaf 52 true)))
(.branch 3
(.leaf 59 false)
(.leaf 59 true)))))
(.branch 4
(.branch 2
(.branch 8
(.branch 5
(.branch 0
(.leaf 62 false)
(.leaf 62 true))
(.branch 3
(.leaf 15 true)
(.leaf 39 true)))
(.branch 0
(.branch 6
(.leaf 34 true)
(.leaf 14 true))
(.leaf 46 true)))
(.branch 3
(.branch 5
(.leaf 35 true)
(.leaf 47 true))
(.branch 5
(.branch 6
(.leaf 58 false)
(.leaf 51 true))
(.leaf 55 true))))
(.branch 3
(.branch 1
(.branch 5
(.branch 9
(.leaf 61 false)
(.leaf 13 true))
(.branch 9
(.leaf 5 true)
(.leaf 37 true)))
(.branch 5
(.branch 9
(.leaf 61 true)
(.leaf 45 true))
(.branch 9
(.leaf 53 false)
(.leaf 53 true))))
(.branch 8
(.branch 0
(.branch 2
(.leaf 6 true)
(.leaf 58 true))
(.leaf 54 false))
(.branch 0
(.branch 6
(.leaf 50 true)
(.leaf 38 true))
(.leaf 54 true))))))

theorem two_passes : Sharp 2 13 := by
  constructor
  · exact propagate 2 13 decoder2 (by decide) (by decide)
  · exact collision 2 12 40 48 (by decide) (by decide) (by rw [first128_window _ _ (by decide), first128_window _ _ (by decide)]; decide) (by rw [first128_window _ _ (by decide), first128_window _ _ (by decide)]; decide)


private def decoder3 : Decoder :=
(.branch 6
(.branch 5
(.branch 7
(.branch 9
(.branch 3
(.leaf 8 true)
(.leaf 56 false))
(.branch 4
(.leaf 32 false)
(.leaf 32 true)))
(.branch 10
(.branch 1
(.branch 9
(.leaf 60 false)
(.leaf 12 true))
(.branch 9
(.leaf 60 true)
(.leaf 44 true)))
(.branch 3
(.branch 4
(.leaf 33 true)
(.leaf 49 true))
(.branch 4
(.leaf 57 false)
(.leaf 57 true)))))
(.branch 4
(.branch 1
(.branch 7
(.branch 8
(.leaf 63 false)
(.leaf 16 true))
(.branch 9
(.leaf 4 true)
(.leaf 36 true)))
(.branch 2
(.branch 10
(.leaf 59 false)
(.leaf 11 true))
(.branch 10
(.leaf 59 true)
(.leaf 43 true))))
(.branch 8
(.branch 2
(.branch 10
(.leaf 7 true)
(.leaf 63 true))
(.leaf 55 false))
(.branch 7
(.branch 3
(.branch 9
(.leaf 40 true)
(.leaf 48 true))
(.leaf 56 true))
(.branch 9
(.leaf 52 false)
(.leaf 52 true))))))
(.branch 7
(.branch 2
(.branch 4
(.branch 8
(.branch 3
(.branch 9
(.leaf 62 false)
(.leaf 15 true))
(.leaf 6 true))
(.branch 10
(.leaf 3 true)
(.leaf 35 true)))
(.branch 10
(.leaf 39 true)
(.leaf 47 true)))
(.branch 3
(.branch 8
(.branch 4
(.branch 5
(.leaf 58 false)
(.leaf 62 true))
(.leaf 55 true))
(.branch 10
(.leaf 51 false)
(.leaf 51 true)))
(.branch 5
(.leaf 58 true)
(.leaf 54 false))))
(.branch 3
(.branch 10
(.branch 4
(.branch 8
(.leaf 61 false)
(.leaf 13 true))
(.branch 8
(.leaf 5 true)
(.leaf 37 true)))
(.branch 2
(.branch 5
(.leaf 34 true)
(.leaf 14 true))
(.leaf 46 true)))
(.branch 10
(.branch 4
(.branch 8
(.leaf 61 true)
(.leaf 45 true))
(.branch 8
(.leaf 53 false)
(.leaf 53 true)))
(.branch 2
(.branch 5
(.leaf 50 true)
(.leaf 38 true))
(.leaf 54 true))))))

theorem three_passes : Sharp 3 14 := by
  constructor
  · exact propagate 3 14 decoder3 (by decide) (by decide)
  · exact collision 3 13 17 28 (by decide) (by decide) (by rw [first128_window _ _ (by decide), first128_window _ _ (by decide)]; decide) (by rw [first128_window _ _ (by decide), first128_window _ _ (by decide)]; decide)


private def decoder4 : Decoder :=
(.branch 8
(.branch 7
(.branch 12
(.branch 9
(.branch 15
(.branch 3
(.branch 5
(.leaf 61 false)
(.leaf 61 true))
(.leaf 53 false))
(.branch 5
(.leaf 29 false)
(.branch 11
(.leaf 5 true)
(.leaf 29 true))))
(.branch 3
(.branch 11
(.branch 19
(.leaf 57 false)
(.leaf 25 false))
(.branch 19
(.leaf 9 false)
(.leaf 9 true)))
(.branch 11
(.branch 19
(.leaf 57 true)
(.leaf 25 true))
(.branch 19
(.leaf 41 false)
(.leaf 41 true)))))
(.branch 6
(.branch 14
(.branch 2
(.branch 4
(.leaf 62 false)
(.leaf 62 true))
(.leaf 54 false))
(.branch 4
(.leaf 30 false)
(.branch 10
(.leaf 6 true)
(.leaf 30 true))))
(.branch 14
(.branch 2
(.branch 4
(.leaf 14 false)
(.leaf 46 false))
(.leaf 54 true))
(.branch 4
(.leaf 14 true)
(.branch 10
(.leaf 38 true)
(.leaf 46 true))))))
(.branch 16
(.branch 13
(.branch 9
(.branch 3
(.branch 4
(.leaf 60 false)
(.leaf 52 false))
(.leaf 60 true))
(.branch 6
(.branch 11
(.leaf 1 true)
(.leaf 33 true))
(.branch 11
(.leaf 49 false)
(.leaf 49 true))))
(.branch 15
(.branch 3
(.branch 5
(.leaf 13 false)
(.leaf 45 false))
(.leaf 53 true))
(.branch 5
(.leaf 13 true)
(.branch 11
(.leaf 37 true)
(.leaf 45 true)))))
(.branch 3
(.branch 20
(.branch 4
(.branch 6
(.leaf 8 false)
(.leaf 28 false))
(.leaf 40 false))
(.branch 4
(.branch 6
(.leaf 8 true)
(.leaf 4 true))
(.leaf 40 true)))
(.branch 4
(.branch 6
(.branch 20
(.leaf 56 false)
(.leaf 24 false))
(.leaf 28 true))
(.branch 20
(.leaf 56 true)
(.leaf 24 true))))))
(.branch 7
(.branch 12
(.branch 10
(.branch 18
(.branch 2
(.branch 6
(.leaf 58 false)
(.leaf 50 false))
(.leaf 58 true))
(.branch 2
(.branch 5
(.leaf 2 true)
(.leaf 26 false))
(.leaf 26 true)))
(.branch 14
(.branch 5
(.branch 6
(.leaf 0 false)
(.leaf 34 true))
(.leaf 50 true))
(.branch 2
(.branch 18
(.leaf 10 false)
(.leaf 10 true))
(.branch 18
(.leaf 42 false)
(.leaf 42 true)))))
(.branch 5
(.branch 4
(.branch 9
(.leaf 32 false)
(.branch 13
(.leaf 63 false)
(.leaf 31 false)))
(.branch 9
(.branch 3
(.leaf 7 true)
(.leaf 55 false))
(.branch 13
(.leaf 63 true)
(.leaf 31 true))))
(.branch 13
(.branch 3
(.branch 4
(.leaf 15 false)
(.leaf 47 false))
(.leaf 55 true))
(.branch 4
(.leaf 15 true)
(.branch 9
(.leaf 39 true)
(.leaf 47 true))))))
(.branch 11
(.branch 9
(.branch 17
(.branch 1
(.branch 5
(.leaf 59 false)
(.leaf 51 false))
(.leaf 59 true))
(.branch 1
(.branch 4
(.leaf 3 true)
(.leaf 27 false))
(.leaf 27 true)))
(.branch 17
(.branch 1
(.branch 5
(.leaf 11 false)
(.leaf 51 true))
(.leaf 43 false))
(.branch 1
(.branch 4
(.leaf 35 true)
(.leaf 11 true))
(.leaf 43 true))))
(.branch 6
(.branch 12
(.branch 4
(.branch 20
(.leaf 16 false)
(.leaf 0 true))
(.leaf 48 false))
(.branch 4
(.branch 20
(.leaf 16 true)
(.leaf 32 true))
(.leaf 48 true)))
(.branch 16
(.branch 3
(.branch 4
(.leaf 12 false)
(.leaf 52 true))
(.leaf 44 false))
(.branch 3
(.branch 12
(.leaf 36 true)
(.leaf 12 true))
(.leaf 44 true)))))))

theorem four_passes : Sharp 4 25 := by
  constructor
  · exact propagate 4 25 decoder4 (by decide) (by decide)
  · exact collision 4 24 80 96 (by decide) (by decide) (by rw [first128_window _ _ (by decide), first128_window _ _ (by decide)]; decide) (by rw [first128_window _ _ (by decide), first128_window _ _ (by decide)]; decide)


private def decoder5 : Decoder :=
(.branch 12
(.branch 6
(.branch 11
(.branch 10
(.branch 5
(.branch 14
(.leaf 1 true)
(.branch 18
(.leaf 57 false)
(.leaf 25 false)))
(.branch 18
(.leaf 57 true)
(.leaf 25 true)))
(.branch 8
(.branch 7
(.leaf 0 false)
(.branch 19
(.leaf 16 false)
(.leaf 0 true)))
(.branch 5
(.branch 14
(.leaf 33 true)
(.branch 18
(.leaf 9 false)
(.leaf 9 true)))
(.branch 18
(.leaf 41 false)
(.leaf 41 true)))))
(.branch 9
(.branch 3
(.branch 20
(.branch 4
(.leaf 15 false)
(.leaf 47 false))
(.branch 7
(.leaf 63 false)
(.leaf 63 true)))
(.branch 4
(.branch 20
(.leaf 55 false)
(.leaf 23 false))
(.branch 20
(.leaf 55 true)
(.leaf 23 true))))
(.branch 7
(.branch 15
(.leaf 32 false)
(.branch 19
(.leaf 8 false)
(.leaf 8 true)))
(.branch 19
(.leaf 16 true)
(.leaf 32 true)))))
(.branch 7
(.branch 9
(.branch 5
(.branch 11
(.leaf 4 true)
(.branch 15
(.leaf 60 false)
(.leaf 28 false)))
(.branch 11
(.leaf 52 false)
(.branch 15
(.leaf 60 true)
(.leaf 28 true))))
(.branch 19
(.branch 8
(.branch 3
(.branch 11
(.leaf 56 false)
(.leaf 40 false))
(.leaf 56 true))
(.branch 10
(.leaf 49 false)
(.leaf 49 true)))
(.branch 3
(.branch 11
(.leaf 24 false)
(.leaf 40 true))
(.leaf 24 true))))
(.branch 13
(.branch 4
(.branch 9
(.branch 8
(.leaf 3 true)
(.leaf 35 true))
(.branch 11
(.leaf 48 false)
(.leaf 48 true)))
(.branch 8
(.leaf 51 false)
(.leaf 51 true)))
(.branch 5
(.branch 11
(.leaf 36 true)
(.branch 15
(.leaf 12 false)
(.leaf 12 true)))
(.branch 11
(.leaf 52 true)
(.branch 15
(.leaf 44 false)
(.leaf 44 true)))))))
(.branch 9
(.branch 20
(.branch 8
(.branch 3
(.branch 6
(.branch 4
(.leaf 7 false)
(.leaf 39 false))
(.branch 16
(.leaf 59 false)
(.leaf 27 false)))
(.branch 16
(.leaf 59 true)
(.leaf 27 true)))
(.branch 3
(.branch 6
(.branch 4
(.leaf 15 true)
(.leaf 47 true))
(.branch 16
(.leaf 11 false)
(.leaf 11 true)))
(.branch 16
(.leaf 43 false)
(.leaf 43 true))))
(.branch 4
(.branch 10
(.branch 13
(.branch 5
(.leaf 2 true)
(.leaf 50 false))
(.branch 17
(.leaf 58 false)
(.leaf 26 false)))
(.branch 7
(.leaf 31 false)
(.branch 8
(.leaf 7 true)
(.leaf 31 true))))
(.branch 7
(.branch 3
(.branch 5
(.leaf 6 true)
(.leaf 38 true))
(.branch 5
(.leaf 54 false)
(.leaf 54 true)))
(.branch 8
(.leaf 39 true)
(.branch 17
(.leaf 58 true)
(.leaf 26 true))))))
(.branch 5
(.branch 17
(.branch 4
(.branch 7
(.branch 13
(.leaf 62 false)
(.leaf 30 false))
(.leaf 10 false))
(.branch 7
(.branch 13
(.leaf 62 true)
(.leaf 30 true))
(.leaf 42 false)))
(.branch 7
(.branch 6
(.branch 14
(.leaf 61 false)
(.leaf 29 false))
(.branch 14
(.leaf 13 false)
(.leaf 13 true)))
(.branch 4
(.branch 13
(.leaf 34 true)
(.leaf 10 true))
(.leaf 42 true))))
(.branch 8
(.branch 6
(.branch 10
(.branch 4
(.leaf 5 true)
(.leaf 53 false))
(.branch 14
(.leaf 61 true)
(.leaf 29 true)))
(.branch 10
(.branch 4
(.leaf 37 true)
(.leaf 53 true))
(.branch 14
(.leaf 45 false)
(.leaf 45 true))))
(.branch 4
(.branch 7
(.branch 13
(.leaf 14 false)
(.leaf 14 true))
(.leaf 50 true))
(.branch 13
(.leaf 46 false)
(.leaf 46 true)))))))

theorem five_passes : Sharp 5 26 := by
  constructor
  · exact propagate 5 26 decoder5 (by decide) (by decide)
  · exact collision 5 25 79 95 (by decide) (by decide) (by rw [first128_window _ _ (by decide), first128_window _ _ (by decide)]; decide) (by rw [first128_window _ _ (by decide), first128_window _ _ (by decide)]; decide)

end Paperfolding

/-! A self-contained count of the factors of the regular paperfolding word.
The recurrence in this file gives the classical count 4n for n ≥ 8,
which includes every length in the four conjectures we use it for. -/
namespace Paperfolding.Count
open Paperfolding StackSort

abbrev word (i n : Nat) := window bit i n

theorem offsets (i j n : Nat) :
    word i n = word j n ↔ ∀ t < n, bit (i+t) = bit (j+t) := by
  induction n generalizing i j with
  | zero => simp [word, window]
  | succ n ih =>
    change (bit i :: word (i+1) n = bit j :: word (j+1) n) ↔ _
    rw [List.cons.injEq, ih]
    constructor
    · intro ⟨h0,hs⟩ t ht
      cases t with
      | zero => exact h0
      | succ t => simpa [Nat.add_assoc, Nat.add_comm 1 t] using hs t (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun t ht => by
        simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t+1) (by omega)⟩

private theorem factorize (n : Nat) (hn : n > 0) : ∃ e j : Nat, n = 2^e*(2*j+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%2=1
    · exact ⟨0,n/2,by simp; omega⟩
    · obtain ⟨e,j,hj⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨e+1,j,?_⟩
      calc n = 2*(n/2) := by omega
           _ = 2*(2^e*(2*j+1)) := by rw [hj]
           _ = 2^(e+1)*(2*j+1) := by rw [Nat.pow_succ]; ac_rfl

theorem double_bit (a : Nat) : bit (2*a) = bit a := by
  by_cases h : a=0
  · subst a; rfl
  obtain ⟨e,j,rfl⟩ := factorize a (by omega)
  have he : 2*(2^e*(2*j+1)) = 2^(e+1)*(2*j+1) := by rw [Nat.pow_succ]; ac_rfl
  rw [he, oddPart, oddPart]

theorem odd_bit (a : Nat) : bit (2*a+1) = decide (a%2=1) := by
  simpa using oddPart 0 a

private theorem parity (i j n : Nat) (hn : 8 ≤ n) (eq : word i n = word j n) :
    i%2 = j%2 := by
  apply Classical.byContradiction
  intro bad
  let t := (6-i%4)%4
  have ht : t+4 < n := by dsimp [t]; omega
  have hi : (i+t)%4=2 := by dsimp [t]; omega
  have hj : (j+t)%2=1 := by omega
  let a := (i+t)/4
  let b := (j+t)/2
  have eq0 := (offsets i j n).mp eq t (by omega)
  have eq4 := (offsets i j n).mp eq (t+4) ht
  rw [show i+t=2*(2*a+1) by dsimp [a]; omega,
      show j+t=2*b+1 by dsimp [b]; omega, double_bit, odd_bit, odd_bit] at eq0
  rw [show i+(t+4)=2*(2*(a+1)+1) by dsimp [a]; omega,
      show j+(t+4)=2*(b+2)+1 by dsimp [b]; omega, double_bit, odd_bit, odd_bit] at eq4
  have eq0' := Bool.eq_iff_iff.mp eq0
  have eq4' := Bool.eq_iff_iff.mp eq4
  simp at eq0' eq4'
  omega

/-- A parent factor starting at an even index is indexed by its first halved
even index. For an odd start, that first even index comes one position later. -/
def start (o r : Nat) := 2*r-o
def half (o n : Nat) := (n+1-o)/2

private theorem interleave (o r s n : Nat) (ho : o ≤ 1) (hr : 0 < r) (hs : 0 < s)
    (hn : 8 ≤ half o n) :
    word (start o r) n = word (start o s) n ↔ word r (half o n) = word s (half o n) := by
  constructor
  · intro he
    apply (offsets ..).mpr
    intro t ht
    have hoff : 2*t+o<n := by unfold half at ht; omega
    have e := (offsets ..).mp he (2*t+o) hoff
    rw [show start o r + (2*t+o) = 2*(r+t) by unfold start; omega,
        show start o s + (2*t+o) = 2*(s+t) by unfold start; omega,
        double_bit, double_bit] at e
    exact e
  · intro he
    have hp := parity _ _ _ hn he
    apply (offsets ..).mpr
    intro t ht
    by_cases h : t%2=o
    · let a := (t-o)/2
      have ha : a < half o n := by dsimp [a,half]; omega
      rw [show start o r+t = 2*(r+a) by dsimp [start,a]; omega,
          show start o s+t = 2*(s+a) by dsimp [start,a]; omega,
          double_bit, double_bit]
      exact (offsets ..).mp he a ha
    · let a := (start o r+t)/2
      let b := (start o s+t)/2
      rw [show start o r+t = 2*a+1 by dsimp [a,start]; omega,
          show start o s+t = 2*b+1 by dsimp [b,start]; omega, odd_bit, odd_bit]
      have : a%2=b%2 := by dsimp [a,b,start]; omega
      rw [this]

private theorem mapped_branch_distinct (n o : Nat) (ho : o ≤ 1) (hn : 8 ≤ half o n)
    (r : FactorReps (half o n)) :
    ((r.indices.map (start o)).map (fun i => word i n)).Nodup := by
  change ((r.indices.map (start o)).map (fun i => word i n)).Pairwise (· ≠ ·)
  apply List.pairwise_map.mpr
  apply List.pairwise_map.mpr
  have hd : r.indices.Pairwise (fun a b => word a (half o n) ≠ word b (half o n)) :=
    List.pairwise_map.mp r.distinct
  apply hd.imp_of_mem
  intro a b ha hb hne eq
  exact hne ((interleave o a b n ho (r.positive a ha) (r.positive b hb) hn).mp eq)

private theorem branch_cover (n o i : Nat) (ho : o ≤ 1) (hn : 8 ≤ half o n)
    (r : FactorReps (half o n)) (hi : 0 < i) :
    ∃ j ∈ r.indices.map (start o), word (start o i) n = word j n := by
  obtain ⟨a,ha,he⟩ := r.cover i hi
  exact ⟨start o a,List.mem_map_of_mem _ ha,
    (interleave o i a n ho hi (r.positive a ha) hn).mpr he⟩

/-- Interleave the representatives for both starting parities. Their parent
    factors are disjoint by parity, and their two lengths sum to n. -/
def combine (n : Nat) (hn : 16 ≤ n)
    (ev : FactorReps (half 0 n)) (od : FactorReps (half 1 n)) : FactorReps n where
  indices := ev.indices.map (start 0) ++ od.indices.map (start 1)
  positive i hi := by
    rcases List.mem_append.mp hi with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      have := ev.positive a ha
      unfold start
      omega
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      have := od.positive a ha
      unfold start
      omega
  distinct := by
    rw [List.map_append]
    apply List.pairwise_append.mpr
    refine ⟨mapped_branch_distinct n 0 (by decide) (by unfold half; omega) ev,
      mapped_branch_distinct n 1 (by decide) (by unfold half; omega) od,?_⟩
    intro a ha b hb he
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    have clash := parity (start 0 x) (start 1 y) n (by omega) he
    have pos := od.positive y hy
    unfold start at clash
    omega
  cover i hi := by
    by_cases even : i%2=0
    · obtain ⟨j,hj,h⟩ := branch_cover n 0 (i/2) (by decide)
        (by unfold half; omega) ev (by omega)
      exact ⟨j,List.mem_append.mpr (.inl hj),(show start 0 (i/2)=i by unfold start; omega) ▸ h⟩
    · obtain ⟨j,hj,h⟩ := branch_cover n 1 ((i+1)/2) (by decide)
        (by unfold half; omega) od (by omega)
      exact ⟨j,List.mem_append.mpr (.inr hj),(show start 1 ((i+1)/2)=i by unfold start; omega) ▸ h⟩
  size := by
    simp only [List.length_append,List.length_map,ev.size,od.size,half]
    omega

/-- An exact enumeration of all distinct paperfolding factors of length
    n, with a positive starting occurrence for every entry. -/
noncomputable def factorReps (n : Nat) (hn : 8 ≤ n) : FactorReps n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : n ≤ 15
    · exact smallFactorReps n hn low
    · exact combine n (by omega)
        (ih (half 0 n) (by unfold half; omega) (by unfold half; omega))
        (ih (half 1 n) (by unfold half; omega) (by unfold half; omega))

/-- A list counts a family of words when it contains each member exactly once. -/
def HasCount (family : List Bool → Prop) (count : Nat) : Prop :=
  ∃ ws : List (List Bool), ws.Nodup ∧ ws.length = count ∧ ∀ w, w ∈ ws ↔ family w

def IsPassImage (k n : Nat) (w : List Bool) : Prop :=
  ∃ i : Nat, 0 < i ∧ passes k (word i n) = w

theorem exact_pass_count (k n : Nat) (hn : 8 ≤ n) (injective : InjectiveAt k n) :
    HasCount (IsPassImage k n) (4*n) := by
  let r := factorReps n hn
  refine ⟨r.indices.map (fun i => passes k (word i n)),?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    have hd : r.indices.Pairwise (fun a b => word a n ≠ word b n) :=
      List.pairwise_map.mp r.distinct
    apply hd.imp_of_mem
    intro a b ha hb hne eq
    exact hne (injective a b (r.positive a ha) (r.positive b hb) eq)
  · simpa using r.size
  · intro w
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := List.mem_map.mp h
      exact ⟨a,r.positive a ha,he⟩
    · rintro ⟨i,hi,he⟩
      obtain ⟨j,hj,eq⟩ := r.cover i hi
      exact List.mem_map.mpr ⟨j,hj,(congrArg (passes k) eq.symm).trans he⟩

private theorem support_perm {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : ∀ a ∈ xs, a ∈ ys) (len : xs.length = ys.length) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have member := sub x (List.mem_cons_self _ _)
    have peel := List.perm_cons_erase member
    have subset (y) (hy : y ∈ xs) : y ∈ ys.erase x := by
      have h := peel.subset (sub y (List.mem_cons_of_mem _ hy))
      obtain he|hm := List.mem_cons.mp h
      · exact (fresh (he ▸ hy)).elim
      · exact hm
    have len' : xs.length = (ys.erase x).length := by
      simpa only [List.length_cons, Nat.succ.injEq] using len.trans peel.length_eq
    exact ((ih rest subset len').cons x).trans peel.symm

private theorem recover_of_nodup_map {α β : Type} (f : α → β) (xs : List α)
    (h : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : f a = f b) : a = b := by
  induction xs generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl|ha' <;> rcases List.mem_cons.mp hb with rfl|hb'
    · rfl
    · exact (fresh (eq.symm ▸ List.mem_map_of_mem f hb')).elim
    · exact (fresh (eq ▸ List.mem_map_of_mem f ha')).elim
    · exact ih rest ha' hb' eq

/-- Full image count and injectivity are equivalent. Thus an explicit
    collision also proves the numerical threshold cannot be lowered. -/
theorem count_iff_injective (k n : Nat) (hn : 8 ≤ n) :
    HasCount (IsPassImage k n) (4*n) ↔ InjectiveAt k n := by
  constructor
  · rintro ⟨ws,nd,len,cover⟩
    let r := factorReps n hn
    let src := r.indices.map (fun i => word i n)
    let im := src.map (passes k)
    have subset (w) (hw : w ∈ ws) : w ∈ im := by
      obtain ⟨i,hi,eq⟩ := (cover w).mp hw
      obtain ⟨j,hj,same⟩ := r.cover i hi
      exact List.mem_map.mpr ⟨word j n,List.mem_map_of_mem _ hj,
        (congrArg (passes k) same.symm).trans eq⟩
    have len' : ws.length = im.length := by simpa [im,src,r.size] using len
    have allDistinct := nd.perm (support_perm nd subset len')
    have word_mem (i : Nat) (hi : 0<i) : word i n ∈ src := by
      obtain ⟨j,hj,eq⟩ := r.cover i hi
      exact List.mem_map.mpr ⟨j,hj,eq.symm⟩
    intro i j hi hj eq
    exact recover_of_nodup_map (passes k) src allDistinct (word_mem i hi) (word_mem j hj) eq
  · exact exact_pass_count k n hn

end Paperfolding.Count

namespace Paperfolding.Uniform
open StackSort

private theorem decompose (n : Nat) (hn : 0 < n) :
    ∃ e j : Nat, n = 2^e * (2*j+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n%2 = 1
    · exact ⟨0, n/2, by simp; omega⟩
    · obtain ⟨e,j,hj⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨e+1, j, ?_⟩
      calc n = 2*(n/2) := by omega
           _ = 2*(2^e * (2*j+1)) := by rw [hj]
           _ = 2^(e+1) * (2*j+1) := by rw [Nat.pow_succ]; ac_rfl

/-- At least one index in each full period has the indicated odd part. -/
private theorem nextOddMultiple (a p : Nat) (hp : 0 < p) :
    ∃ r < 2*p, ∃ j, a+r = p*(2*j+1) := by
  let j := (a+p-1)/(2*p)
  have hd := Nat.div_add_mod (a+p-1) (2*p)
  have hr := Nat.mod_lt (a+p-1) (show 0 < 2*p by omega)
  change (2*p)*j + (a+p-1)%(2*p) = a+p-1 at hd
  have eq : p*(2*j+1) = (2*p)*j+p := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm p 2]
  refine ⟨(2*p)*j+p-a, by omega,j, ?_⟩
  rw [eq]; omega

private theorem mismatch_even (a t m : Nat) :
    ∃ r < 2^(t+1), bit (a+r) ≠ bit (a+r + 2^(t+1)*(2*m+1)) := by
  obtain ⟨r,hr,j,hj⟩ := nextOddMultiple a (2^t) (Nat.two_pow_pos _)
  refine ⟨r, ?_, ?_⟩
  · rw [Nat.pow_succ]; omega
  · rw [hj]
    have he : 2^t*(2*j+1) + 2^(t+1)*(2*m+1) = 2^t*(2*(j+(2*m+1))+1) := by
      rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add]
      congr 1
      omega
    rw [he, oddPart, oddPart]
    intro h
    have hh := Bool.eq_iff_iff.mp h
    simp at hh
    omega

private theorem mismatch_odd (a m : Nat) :
    ∃ r < 8, bit (a+r) ≠ bit (a+r+(2*m+1)) := by
  let u := (a+7-2)/8
  let v := (a+7-6)/8
  have hua : a ≤ 8*u+2 ∧ 8*u+2 < a+8 := by dsimp [u]; omega
  have hva : a ≤ 8*v+6 ∧ 8*v+6 < a+8 := by dsimp [v]; omega
  have hu1 : bit (8*u+2) = false := by
    rw [show 8*u+2 = 2^1*(2*(2*u)+1) by simp; omega, oddPart]; simp
  have hv1 : bit (8*v+6) = true := by
    rw [show 8*v+6 = 2^1*(2*(2*v+1)+1) by simp; omega, oddPart]; simp; omega
  have hu2 : bit (8*u+2+(2*m+1)) = decide ((m+1)%2 = 1) := by
    rw [show 8*u+2+(2*m+1) = 2^0*(2*(4*u+m+1)+1) by simp; omega, oddPart]
    rw [show (4*u+m+1)%2 = (m+1)%2 by omega]
  have hv2 : bit (8*v+6+(2*m+1)) = decide ((m+1)%2 = 1) := by
    rw [show 8*v+6+(2*m+1) = 2^0*(2*(4*v+m+3)+1) by simp; omega, oddPart]
    rw [show (4*v+m+3)%2 = (m+1)%2 by omega]
  cases hc : decide ((m+1)%2 = 1) with
  | false =>
    refine ⟨8*v+6-a, by omega, ?_⟩
    rw [show a+(8*v+6-a) = 8*v+6 by omega, hv1, hv2, hc]; decide
  | true =>
    refine ⟨8*u+2-a, by omega, ?_⟩
    rw [show a+(8*u+2-a) = 8*u+2 by omega, hu1, hu2, hc]; decide

/-- A long interval of agreement forces a dyadic alignment of the starts. -/
theorem aligned (a d e : Nat)
    (hs : ∀ r < max 8 (2^e), bit (a+r) = bit (a+r+d)) :
    2^(e+1) ∣ d := by
  by_cases hz : d = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨t,m,ht⟩ := decompose d (by omega)
  by_cases high : e < t
  · have heq : 2^t = 2^(e+1)*2^(t-(e+1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    exact ⟨2^(t-(e+1))*(2*m+1), by rw [ht, heq, Nat.mul_assoc]⟩
  · cases t with
    | zero =>
      obtain ⟨r,hr,hm⟩ := mismatch_odd a m
      simp at ht
      exact False.elim (hm (by simpa [ht] using hs r (by omega)))
    | succ t =>
      have hle : 2^(t+1) ≤ 2^e := Nat.pow_le_pow_of_le_right (by decide) (by omega)
      obtain ⟨r,hr,hm⟩ := mismatch_even a t m
      exact False.elim (hm (by simpa [ht] using hs r (by omega)))

private theorem agree_off_grid (x d e : Nat) (hx : 0 < x) (hd : 2^(e+1) ∣ d)
    (hoff : ¬ 2^e ∣ x) : bit x = bit (x+d) := by
  obtain ⟨s,j,hj⟩ := decompose x hx
  have hse : s < e := by
    by_cases h : s < e
    · exact h
    have hh : 2^s = 2^e * 2^(s-e) := by rw [← Nat.pow_add]; congr 1; omega
    apply False.elim
    apply hoff
    exact ⟨2^(s-e)*(2*j+1), by rw [hj, hh, Nat.mul_assoc]⟩
  obtain ⟨m,hm⟩ := hd
  have hpow : 2^(e+1) = 2^s * (4 * 2^(e-1-s)) := by
    rw [show (4 : Nat) = 2^2 by decide, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  let v := 2^(e-1-s)*m
  have hd' : d = 2^s*(4*v) := by rw [hm, hpow]; dsimp [v]; ac_rfl
  have hsum : x+d = 2^s*(2*(j+2*v)+1) := by
    rw [hj, hd', ← Nat.mul_add]; congr 1; omega
  rw [hj, show 2^s*(2*j+1)+d = 2^s*(2*(j+2*v)+1) by simpa [hj] using hsum, oddPart, oddPart]
  rw [show (j+2*v)%2 = j%2 by omega]

private theorem window_point {i j n : Nat} (h : window bit i n = window bit j n)
    (r : Nat) (hr : r < n) : bit (i+r) = bit (j+r) := by
  induction n generalizing i j r with
  | zero => omega
  | succ n ih =>
    obtain ⟨hh,ht⟩ := List.cons.inj h
    cases r with
    | zero => exact hh
    | succ r => simpa [Nat.add_assoc, Nat.add_comm 1 r] using ih ht r (by omega)

private theorem window_ext {i j n : Nat} (h : ∀ r < n, bit (i+r) = bit (j+r)) :
    window bit i n = window bit j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp only [window, List.cons.injEq]
    refine ⟨h 0 (by omega), ih ?_⟩
    intro r hr
    simpa [Nat.add_assoc, Nat.add_comm 1 r] using h (r+1) (by omega)

private theorem count_recovers_single_error (n i j : Nat)
    (hc : ones (window bit i n) = ones (window bit j n))
    (hu : ∀ r < n, ∀ s < n, bit (i+r) ≠ bit (j+r) → bit (i+s) ≠ bit (j+s) → r = s) :
    window bit i n = window bit j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp only [window] at hc ⊢
    by_cases hh : bit i = bit j
    · rw [hh] at hc ⊢
      have htail : ones (window bit (i+1) n) = ones (window bit (j+1) n) := by
        cases hj : bit j <;> simpa only [hj, ones, Nat.add_right_cancel_iff] using hc
      apply congrArg _ (ih _ _ htail ?_)
      intro r hr s hs h1 h2
      have h' := hu (r+1) (by omega) (s+1) (by omega)
      simp only [← Nat.add_assoc, Nat.add_comm r 1, Nat.add_comm s 1] at h'
      have := h' h1 h2
      omega
    · have ht : window bit (i+1) n = window bit (j+1) n := by
        apply window_ext
        intro r hr
        by_cases h : bit (i+1+r) = bit (j+1+r)
        · exact h
        · have h' := hu 0 (by omega) (1+r) (by omega) hh (by simpa [Nat.add_assoc] using h)
          omega
      rw [ht] at hc ⊢
      cases ha : bit i <;> cases hb : bit j <;> simp only [ha,hb,ones] at hc <;> first | rfl | omega

private theorem grid_unique (p a b c : Nat) (hb : b < p) (hc : c < p)
    (hd1 : p ∣ a+b) (hd2 : p ∣ a+c) : b = c := by
  obtain ⟨q,hq⟩ := hd1
  obtain ⟨r,hr⟩ := hd2
  by_cases h : q = r
  · rw [h] at hq; omega
  by_cases hlt : q < r
  · have hle := Nat.mul_le_mul_left p (show q+1 ≤ r by omega)
    rw [Nat.mul_succ] at hle
    omega
  · have hle := Nat.mul_le_mul_left p (show r+1 ≤ q by omega)
    rw [Nat.mul_succ] at hle
    omega

private theorem has_one (i n : Nat) (r : Nat) (hr : r < n) (h : bit (i+r) = true) :
    0 < ones (window bit i n) := by
  induction n generalizing i r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero =>
      have hb : bit i = true := h
      simp [window, hb, ones]
    | succ r =>
      have ht : bit (i+1+r) = true := by simpa [Nat.add_assoc, Nat.add_comm 1 r] using h
      have := ih (i+1) r (by omega) ht
      cases he : bit i <;> simp [window, he, ones] <;> omega

private theorem enough_ones (i k : Nat) : k ≤ ones (window bit i (4*k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    let a := i+4*k
    let r := 3-a%4
    have heq : a+r = 2^0*(2*(2*(a/4)+1)+1) := by dsimp [r]; simp; omega
    have hbit : bit (a+r) = true := by rw [heq, oddPart]; simp; omega
    have hp := has_one a 4 r (by dsimp [r]; omega) hbit
    rw [Nat.mul_succ, window_append, ones_append]
    change 0 < ones (window bit (i+4*k) 4) at hp
    omega

private theorem passes_ones (k : Nat) (u : List Bool) : ones (passes k u) = ones u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [passes, ih, tortoise_ones]

private theorem scale (b : Nat) (hb : 0 < b) : ∃ e : Nat, b ≤ 2^e ∧ 2^e < 2*b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hz : b = 0
    · exact ⟨0, by simp [hz]⟩
    obtain ⟨e,he,hle⟩ := ih (by omega)
    by_cases hh : b+1 ≤ 2^e
    · exact ⟨e, hh, by omega⟩
    · exact ⟨e+1, by rw [Nat.pow_succ]; omega⟩

private theorem ordered_injective (k i d n : Nat) (hk : 0 < k) (hi : 0 < i)
    (hn : 12*k ≤ n)
    (he : passes k (window bit i n) = passes k (window bit (i+d) n)) :
    window bit i n = window bit (i+d) n := by
  let B := 4*k
  let S := n-B
  have hns : n = B+S := by dsimp [S,B]; omega
  obtain ⟨e,hbe,hp⟩ := scale B (by dsimp [B]; omega)
  have hsize : max 8 (2^e) ≤ S := by dsimp [S,B] at *; omega
  let u := window bit i B
  let v := window bit (i+d) B
  let a := window bit (i+B) S
  let b := window bit (i+d+B) S
  have hau : window bit i n = u ++ a := by
    dsimp [u,a]; simp only [← window_append, ← hns]
  have hbv : window bit (i+d) n = v ++ b := by
    dsimp [v,b]; simp only [← window_append, ← hns]
  rw [hau,hbv] at he ⊢
  have ⟨hpre,htail⟩ := passes_prefix_cancel k u v a b (by simp [u,v])
    (enough_ones i k) (enough_ones (i+d) k) he
  have hd : 2^(e+1) ∣ d := by
    apply aligned (i+B)
    intro r hr
    have hh := window_point htail r (by omega)
    rw [show i+B+r+d = i+d+B+r by omega]; exact hh
  have hcounts := congrArg ones hpre
  rw [passes_ones, passes_ones] at hcounts
  have huv : u = v := by
    apply count_recovers_single_error B _ _ hcounts
    intro r hr s hs h1 h2
    have hgrid (z : Nat) (hm : bit (i+z) ≠ bit (i+d+z)) : 2^e ∣ i+z := by
      by_cases hh : 2^e ∣ i+z
      · exact hh
      · have ha := agree_off_grid (i+z) d e (by omega) hd hh
        exact False.elim (hm (by simpa [Nat.add_assoc, Nat.add_comm z d] using ha))
    exact grid_unique (2^e) i r s (by omega) (by omega)
      (hgrid _ h1) (hgrid _ h2)
  rw [huv,htail]

/-- For every positive number of passes, all factors of length at least
    twelve times that number are uniquely recoverable from their images. -/
theorem injective_from_twelve_mul (k n i j : Nat) (hk : 0 < k) (hn : 12*k ≤ n)
    (hi : 0 < i) (hj : 0 < j)
    (he : passes k (window bit i n) = passes k (window bit j n)) :
    window bit i n = window bit j n := by
  by_cases hle : i ≤ j
  · have harr : i+(j-i) = j := by omega
    simpa only [harr] using ordered_injective k i (j-i) n hk hi hn (by simpa only [harr] using he)
  · have harr : j+(i-j) = i := by omega
    have hforward := ordered_injective k j (i-j) n hk hj hn (by simpa only [harr] using he.symm)
    simpa only [harr] using hforward.symm

end Paperfolding.Uniform

/-! The numerical predictions following Theorem 3 in Campbell and Rampersad,
"Subword enumeration up to stack-sorting equivalence", arXiv:2604.25811v4,
section 5. "Sharp" here requires both the numerical equality at every
subsequent length and its failure at the preceding length. -/
namespace Paperfolding
open Count

def FullComplexity (k n : Nat) := HasCount (IsPassImage k n) (4*n)

def SharpComplexity (k n : Nat) :=
  (∀ m ≥ n, FullComplexity k m) ∧ ¬ FullComplexity k (n-1)

private theorem to_complexity {k n : Nat} (h : 9 ≤ n) (sharp : Sharp k n) :
    SharpComplexity k n := by
  refine ⟨fun m hm => (count_iff_injective k m (by omega)).mpr (sharp.1 m hm),?_⟩
  exact fun hc => sharp.2 ((count_iff_injective k (n-1) (by omega)).mp hc)

/-- The four exact sharp thresholds printed as numerical predictions in section 5. -/
theorem four_sharp_thresholds :
    SharpComplexity 2 13 ∧ SharpComplexity 3 14 ∧
    SharpComplexity 4 25 ∧ SharpComplexity 5 26 :=
  ⟨to_complexity (by decide) two_passes, to_complexity (by decide) three_passes,
   to_complexity (by decide) four_passes, to_complexity (by decide) five_passes⟩

/-- A uniform bound for every positive number of passes. -/
theorem all_pass_counts (k n : Nat) (hk : 0 < k) (hn : 12*k ≤ n) :
    FullComplexity k n := by
  apply (count_iff_injective k n (by omega)).mpr
  intro i j hi hj e
  exact Uniform.injective_from_twelve_mul k n i j hk hn hi hj e

#print axioms four_sharp_thresholds
#print axioms all_pass_counts
end Paperfolding
