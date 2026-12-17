module

public import Mathlib

@[expose] public section

open Finset
namespace entropy_decomposition_determinant.ideal_norm_height_bounds

variable {L : Type*} [Lattice L] [OrderBot L]

def combine_cases_map (S S' : ℕ → L) (i : ℕ) : L := (range (i + 1)).sup fun j => S j ⊓ S' (i - j)

private def pre (S S' : ℕ → L) (i k : ℕ) : L := (range k).sup fun a => S a ⊓ S' (i - a)

private theorem convolution_partial_succ (S S' : ℕ → L) (i k : ℕ) :
    pre S S' i (k + 1) = S k ⊓ S' (i - k) ⊔ pre S S' i k := by
  simp only [pre, range_add_one, sup_insert]

section Out
variable {S S' : ℕ → L} {i : ℕ} {t : L}

theorem flat_val_bound_under_symmetric_structure {j j' : ℕ} (h : j + j' = i) : S j ⊓ S' j' ≤ combine_cases_map S S' i := by
  obtain rfl : j' = i - j := by omega
  exact le_sup (f := fun j => S j ⊓ S' (i - j)) (mem_range.2 (by omega))

theorem convolution_upper_bound_lattice_sequence_convolution_3 (h : ∀ j j', j + j' = i → S j ⊓ S' j' ≤ t) : combine_cases_map S S' i ≤ t :=
  Finset.sup_le fun j hj => h j (i - j) (by simp at hj; omega)

theorem convolution_zero_lattice_sequence_convolution_3 : combine_cases_map S S' 0 = S 0 ⊓ S' 0 := by
  simp [combine_cases_map]

theorem convolution_antitone_upper (hS : Antitone S) (hS' : Antitone S') {j j' : ℕ} (h : j + j' = i + 1) :
    combine_cases_map S S' i ≤ S j ⊔ S' j' :=
  convolution_upper_bound_lattice_sequence_convolution_3 fun k k' hk => by
    rcases le_or_gt j k with hjk | hjk
    · exact inf_le_left.trans ((hS hjk).trans le_sup_left)
    · exact inf_le_right.trans ((hS' (by omega : j' ≤ k')).trans le_sup_right)

theorem convolution_le_S_zero (hS : Antitone S) : combine_cases_map S S' i ≤ S 0 :=
  convolution_upper_bound_lattice_sequence_convolution_3 fun j _ _ => inf_le_left.trans (hS (Nat.zero_le j))

theorem convolution_le_Sprime_zero (hS' : Antitone S') : combine_cases_map S S' i ≤ S' 0 :=
  convolution_upper_bound_lattice_sequence_convolution_3 fun _ j' _ => inf_le_right.trans (hS' (Nat.zero_le j'))

theorem convolution_lower_bound_modular [IsModularLattice L] (hS : Antitone S) (hS' : Antitone S')
    (h₀ : t ≤ S 0) (h₀' : t ≤ S' 0)
    (h : ∀ j j', j + j' + 1 = i → t ≤ S (j + 1) ⊔ S' (j' + 1)) : t ≤ combine_cases_map S S' i := by
  have hpre : ∀ k, pre S S' i k ≤ S' (i + 1 - k) := fun k =>
    Finset.sup_le fun a ha => inf_le_right.trans (hS' (by simp at ha; omega))
  have key : ∀ k ≤ i, t ≤ pre S S' i k ⊔ S k := by
    intro k hk
    induction k with
    | zero => simpa [pre] using h₀
    | succ k ih =>
      have h1 := le_inf (ih (by omega)) (h k (i - k - 1) (by omega))
      rw [show i - k - 1 + 1 = i - k by omega, sup_comm (S (k + 1)),
        sup_inf_assoc_of_le _ ((hpre k).trans ((hS' (show i - k ≤ i + 1 - k by omega)).trans
          le_sup_left)), ← inf_sup_assoc_of_le _ (hS k.le_succ)] at h1
      simpa only [convolution_partial_succ, sup_comm, sup_left_comm, sup_assoc] using h1
  have h2 := le_inf (key i le_rfl) h₀'
  rw [sup_inf_assoc_of_le _ ((hpre i).trans (hS' (Nat.zero_le _)))] at h2
  rwa [show combine_cases_map S S' i = pre S S' i (i + 1) from rfl, convolution_partial_succ, Nat.sub_self, sup_comm]

theorem convolution_eventually_bot {m : ℕ} (hb : ∀ j, m < j → S j = ⊥ ∧ S' j = ⊥) (hi : 2 * m < i) :
    combine_cases_map S S' i = ⊥ :=
  eq_bot_iff.2 <| convolution_upper_bound_lattice_sequence_convolution_3 fun j j' h => by
    rcases lt_or_ge m j with hj | hj
    · simp [(hb j hj).1]
    · simp [(hb j' (by omega)).2]

theorem convolution_preserves_property {P : L → Prop} (hbot : P ⊥) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b)) (i : ℕ) :
    P (combine_cases_map S S' i) :=
  Finset.sup_induction hbot (fun a ha b hb => hsup a b ha hb)
    fun j _ => hinf _ _ (hP j).1 (hP (i - j)).2
end Out

def odd_subseq (S : ℕ → L) (j : ℕ) : L := S (2 * j - 1)
def even_subseq (S : ℕ → L) (j : ℕ) : L := S (2 * j)

section sieve_bilinear_intersection_axioms
variable {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
include hS

omit [OrderBot L] in
theorem shifted_sequence_antitone : Antitone (odd_subseq S) := fun a b h => hS (by omega)
omit [OrderBot L] in
theorem shifted_sequence_alt_antitone : Antitone (even_subseq S) := fun a b h => hS (by omega)

include hS'

omit hS hS' in
theorem odd_base_case : combine_cases_map (odd_subseq S) (odd_subseq S') 1 = combine_cases_map S S' 1 := by
  simp [combine_cases_map, odd_subseq, range_add_one]

private theorem convolution_shifted_odd_bound {p q i : ℕ} (h : (p + 1) / 2 + (q + 1) / 2 = i) :
    S p ⊓ S' q ≤ combine_cases_map (odd_subseq S) (odd_subseq S') i :=
  (inf_le_inf (hS (by omega)) (hS' (by omega))).trans (flat_val_bound_under_symmetric_structure (S := odd_subseq S) (S' := odd_subseq S') h)

private theorem convolution_shifted_even_bound {p q i : ℕ} (h : p / 2 + q / 2 = i) :
    S p ⊓ S' q ≤ combine_cases_map (even_subseq S) (even_subseq S') i :=
  (inf_le_inf (hS (by omega)) (hS' (by omega))).trans
    (flat_val_bound_under_symmetric_structure (S := even_subseq S) (S' := even_subseq S') h)

theorem interleave_join_double (i : ℕ) :
    combine_cases_map (odd_subseq S) (odd_subseq S') (i + 1) ⊔ combine_cases_map (even_subseq S) (even_subseq S') i = combine_cases_map S S' (2 * i) := by
  apply le_antisymm
  · refine sup_le (convolution_upper_bound_lattice_sequence_convolution_3 fun a b h => ?_) (convolution_upper_bound_lattice_sequence_convolution_3 fun a b h => flat_val_bound_under_symmetric_structure (S := S) (S' := S')
      (by omega))
    exact (inf_le_inf (hS (min_le_left (2 * a - 1) (2 * i)))
      (hS' (show 2 * i - min (2 * a - 1) (2 * i) ≤ 2 * b - 1 by omega))).trans (flat_val_bound_under_symmetric_structure (by omega))
  · refine convolution_upper_bound_lattice_sequence_convolution_3 fun p q h => ?_
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp
    · exact le_sup_of_le_right (convolution_shifted_even_bound hS hS' (by omega))
    · exact le_sup_of_le_left (convolution_shifted_odd_bound hS hS' (by omega))

theorem interleave_meet_double [IsModularLattice L] (i : ℕ) :
    combine_cases_map (odd_subseq S) (odd_subseq S') (i + 1) ⊓ combine_cases_map (even_subseq S) (even_subseq S') i = combine_cases_map S S' (2 * i + 1) := by
  apply le_antisymm
  · refine convolution_lower_bound_modular hS hS' (inf_le_right.trans (convolution_le_S_zero (shifted_sequence_alt_antitone hS)))
      (inf_le_right.trans (convolution_le_Sprime_zero (shifted_sequence_alt_antitone hS'))) fun j j' h => ?_
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · exact inf_le_left.trans ((convolution_antitone_upper (shifted_sequence_antitone hS) (shifted_sequence_antitone hS')
        (by omega : j / 2 + 1 + (j' / 2 + 1) = i + 1 + 1)).trans
        (sup_le_sup (hS (by omega)) (hS' (by omega))))
    · exact inf_le_right.trans ((convolution_antitone_upper (shifted_sequence_alt_antitone hS) (shifted_sequence_alt_antitone hS')
        (by omega : (j + 1) / 2 + (j' + 1) / 2 = i + 1)).trans
        (sup_le_sup (hS (by omega)) (hS' (by omega))))
  · exact le_inf (convolution_upper_bound_lattice_sequence_convolution_3 fun p q h => convolution_shifted_odd_bound hS hS' (by omega))
      (convolution_upper_bound_lattice_sequence_convolution_3 fun p q h => convolution_shifted_even_bound hS hS' (by omega))
end sieve_bilinear_intersection_axioms

theorem sum_split_even_odd_lattice_sequence_convolution_3 (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ j ∈ range m, f (2 * j) + ∑ j ∈ range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.mul_succ, sum_range_succ, ih]; ring

theorem subadditivity_interleave_bound [IsModularLattice L] {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
    (m : ℕ) (hb : combine_cases_map (odd_subseq S) (odd_subseq S') (m + 2) = ⊥) (χ : L → ℝ) (e : ℝ)
    (hχ : ∀ i, χ (combine_cases_map (odd_subseq S) (odd_subseq S') (i + 1)) + χ (combine_cases_map (even_subseq S) (even_subseq S') i) - e ≤
      χ (combine_cases_map (odd_subseq S) (odd_subseq S') (i + 1) ⊔ combine_cases_map (even_subseq S) (even_subseq S') i) +
        χ (combine_cases_map (odd_subseq S) (odd_subseq S') (i + 1) ⊓ combine_cases_map (even_subseq S) (even_subseq S') i)) :
    ∑ i ∈ range (m + 1), χ (combine_cases_map (odd_subseq S) (odd_subseq S') (i + 1)) +
        ∑ i ∈ range (m + 1), χ (combine_cases_map (even_subseq S) (even_subseq S') (i + 1)) - m * e ≤
      ∑ i ∈ range (2 * (m + 1)), χ (combine_cases_map S S' (i + 1)) := by
  have key : ∑ j ∈ range m, (χ (combine_cases_map (odd_subseq S) (odd_subseq S') (j + 1 + 1)) +
      χ (combine_cases_map (even_subseq S) (even_subseq S') (j + 1)) - e) ≤
      ∑ j ∈ range m, (χ (combine_cases_map S S' (2 * j + 1 + 1)) + χ (combine_cases_map S S' (2 * (j + 1) + 1))) :=
    sum_le_sum fun j _ => by
      simpa only [interleave_join_double hS hS', interleave_meet_double hS hS', Nat.mul_succ] using hχ (j + 1)
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul] at key
  have hd : combine_cases_map (even_subseq S) (even_subseq S') (m + 1) = combine_cases_map S S' (2 * m + 1 + 1) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, ← interleave_join_double hS hS', hb, bot_sup_eq]
  linarith [congrArg χ hd, sum_split_even_odd_lattice_sequence_convolution_3 (fun k => χ (combine_cases_map S S' (k + 1))) (m + 1),
    congrArg χ (odd_base_case : combine_cases_map (odd_subseq S) (odd_subseq S') (0 + 1) = combine_cases_map S S' (2 * 0 + 1)),
    sum_range_succ' (fun j => χ (combine_cases_map S S' (2 * j + 1))) m,
    sum_range_succ (fun j => χ (combine_cases_map S S' (2 * j + 1 + 1))) m,
    sum_range_succ' (fun i => χ (combine_cases_map (odd_subseq S) (odd_subseq S') (i + 1))) m,
    sum_range_succ (fun i => χ (combine_cases_map (even_subseq S) (even_subseq S') (i + 1))) m]

theorem dyadic_subadditivity_bound [IsModularLattice L] (q : ℕ) (S S' : ℕ → L) (hS : Antitone S)
    (hS' : Antitone S') (h0 : S 0 = S' 0) (hb : ∀ j, 2 ^ q < j → S j = ⊥ ∧ S' j = ⊥)
    (P : L → Prop) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ j ∈ range (2 ^ q), (χ (S (j + 1)) + χ (S' (j + 1))) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ range (2 ^ (q + 1)), χ (combine_cases_map S S' (i + 1)) := by
  have he : 0 ≤ e := by simpa using hχ _ _ (hP 0).1 (hP 0).1
  induction q generalizing S S' with
  | zero =>
    have h1 : combine_cases_map S S' 1 = S 1 ⊔ S' 1 := by
      simp [combine_cases_map, range_add_one, inf_eq_left.2 ((hS zero_le_one).trans h0.le),
        inf_eq_right.2 ((hS' zero_le_one).trans h0.ge)]
    have h2 : combine_cases_map S S' 2 = S 1 ⊓ S' 1 := by simp [combine_cases_map, range_add_one, hb 2 (by norm_num)]
    norm_num [sum_range_succ, h1, h2]
    linarith [hχ _ _ (hP 1).1 (hP 1).2]
  | succ q ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (n := 2 ^ (q + 1)) (by positivity)
    have hbot : P ⊥ := (hb _ (Nat.lt_succ_self _)).1 ▸ (hP (2 ^ (q + 1) + 1)).1
    have h_shifted_eq_4 := ih (odd_subseq S) (odd_subseq S') (shifted_sequence_antitone hS) (shifted_sequence_antitone hS') (by simp [odd_subseq, h0])
      (fun j hj => hb _ (by omega)) (fun j => hP _)
    have h_elliptic_eq := ih (even_subseq S) (even_subseq S') (shifted_sequence_alt_antitone hS) (shifted_sequence_alt_antitone hS') (by simp [even_subseq, h0])
      (fun j hj => hb _ (by omega)) (fun j => hP _)
    have hbc : combine_cases_map (odd_subseq S) (odd_subseq S') (m + 2) = ⊥ :=
      convolution_eventually_bot (m := 2 ^ q) (fun j hj => hb _ (by omega)) (by omega)
    have hL := subadditivity_interleave_bound hS hS' m hbc χ e fun i => hχ _ _
      (convolution_preserves_property hbot (fun j => hP _) hsup hinf _)
      (convolution_preserves_property hbot (fun j => hP _) hsup hinf _)
    have hA : ∑ j ∈ range (2 ^ (q + 1)), (χ (S (j + 1)) + χ (S' (j + 1))) =
        ∑ j ∈ range (2 ^ q), (χ (odd_subseq S (j + 1)) + χ (odd_subseq S' (j + 1))) +
        ∑ j ∈ range (2 ^ q), (χ (even_subseq S (j + 1)) + χ (even_subseq S' (j + 1))) := by
      rw [pow_succ', sum_split_even_odd_lattice_sequence_convolution_3]
      rfl
    have h_abs_m_eq : (m : ℝ) = 2 * 2 ^ q - 1 :=
      eq_sub_of_add_eq (by rw [← pow_succ']; exact_mod_cast hm.symm)
    rw [hm] at h_shifted_eq_4 h_elliptic_eq
    rw [hA, pow_succ' _ (q + 1), hm]
    rw [h_abs_m_eq] at hL
    push_cast
    rw [pow_succ]
    linarith

def conv (r : ℕ) (Y Z : ℤ → L) (i : ℤ) : L := (Icc (-(r : ℤ)) r).sup fun j => Y j ⊓ Z (i - j)

structure antitone_bounded_sequence (r : ℕ) (Y : ℤ → L) : Prop where
  anti : Antitone Y
  top : ∀ j, Y j ≤ Y (-r)
  bot : ∀ j, (r : ℤ) < j → Y j = ⊥

section Int
variable {r : ℕ} {Y Z : ℤ → L} (hY : antitone_bounded_sequence r Y) (one_point_weighted_sum_probabilistic_independence_bounds : antitone_bounded_sequence r Z)

include hY in
theorem conv_lower_bound (one_point_weighted_sum_probabilistic_independence_bounds : Antitone Z) (i j : ℤ) : Y j ⊓ Z (i - j) ≤ conv r Y Z i := by
  rcases lt_or_ge (r : ℤ) j with h | h
  · simp [hY.bot j h]
  rcases lt_or_ge j (-(r : ℤ)) with h' | h'
  · exact (inf_le_inf (hY.top j) (one_point_weighted_sum_probabilistic_independence_bounds (by omega : i - -(r : ℤ) ≤ i - j))).trans
      (le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨le_rfl, by omega⟩))
  · exact le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨h', h⟩)

include one_point_weighted_sum_probabilistic_independence_bounds in
theorem conv_vanishes_beyond {i : ℤ} (hi : 2 * (r : ℤ) < i) : conv r Y Z i = ⊥ :=
  eq_bot_iff.2 <| Finset.sup_le fun j hj => by
    have := mem_Icc.1 hj
    simp [one_point_weighted_sum_probabilistic_independence_bounds.bot (i - j) (by omega)]

include hY one_point_weighted_sum_probabilistic_independence_bounds in
theorem shifted_interleave_equals_conv (i : ℕ) :
    combine_cases_map (fun j => Y (j - r)) (fun j => Z (j - r)) i = conv r Y Z (i - 2 * r) := by
  apply le_antisymm
  · refine convolution_upper_bound_lattice_sequence_convolution_3 fun j j' h => ?_
    convert conv_lower_bound hY one_point_weighted_sum_probabilistic_independence_bounds.anti (i - 2 * r : ℤ) (j - r) using 3
    omega
  · refine Finset.sup_le fun k hk => ?_
    have hk := mem_Icc.1 hk
    rcases le_or_gt (k + r) i with hki | hki
    · convert flat_val_bound_under_symmetric_structure (S := fun j : ℕ => Y (j - r)) (S' := fun j : ℕ => Z (j - r)) (i := i)
        (j := (k + r).toNat) (j' := i - (k + r).toNat) (by omega) using 3 <;> omega
    · refine (inf_le_inf (hY.anti (by omega : (i : ℤ) - r ≤ k)) ((one_point_weighted_sum_probabilistic_independence_bounds.top _).trans ?_)).trans
        (flat_val_bound_under_symmetric_structure (S := fun j : ℕ => Y (j - r)) (S' := fun j : ℕ => Z (j - r)) (i := i) (j := i)
          (j' := 0) (by omega))
      simp

theorem sum_reindex_shifted (f : ℤ → ℝ) {r n : ℕ} (hn : 2 * r ≤ n)
    (hf : ∀ j, (r : ℤ) < j → f j = 0) :
    ∑ j ∈ range n, f ((j + 1 : ℕ) - r) = ∑ i ∈ Ioc (-(r : ℤ)) r, f i := by
  have hz : ∑ j ∈ Ico (2 * r) n, f (((j + 1 : ℕ) : ℤ) - r) = 0 :=
    sum_eq_zero fun j hj => hf _ (by simp at hj; omega)
  rw [← sum_range_add_sum_Ico _ hn, hz, add_zero]
  refine sum_nbij' (fun j : ℕ => ((j + 1 : ℕ) : ℤ) - r) (fun i => (i + r - 1).toNat) ?_ ?_ ?_ ?_
    fun _ _ => rfl <;> intro a ha <;> simp at ha ⊢ <;> omega

include hY one_point_weighted_sum_probabilistic_independence_bounds in
theorem conv_subadditivity_bound [IsModularLattice L] {q : ℕ} (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r))
    (P : L → Prop) (hP : ∀ j, P (Y j) ∧ P (Z j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (e : ℝ)
    (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ i ∈ Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Ioc (-(2 * r : ℤ)) (2 * r), χ (conv r Y Z i) := by
  have log_bound_8 := dyadic_subadditivity_bound q (fun j : ℕ => Y (j - r)) (fun j : ℕ => Z (j - r))
    (fun a b hab => hY.anti (by omega))
    (fun a b hab => one_point_weighted_sum_probabilistic_independence_bounds.anti (by omega)) (by simpa using h0)
    (fun j hj => ⟨hY.bot _ (by omega), one_point_weighted_sum_probabilistic_independence_bounds.bot _ (by omega)⟩) P (fun j => hP _) hsup hinf χ e hχ
  have hL := sum_reindex_shifted (fun i => χ (Y i) + χ (Z i)) hq
    fun j hj => by simp [hY.bot j hj, one_point_weighted_sum_probabilistic_independence_bounds.bot j hj, h₀]
  have hR := sum_reindex_shifted (fun i => χ (conv r Y Z i)) (r := 2 * r) (n := 2 ^ (q + 1))
    (by rw [pow_succ]; omega) fun j hj => by rw [conv_vanishes_beyond one_point_weighted_sum_probabilistic_independence_bounds (by push_cast at hj; omega), h₀]
  simp only [Nat.cast_mul, Nat.cast_ofNat, ← shifted_interleave_equals_conv hY one_point_weighted_sum_probabilistic_independence_bounds] at hR
  linarith
end Int

end entropy_decomposition_determinant.ideal_norm_height_bounds
