module

public import Mathlib

@[expose] public section

open Finset
namespace entropy_decomposition_determinant.ideal_norm_height_bounds

variable {L : Type*} [Lattice L] [OrderBot L]

def preimage_2 (S S' : ℕ → L) (i : ℕ) : L := (range (i + 1)).sup fun j => S j ⊓ S' (i - j)

section Out
variable {S S' : ℕ → L} {i : ℕ} {t : L}

theorem flat_val_upper_bound_indexed_norm_entropy_fiber {j j' : ℕ} (h : j + j' = i) : S j ⊓ S' j' ≤ preimage_2 S S' i := by
  obtain rfl : j' = i - j := by omega
  exact le_sup (f := fun j => S j ⊓ S' (i - j)) (mem_range.2 (by omega))

theorem convolution_upper_bound_lattice_sequence_convolution_2 (h : ∀ j j', j + j' = i → S j ⊓ S' j' ≤ t) : preimage_2 S S' i ≤ t :=
  Finset.sup_le fun j hj => h j _ (by have := mem_range.1 hj; omega)

theorem convolution_zero_lattice_sequence_convolution_2 : preimage_2 S S' 0 = S 0 ⊓ S' 0 := by simp [preimage_2]

theorem le_sup_decomp (hS : Antitone S) (hS' : Antitone S') {j j' : ℕ} (h : j + j' = i + 1) :
    preimage_2 S S' i ≤ S j ⊔ S' j' :=
  convolution_upper_bound_lattice_sequence_convolution_2 fun k k' hk => by
    rcases le_or_gt j k with hj | hj
    · exact le_sup_of_le_left (inf_le_of_left_le (hS hj))
    · exact le_sup_of_le_right (inf_le_of_right_le (hS' (by omega)))

theorem le_S_zero (hS : Antitone S) : preimage_2 S S' i ≤ S 0 :=
  convolution_upper_bound_lattice_sequence_convolution_2 fun j _ _ => inf_le_of_left_le (hS j.zero_le)

theorem le_S'_zero (hS' : Antitone S') : preimage_2 S S' i ≤ S' 0 :=
  convolution_upper_bound_lattice_sequence_convolution_2 fun _ j' _ => inf_le_of_right_le (hS' j'.zero_le)

theorem le_modular [IsModularLattice L] (hS : Antitone S) (hS' : Antitone S') (h₀ : t ≤ S 0) (h₀' : t ≤ S' 0)
    (h : ∀ j j', j + j' + 1 = i → t ≤ S (j + 1) ⊔ S' (j' + 1)) : t ≤ preimage_2 S S' i := by
  induction i generalizing S t with
  | zero => exact convolution_zero_lattice_sequence_convolution_2 (S := S) (S' := S') ▸ le_inf h₀ h₀'
  | succ i ih =>
    set c := S 0 ⊓ S' (i + 1) with hc
    have h_prod_bound : (t ⊔ c) ⊓ S 1 ≤ preimage_2 (fun j => S (j + 1)) S' i := by
      refine ih (fun a b hab => hS (Nat.succ_le_succ hab)) inf_le_right
        (inf_le_of_left_le (sup_le h₀' (inf_le_of_right_le (hS' (Nat.zero_le _))))) fun j j' hj => ?_
      exact inf_le_of_left_le (sup_le (h (j + 1) j' (by omega))
        (le_sup_of_le_right (inf_le_of_right_le (hS' (by omega)))))
    have ht : t ≤ S 1 ⊔ c := by
      rw [hc, inf_comm, ← sup_inf_assoc_of_le _ (hS (Nat.zero_le 1))]
      exact le_inf (h 0 i (by omega)) h₀
    calc t ≤ (c ⊔ S 1) ⊓ (t ⊔ c) := le_inf (sup_comm (S 1) c ▸ ht) le_sup_left
      _ = c ⊔ S 1 ⊓ (t ⊔ c) := sup_inf_assoc_of_le _ le_sup_right
      _ ≤ preimage_2 S S' (i + 1) := sup_le (flat_val_upper_bound_indexed_norm_entropy_fiber (by omega)) <| (inf_comm _ _).le.trans <| h_prod_bound.trans <|
          convolution_upper_bound_lattice_sequence_convolution_2 fun j j' hj => flat_val_upper_bound_indexed_norm_entropy_fiber (S := S) (by omega)

theorem eq_bot_beyond {m : ℕ} (hb : ∀ j, m < j → S j = ⊥ ∧ S' j = ⊥) (hi : 2 * m < i) : preimage_2 S S' i = ⊥ :=
  le_bot_iff.1 <| convolution_upper_bound_lattice_sequence_convolution_2 fun j j' hj => by
    rcases lt_or_ge m j with h | h
    · exact inf_le_of_left_le (hb j h).1.le
    · exact inf_le_of_right_le (hb j' (by omega)).2.le

theorem preserves_property_lattice_sequence_convolution {P : L → Prop} (hbot : P ⊥) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b)) (i : ℕ) : P (preimage_2 S S' i) :=
  sup_induction hbot (fun a ha b hb => hsup a b ha hb) fun j _ => hinf _ _ (hP j).1 (hP _).2
end Out

def odd_subseq (S : ℕ → L) (j : ℕ) : L := S (2 * j - 1)
def even_subseq (S : ℕ → L) (j : ℕ) : L := S (2 * j)

section sieve_bilinear_intersection_axioms
variable {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
include hS

omit [OrderBot L] in
theorem odd_subseq_antitone : Antitone (odd_subseq S) := fun _ _ h => hS (by omega)
omit [OrderBot L] in
theorem even_subseq_antitone : Antitone (even_subseq S) := fun _ _ h => hS (by omega)

include hS'

omit hS hS' in
theorem odd_base_case : preimage_2 (odd_subseq S) (odd_subseq S') 1 = preimage_2 S S' 1 := by
  simp [preimage_2, odd_subseq, range_add_one]

theorem even_join_decomp (i : ℕ) :
    preimage_2 (odd_subseq S) (odd_subseq S') (i + 1) ⊔ preimage_2 (even_subseq S) (even_subseq S') i = preimage_2 S S' (2 * i) := by
  refine le_antisymm (sup_le (convolution_upper_bound_lattice_sequence_convolution_2 fun j j' h => ?_)
    (convolution_upper_bound_lattice_sequence_convolution_2 fun j j' h => flat_val_upper_bound_indexed_norm_entropy_fiber (j := 2 * j) (j' := 2 * j') (by omega))) (convolution_upper_bound_lattice_sequence_convolution_2 fun k k' h => ?_)
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine le_trans ?_ (flat_val_upper_bound_indexed_norm_entropy_fiber (j := 0) (j' := 2 * i) (by omega))
      exact inf_le_inf le_rfl (hS' (by omega))
    rcases Nat.eq_zero_or_pos j' with rfl | hj'
    · refine le_trans ?_ (flat_val_upper_bound_indexed_norm_entropy_fiber (j := 2 * i) (j' := 0) (by omega))
      exact inf_le_inf (hS (by omega)) le_rfl
    exact flat_val_upper_bound_indexed_norm_entropy_fiber (j := 2 * j - 1) (j' := 2 * j' - 1) (by omega)
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · obtain rfl : k' = 2 * (i - j) := by omega
      exact le_sup_of_le_right (flat_val_upper_bound_indexed_norm_entropy_fiber (S := even_subseq S) (S' := even_subseq S') (by omega))
    · refine le_sup_of_le_left (le_trans ?_ (flat_val_upper_bound_indexed_norm_entropy_fiber (j := j + 1) (j' := i - j) (by omega)))
      exact inf_le_inf (hS (by omega)) (hS' (by omega))

theorem odd_meet_decomp [IsModularLattice L] (i : ℕ) :
    preimage_2 (odd_subseq S) (odd_subseq S') (i + 1) ⊓ preimage_2 (even_subseq S) (even_subseq S') i = preimage_2 S S' (2 * i + 1) := by
  refine le_antisymm (le_modular hS hS' ?_ ?_ fun k k' h => ?_) (convolution_upper_bound_lattice_sequence_convolution_2 fun k k' h => le_inf ?_ ?_)
  · exact inf_le_of_right_le (le_S_zero (even_subseq_antitone hS))
  · exact inf_le_of_right_le (le_S'_zero (even_subseq_antitone hS'))
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · refine inf_le_of_left_le ((le_sup_decomp (odd_subseq_antitone hS) (odd_subseq_antitone hS') (j := j + 1) (j' := i + 1 - j)
        (by omega)).trans (sup_le_sup (hS (by omega)) (hS' (by omega))))
    · refine inf_le_of_right_le ((le_sup_decomp (even_subseq_antitone hS) (even_subseq_antitone hS') (j := j + 1) (j' := i - j)
        (by omega)).trans (sup_le_sup (hS (by omega)) (hS' (by omega))))
  · refine le_trans ?_ (flat_val_upper_bound_indexed_norm_entropy_fiber (j := (k + 1) / 2) (j' := (k' + 1) / 2) (by omega))
    exact inf_le_inf (hS (by omega)) (hS' (by omega))
  · refine le_trans ?_ (flat_val_upper_bound_indexed_norm_entropy_fiber (j := k / 2) (j' := k' / 2) (by omega))
    exact inf_le_inf (hS (by omega)) (hS' (by omega))
end sieve_bilinear_intersection_axioms

theorem sum_split_even_odd_lattice_sequence_convolution_2 (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ j ∈ range m, f (2 * j) + ∑ j ∈ range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring

theorem subadditivity_inequality_lattice_sequence_convolution [IsModularLattice L] {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
    (m : ℕ) (hb : preimage_2 (odd_subseq S) (odd_subseq S') (m + 2) = ⊥) (χ : L → ℝ) (e : ℝ)
    (hχ : ∀ i, χ (preimage_2 (odd_subseq S) (odd_subseq S') (i + 1)) + χ (preimage_2 (even_subseq S) (even_subseq S') i) - e ≤
      χ (preimage_2 (odd_subseq S) (odd_subseq S') (i + 1) ⊔ preimage_2 (even_subseq S) (even_subseq S') i) +
        χ (preimage_2 (odd_subseq S) (odd_subseq S') (i + 1) ⊓ preimage_2 (even_subseq S) (even_subseq S') i)) :
    ∑ i ∈ range (m + 1), χ (preimage_2 (odd_subseq S) (odd_subseq S') (i + 1)) +
        ∑ i ∈ range (m + 1), χ (preimage_2 (even_subseq S) (even_subseq S') (i + 1)) - m * e ≤
      ∑ i ∈ range (2 * (m + 1)), χ (preimage_2 S S' (i + 1)) := by
  have hlast : preimage_2 (even_subseq S) (even_subseq S') (m + 1) = preimage_2 S S' (2 * m + 1 + 1) := by
    rw [← bot_sup_eq (preimage_2 (even_subseq S) _ _), ← hb, even_join_decomp hS hS']; rfl
  have hmid : ∑ i ∈ range m, (χ (preimage_2 (odd_subseq S) (odd_subseq S') (i + 1 + 1)) + χ (preimage_2 (even_subseq S) (even_subseq S') (i + 1)) - e) ≤
      ∑ i ∈ range m, (χ (preimage_2 S S' (2 * i + 1 + 1)) + χ (preimage_2 S S' (2 * (i + 1) + 1))) :=
    sum_le_sum fun i _ => by
      have := hχ (i + 1)
      rwa [even_join_decomp hS hS', odd_meet_decomp hS hS'] at this
  rw [sum_split_even_odd_lattice_sequence_convolution_2, sum_range_succ' (fun i => χ (preimage_2 (odd_subseq S) (odd_subseq S') (i + 1))),
    sum_range_succ' (fun i => χ (preimage_2 S S' (2 * i + 1))), sum_range_succ, sum_range_succ, hlast, zero_add,
    odd_base_case]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hmid
  simp only [mul_zero, zero_add]
  linarith

theorem main_subadditivity_bound [IsModularLattice L] (q : ℕ) (S S' : ℕ → L) (hS : Antitone S) (hS' : Antitone S')
    (h0 : S 0 = S' 0) (hb : ∀ j, 2 ^ q < j → S j = ⊥ ∧ S' j = ⊥)
    (P : L → Prop) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ j ∈ range (2 ^ q), (χ (S (j + 1)) + χ (S' (j + 1))) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ range (2 ^ (q + 1)), χ (preimage_2 S S' (i + 1)) := by
  have hbot : P ⊥ := (hb (2 ^ q + 1) (Nat.lt_succ_self _)).1 ▸ (hP _).1
  have he : 0 ≤ e := by
    have := hχ ⊥ ⊥ hbot hbot
    rw [sup_idem, inf_idem] at this
    linarith
  induction q generalizing S S' with
  | zero =>
    have h₁ : preimage_2 S S' 1 = S 1 ⊔ S' 1 := by
      refine le_antisymm (le_sup_decomp hS hS' rfl) (sup_le ?_ ?_)
      · exact (le_inf le_rfl ((hS zero_le_one).trans h0.le)).trans (flat_val_upper_bound_indexed_norm_entropy_fiber (j := 1) (j' := 0) rfl)
      · exact (le_inf ((hS' zero_le_one).trans h0.ge) le_rfl).trans (flat_val_upper_bound_indexed_norm_entropy_fiber (j := 0) (j' := 1) rfl)
    have h₂ : preimage_2 S S' 2 = S 1 ⊓ S' 1 := by
      simp [preimage_2, range_add_one, (hb 2 (by norm_num)).1, (hb 2 (by norm_num)).2]
    simpa [sum_range_succ, h₁, h₂] using hχ _ _ (hP 1).1 (hP 1).2
  | succ q ih =>
    have hbo : ∀ j, 2 ^ q < j → odd_subseq S j = ⊥ ∧ odd_subseq S' j = ⊥ := fun j hj => hb _ (by rw [pow_succ]; omega)
    have hbe : ∀ j, 2 ^ q < j → even_subseq S j = ⊥ ∧ even_subseq S' j = ⊥ := fun j hj => hb _ (by rw [pow_succ]; omega)
    have h_proj_orth : ∀ j, P (odd_subseq S j) ∧ P (odd_subseq S' j) := fun j => hP _
    have hPe : ∀ j, P (even_subseq S j) ∧ P (even_subseq S' j) := fun j => hP _
    have ho := ih (odd_subseq S) (odd_subseq S') (odd_subseq_antitone hS) (odd_subseq_antitone hS') h0 hbo h_proj_orth
    have homogeneous_form_eval_diophantine_approximation_main_2 := ih (even_subseq S) (even_subseq S') (even_subseq_antitone hS) (even_subseq_antitone hS') h0 hbe hPe
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (q + 1) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
    have subadditivity_result_2 := subadditivity_inequality_lattice_sequence_convolution hS hS' m (eq_bot_beyond hbo (by rw [pow_succ] at hm; omega)) χ e fun i =>
      hχ _ _ (preserves_property_lattice_sequence_convolution hbot h_proj_orth hsup hinf _) (preserves_property_lattice_sequence_convolution hbot hPe hsup hinf _)
    have hm' : (m : ℝ) + 1 = 2 * 2 ^ q := by rw [← pow_succ']; exact_mod_cast hm.symm
    rw [← hm, ← pow_succ'] at subadditivity_result_2
    have opaque_X_property_from_group_data : ∑ j ∈ range (2 ^ (q + 1)), (χ (S (j + 1)) + χ (S' (j + 1))) =
        ∑ j ∈ range (2 ^ q), (χ (odd_subseq S (j + 1)) + χ (odd_subseq S' (j + 1))) +
          ∑ j ∈ range (2 ^ q), (χ (even_subseq S (j + 1)) + χ (even_subseq S' (j + 1))) := by
      rw [pow_succ', sum_split_even_odd_lattice_sequence_convolution_2]; rfl
    rw [opaque_X_property_from_group_data]
    push_cast
    have : (2 : ℝ) ^ (q + 1) * (q + 1 + 1) * e = 2 * (2 ^ q * (q + 1) * e) + m * e + e := by
      rw [pow_succ']; linear_combination (-e) * hm'
    linarith

def conv (r : ℕ) (Y Z : ℤ → L) (i : ℤ) : L := (Icc (-(r : ℤ)) r).sup fun j => Y j ⊓ Z (i - j)

structure antitone_bounded_sequence (r : ℕ) (Y : ℤ → L) : Prop where
  anti : Antitone Y
  top : ∀ j, Y j ≤ Y (-r)
  bot : ∀ j, (r : ℤ) < j → Y j = ⊥

section Int
variable {r : ℕ} {Y Z : ℤ → L} (hY : antitone_bounded_sequence r Y) (morphism_evaluation_at_points : antitone_bounded_sequence r Z)

include hY in
theorem conv_ge_term (morphism_evaluation_at_points : Antitone Z) (i j : ℤ) : Y j ⊓ Z (i - j) ≤ conv r Y Z i := by
  rcases lt_or_ge (r : ℤ) j with h | h
  · exact inf_le_of_left_le ((hY.bot j h).le.trans bot_le)
  rcases le_total (-(r : ℤ)) j with h' | h'
  · exact le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨h', h⟩)
  · exact le_trans (inf_le_inf (hY.top j) (morphism_evaluation_at_points (by omega)))
      (le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨le_rfl, by omega⟩))

include morphism_evaluation_at_points in
theorem conv_vanishes_beyond_range {i : ℤ} (hi : 2 * (r : ℤ) < i) : conv r Y Z i = ⊥ :=
  le_bot_iff.1 <| Finset.sup_le fun j hj =>
    inf_le_of_right_le (morphism_evaluation_at_points.bot _ (by have := (mem_Icc.1 hj).2; omega)).le

include hY morphism_evaluation_at_points in
theorem conv_shift_eq (i : ℕ) : preimage_2 (fun j => Y (j - r)) (fun j => Z (j - r)) i = conv r Y Z (i - 2 * r) := by
  refine le_antisymm (convolution_upper_bound_lattice_sequence_convolution_2 fun j j' h => ?_) (Finset.sup_le fun j hj => ?_)
  · exact le_trans (inf_le_inf le_rfl (morphism_evaluation_at_points.anti (by omega))) (conv_ge_term hY morphism_evaluation_at_points.anti _ (j - r))
  · have hj := mem_Icc.1 hj
    rcases le_total (j + r) i with h | h
    · refine le_trans ?_ (flat_val_upper_bound_indexed_norm_entropy_fiber (j := (j + r).toNat) (j' := (i - (j + r)).toNat) (by omega))
      exact inf_le_inf (hY.anti (by omega)) (morphism_evaluation_at_points.anti (by omega))
    · refine le_trans ?_ (flat_val_upper_bound_indexed_norm_entropy_fiber (j := i) (j' := 0) rfl)
      exact inf_le_inf (hY.anti (by omega)) (by simpa using morphism_evaluation_at_points.top _)

theorem sum_range_eq_sum_Ioc (f : ℤ → ℝ) {r n : ℕ} (hn : 2 * r ≤ n) (hf : ∀ j, (r : ℤ) < j → f j = 0) :
    ∑ j ∈ range n, f ((j + 1 : ℕ) - r) = ∑ i ∈ Ioc (-(r : ℤ)) r, f i := by
  rw [← sum_subset (range_mono hn) fun j _ hj => hf _ (by rw [mem_range] at hj; omega)]
  refine sum_bij (fun j _ => ((j + 1 : ℕ) : ℤ) - r) (fun j hj => ?_) (fun j _ k _ h => by omega) (fun i hi => ?_)
    fun _ _ => rfl
  · rw [mem_range] at hj
    rw [mem_Ioc]
    omega
  · rw [mem_Ioc] at hi
    exact ⟨(i + r - 1).toNat, mem_range.2 (by omega), by omega⟩

include hY morphism_evaluation_at_points in
theorem conv_subadditivity_inequality [IsModularLattice L] {q : ℕ} (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r))
    (P : L → Prop) (hP : ∀ j, P (Y j) ∧ P (Z j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ i ∈ Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Ioc (-(2 * r : ℤ)) (2 * r), χ (conv r Y Z i) := by
  have h := main_subadditivity_bound q (fun j => Y (j - r)) (fun j => Z (j - r)) (fun a b h => hY.anti (by omega))
    (fun a b h => morphism_evaluation_at_points.anti (by omega)) (by simpa using h0)
    (fun j hj => ⟨hY.bot _ (by omega), morphism_evaluation_at_points.bot _ (by omega)⟩) P (fun j => hP _) hsup hinf χ e hχ
  simp only [conv_shift_eq hY morphism_evaluation_at_points] at h
  rw [sum_range_eq_sum_Ioc (fun i => χ (Y i) + χ (Z i)) hq fun j hj => by simp [hY.bot j hj, morphism_evaluation_at_points.bot j hj, h₀]] at h
  have h' := sum_range_eq_sum_Ioc (fun i => χ (conv r Y Z i)) (r := 2 * r) (n := 2 ^ (q + 1))
    (by rw [pow_succ]; omega) fun j hj => by rw [conv_vanishes_beyond_range morphism_evaluation_at_points (by omega), h₀]
  push_cast at h h'
  rwa [h'] at h
end Int

end entropy_decomposition_determinant.ideal_norm_height_bounds
