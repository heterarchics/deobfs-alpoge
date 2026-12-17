import Proofs.flat_derivation_extension
import Proofs.laurent_series_valuation_3
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_derivation_transfer

open bounded_height_framework.reduced_basis_valuation

section Local

variable {K L : Type} [Field K] [Field L] [Algebra K L] [alg_closed_char_zero_with_transcendental_ext K L]

theorem valuation_one_implies_nonzero_valuation_derivation_transfer_2 (P : valuation_subring_data_reduced_basis_valuation K L) {z : L} (hz : P.to_fin_conversion z = 1) : z ≠ 0 := by
  intro h
  rw [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at hz
  exact absurd hz (by norm_num)

theorem valuation_zero_at_zero_valuation_residue_field_approximation (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation K L) : P.val (0 : L) = 0 := by
  simpa using P.val_algebraMap_eq_id hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (0 : K)

theorem z_adic_remainder_of_zero (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation K L) (z : L) (n : ℕ) : P.reduced_power z 0 n = 0 := by
  induction n with
  | zero => simp [valuation_subring_data_reduced_basis_valuation.reduced_power]
  | succ n ih => simp [valuation_subring_data_reduced_basis_valuation.reduced_power, ih, valuation_zero_at_zero_valuation_residue_field_approximation hL P]

theorem zero_index_eq_zero (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation K L) (z : L) (i : ℤ) : P.basis_enum z i 0 = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.basis_enum
  split_ifs
  · rfl
  · rw [z_adic_remainder_of_zero hL P, valuation_zero_at_zero_valuation_residue_field_approximation hL P]

theorem higher_valuation_divisibility (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation K L) {z : L} (hz : P.to_fin_conversion z = 1) (f : L) (n : ℕ) :
    P.upper_tail_sup 0 (P.reduced_power z f n) := by
  have norm_nonneg_z := valuation_one_implies_nonzero_valuation_derivation_transfer_2 P hz
  induction n with
  | zero =>
    change P.upper_tail_sup 0 (f * z ^ (-(P.to_fin_conversion f)))
    by_cases hf : f = 0
    · exact Or.inl (by simp [hf])
    · right
      rw [hL.valuation_log_index_multiplicative_height_valuation_decompositio K L P _ _ hf (zpow_ne_zero _ norm_nonneg_z), P.valuation_int_pow_scales hL.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz]
      omega
  | succ n ih =>
    change P.upper_tail_sup 0 ((P.reduced_power z f n - algebraMap K L (P.val (P.reduced_power z f n))) / z)
    by_cases h0 : P.reduced_power z f n - algebraMap K L (P.val (P.reduced_power z f n)) = 0
    · exact Or.inl (by rw [h0, zero_div])
    · have h1 := (P.val_residue_exists hL.val_residue_approx ih).resolve_left h0
      right
      rw [P.valuation_div_subtracts hL.valuation_log_index_multiplicative_height_valuation_decompositio h0 norm_nonneg_z, hz]
      omega

theorem valuation_taylor_expansion (P : valuation_subring_data_reduced_basis_valuation K L) {z : L} (hz : P.to_fin_conversion z = 1) (f : L)
    (n : ℕ) : f = (∑ l ∈ Finset.Ico (P.to_fin_conversion f) (P.to_fin_conversion f + n),
      algebraMap K L (P.basis_enum z l f) * z ^ l) + z ^ (P.to_fin_conversion f + n) * P.reduced_power z f n := by
  have norm_nonneg_z := valuation_one_implies_nonzero_valuation_derivation_transfer_2 P hz
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, valuation_subring_data_reduced_basis_valuation.reduced_power]
    rw [mul_left_comm, ← zpow_add₀ norm_nonneg_z, add_neg_cancel, zpow_zero, mul_one]
  | succ n ih =>
    have hI : Finset.Ico (P.to_fin_conversion f) (P.to_fin_conversion f + ((n + 1 : ℕ) : ℤ)) =
        insert (P.to_fin_conversion f + n) (Finset.Ico (P.to_fin_conversion f) (P.to_fin_conversion f + n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have hc : P.basis_enum z (P.to_fin_conversion f + n) f = P.val (P.reduced_power z f n) := by
      unfold valuation_subring_data_reduced_basis_valuation.basis_enum
      split_ifs with h
      · omega
      · rw [add_sub_cancel_left, Int.toNat_natCast]
    have hr : P.reduced_power z f (n + 1) * z = P.reduced_power z f n - algebraMap K L (P.val (P.reduced_power z f n)) :=
      div_mul_cancel₀ _ norm_nonneg_z
    have key : z ^ (P.to_fin_conversion f + n) * P.reduced_power z f n = algebraMap K L (P.val (P.reduced_power z f n)) *
        z ^ (P.to_fin_conversion f + n) + z ^ (P.to_fin_conversion f + ((n + 1 : ℕ) : ℤ)) * P.reduced_power z f (n + 1) := by
      push_cast
      rw [← add_assoc, zpow_add_one₀ norm_nonneg_z]
      linear_combination (-(z ^ (P.to_fin_conversion f + n))) * hr
    rw [hI, Finset.sum_insert (by simp), hc]
    calc f = _ := ih
      _ = _ := by rw [key]; ring

theorem step_bound_transfer (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : good_element_condition_growth_sequence_moments b a) {z w : L} (hz : P.to_fin_conversion z = 1) (hw : P.to_fin_conversion w = 1) (ha : P.upper_tail_sup 0 (a z)) :
    P.upper_tail_sup 0 (a w) := by
  have h1 := (hL.h_derivation_coeff_formula K L P z a b hz hab).1.mpr ((hL.valuation_ring_char K L P _).mpr ha)
  have hw' : w ∈ P.R := (hL.valuation_ring_char K L P w).mpr (Or.inr (by rw [hw]; norm_num))
  exact (hL.valuation_ring_char K L P _).mp (h1 w hw')

theorem valuation_neg_twice_K (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame K L) {q : L} (hq : q ∈ X.R 2 0) (P : valuation_subring_data_reduced_basis_valuation K L)
    {z : L} (hz : P.to_fin_conversion z = 1) : P.upper_tail_sup (2 * P.to_fin_conversion (X.D z)) q := by
  have hq' : q ∈ bounded_element_submodule K ((2 : ℤ) • X.K + 0) := hq
  have h := (hL.valuation_ring_membership K L _ q).mp hq' P
  have hK := hL.frame_k_formula K L X P z hz
  convert h using 1
  simp [hK]

theorem valuation_vanishes_outside_poles (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame K L) (a : Derivation ℤ L L) {q : L}
    (hq : q ∈ X.R 2 0) (P : valuation_subring_data_reduced_basis_valuation K L) {z : L} (hz : P.to_fin_conversion z = 1) (ha : P.upper_tail_sup 0 (a z)) :
    X.residue_map_abbrev P (q * a z / X.D z) = 0 := by
  have hD := X.frame_derivative_nonzero_at_root_reduced_basis_valuation hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value P hz
  have hK := hL.frame_k_formula K L X P z hz
  apply hL.frame_vanishing_2 K L X P
  rw [hK, neg_neg, div_eq_mul_inv]
  have hi : P.upper_tail_sup (-P.to_fin_conversion (X.D z)) (X.D z)⁻¹ := Or.inr (le_of_eq (P.valuation_inv_negates hL.valuation_log_index_multiplicative_height_valuation_decompositio hD).symm)
  have h1 := P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (valuation_neg_twice_K hL X hq P hz) ha) hi
  exact P.val_mono_valuation_algebraic_properties_3 (by omega) h1

theorem derivation_valuation_equality_valuation_derivation_transfer_2 (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : good_element_condition_growth_sequence_moments b a) {q : L} (hq : q ∈ X.R 2 0) (P : valuation_subring_data_reduced_basis_valuation K L) {z w : L} (hz : P.to_fin_conversion z = 1)
    (hw : P.to_fin_conversion w = 1) : X.residue_map_abbrev P (q * a z / X.D z) = X.residue_map_abbrev P (q * a w / X.D w) := by
  have hDz := X.frame_derivative_nonzero_at_root_reduced_basis_valuation hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value P hz
  have h_denominator_bound := X.frame_derivative_nonzero_at_root_reduced_basis_valuation hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value P hw
  let δ : Derivation ℤ L L := a - (a w / X.D w) • X.D.restrictScalars ℤ
  have hδ : ∀ y, δ y = a y - a w / X.D w * X.D y := fun y => rfl
  have delta_eq_one : good_element_condition_growth_sequence_moments b δ := fun y => by rw [hδ, hab y, X.D.map_algebraMap, mul_zero, sub_zero]
  have pair_component : P.upper_tail_sup 0 (δ w) := Or.inl (by rw [hδ, div_mul_cancel₀ _ h_denominator_bound, sub_self])
  have h0 := valuation_vanishes_outside_poles hL X δ hq P hz (step_bound_transfer hL P b δ delta_eq_one hw hz pair_component)
  have he : q * a z / X.D z = q * a w / X.D w + q * δ z / X.D z := by
    rw [hδ]
    field_simp
    ring
  rw [he, (hL.h_frame_map_linearity K L X P _ _ 0).1, h0, add_zero]

theorem frame_derivative_valuation_shift (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : good_element_condition_growth_sequence_moments b a) {z : L} (hz : P.to_fin_conversion z = 1) {e : ℤ} (norm_nonneg_z : a z ≠ 0) (he : P.to_fin_conversion (a z) = -e)
    (he1 : 1 ≤ e) {f : L} (hf : f ≠ 0) (hn : P.to_fin_conversion f ≠ 0) :
    a f ≠ 0 ∧ P.to_fin_conversion (a f) = P.to_fin_conversion f - 1 - e := by
  have hch : CharZero K := alg_closed_char_zero_with_transcendental_ext.char_zero_k (F := L)
  have hD := (hL.h_derivation_coeff_formula K L P z a b hz hab).2 f
  have hfc : ∀ i < P.to_fin_conversion f, P.basis_enum z i f = 0 := fun i hi => by
    simp [valuation_subring_data_reduced_basis_valuation.basis_enum, hi]
  have ideal_restriction_norm_bound : ∀ i < P.to_fin_conversion f - 1 - e, P.basis_enum z i (a f) = 0 := by
    intro i hi
    rw [hD, hfc i (by omega), map_zero, zero_add, he, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have htop : P.basis_enum z (P.to_fin_conversion f - 1 - e) (a f) ≠ 0 := by
    rw [hD, hfc _ (by omega), map_zero, zero_add, he,
      show P.to_fin_conversion f - 1 - e + 1 - P.to_fin_conversion f = -e by ring, Finset.Icc_self, Finset.sum_singleton,
      show P.to_fin_conversion f - 1 - e - -e + 1 = P.to_fin_conversion f by ring]
    have h1 := (hL.coeff_nonvanishing K L P z (a z) hz norm_nonneg_z).2
    have h2 := (hL.coeff_nonvanishing K L P z f hz hf).2
    rw [he] at h1
    exact mul_ne_zero (mul_ne_zero h1 (Int.cast_ne_zero.mpr hn)) h2
  have haf : a f ≠ 0 := fun h => htop (by rw [h, zero_index_eq_zero hL])
  refine ⟨haf, ?_⟩
  have h3 := hL.coeff_nonvanishing K L P z (a f) hz haf
  rcases lt_trichotomy (P.to_fin_conversion (a f)) (P.to_fin_conversion f - 1 - e) with h | h | h
  · exact absurd (ideal_restriction_norm_bound _ h) h3.2
  · exact h
  · exact absurd (h3.1 _ h) htop

theorem derivation_preserves_positivity (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : good_element_condition_growth_sequence_moments b a) (A : Subring L) (hA : ∀ f ∈ A, a f ∈ A) (hR : ∀ f ∈ A, P.upper_tail_sup 0 f)
    (hfr : ∀ y : L, ∃ u ∈ A, ∃ s ∈ A, y = u / s) {z : L} (hz : P.to_fin_conversion z = 1) : P.upper_tail_sup 0 (a z) := by
  by_contra H
  have norm_nonneg_z : a z ≠ 0 := fun h => H (Or.inl h)
  have hneg : P.to_fin_conversion (a z) < 0 := by
    by_contra h'
    exact H (Or.inr (by omega))
  set e := -P.to_fin_conversion (a z) with e_def
  have he : P.to_fin_conversion (a z) = -e := by omega
  have he1 : 1 ≤ e := by omega
  have add_order_eq_n : ∀ f ∈ A, f ≠ 0 → 0 ≤ P.to_fin_conversion f := fun f hf h0 => (hR f hf).resolve_left h0
  have gauss_valuation_on_polynomials : ∀ N : ℕ, ∀ f ∈ A, f ≠ 0 → P.to_fin_conversion f = N → (e + 1) ∣ P.to_fin_conversion f := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro f hf h0 hN
      by_cases valuation_bound_submodule_2 : N = 0
      · rw [hN, valuation_bound_submodule_2]
        exact dvd_zero _
      have ⟨haf, h_base_change_neg⟩ := frame_derivative_valuation_shift hL P b a hab hz norm_nonneg_z he he1 h0 (by omega)
      have hpos := add_order_eq_n _ (hA f hf) haf
      have h1 := ih (P.to_fin_conversion (a f)).toNat (by omega) _ (hA f hf) haf (by omega)
      have h2 : P.to_fin_conversion f = P.to_fin_conversion (a f) + (e + 1) := by omega
      rw [h2]
      exact dvd_add h1 (dvd_refl _)
  obtain ⟨u, hu, s, hs, h_fr_result⟩ := hfr z
  have hz' := valuation_one_implies_nonzero_valuation_derivation_transfer_2 P hz
  have hs0 : s ≠ 0 := fun h => hz' (by rw [h_fr_result, h, div_zero])
  have hu0 : u ≠ 0 := fun h => hz' (by rw [h_fr_result, h, zero_div])
  have h1 := gauss_valuation_on_polynomials _ u hu hu0 (Int.toNat_of_nonneg (add_order_eq_n u hu hu0)).symm
  have h2 := gauss_valuation_on_polynomials _ s hs hs0 (Int.toNat_of_nonneg (add_order_eq_n s hs hs0)).symm
  have h3 : P.to_fin_conversion z = P.to_fin_conversion u - P.to_fin_conversion s := by rw [h_fr_result, P.valuation_div_subtracts hL.valuation_log_index_multiplicative_height_valuation_decompositio hu0 hs0]
  have h4 : (e + 1) ∣ P.to_fin_conversion z := by
    rw [h3]
    exact dvd_sub h1 h2
  rw [hz] at h4
  have := Int.le_of_dvd one_pos h4
  omega

end Local

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_derivation_transfer
