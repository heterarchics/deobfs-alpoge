import Proofs.transcendence_main_implications

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.divisor_valuation_degree
open reduced_basis_valuation
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valuation_alt_zero_maps_to_zero (P : valuation_subring_data_reduced_basis_valuation k K) : P.to_fin_conversion (0 : K) = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hS : ¬ BddAbove {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := by
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hb hm
    omega
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
  rw [if_pos h0, Nat.sSup_of_not_bddAbove hS]
  simp

theorem valuation_map_zero_divisor_valuation_degree : reduced_basis_valuation.property_closed_under_division k (0 : K) = 0 := by
  have h : (Function.support fun P : valuation_subring_data_reduced_basis_valuation k K => P.to_fin_conversion (0 : K)) = ∅ := by
    ext P; simp [valuation_alt_zero_maps_to_zero]
  unfold reduced_basis_valuation.property_closed_under_division divisor_data.witt_vector_curry
  rw [dif_pos (by rw [h]; exact Set.finite_empty)]
  ext P
  simp [valuation_alt_zero_maps_to_zero]

theorem height_equals_negative_value (D : divisor_data k K) (s : Finset (valuation_subring_data_reduced_basis_valuation k K)) (hs : D.support ⊆ s) :
    D.derivation_negativity_degree = ∑ P ∈ s, max 0 (-D P) :=
  Finsupp.sum_of_support_subset D hs (fun _ n => max 0 (-n)) (fun _ _ => by simp)

theorem frame_sum_formula (D : divisor_data k K) (s : Finset (valuation_subring_data_reduced_basis_valuation k K)) (hs : D.support ⊆ s) :
    D.degree_2 = ∑ P ∈ s, D P :=
  Finsupp.sum_of_support_subset D hs (fun _ n => n) (fun _ _ => rfl)

theorem defect_nonneg_divisor_valuation_degree (D : divisor_data k K) : 0 ≤ D.derivation_negativity_degree := by
  rw [height_equals_negative_value D D.support subset_rfl]
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem integer_valuation_eq_defect (f : K) : (element_degree_as_nat k f : ℤ) = (reduced_basis_valuation.property_closed_under_division k f).derivation_negativity_degree :=
  Int.toNat_of_nonneg (defect_nonneg_divisor_valuation_degree _)

theorem integer_valuation_zero_divisor_valuation_degree : element_degree_as_nat k (0 : K) = 0 := by
  unfold element_degree_as_nat
  rw [valuation_map_zero_divisor_valuation_degree]
  simp [divisor_data.derivation_negativity_degree]

variable [alg_closed_char_zero_with_transcendental_ext k K] (L : conjecture_bundle_reduced_basis_valuation)
include L

theorem valuation_agrees_with {f : K} (hf : f ≠ 0) (P : valuation_subring_data_reduced_basis_valuation k K) : reduced_basis_valuation.property_closed_under_division k f P = P.to_fin_conversion f := by
  have h : (Function.support fun P : valuation_subring_data_reduced_basis_valuation k K => P.to_fin_conversion f).Finite := L.valuation_finite_support_3 k K f hf
  unfold reduced_basis_valuation.property_closed_under_division divisor_data.witt_vector_curry
  rw [dif_pos h]
  rfl

theorem mem_prime_factors_iff {f : K} (hf : f ≠ 0) {P : valuation_subring_data_reduced_basis_valuation k K} (h : P.to_fin_conversion f ≠ 0) :
    P ∈ (reduced_basis_valuation.property_closed_under_division k f).support := by
  rw [Finsupp.mem_support_iff, valuation_agrees_with L hf]; exact h

theorem integer_val_as_sum_neg_valuations {f : K} (hf : f ≠ 0) (s : Finset (valuation_subring_data_reduced_basis_valuation k K))
    (hs : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s) :
    (element_degree_as_nat k f : ℤ) = ∑ P ∈ s, max 0 (-P.to_fin_conversion f) := by
  rw [integer_valuation_eq_defect, height_equals_negative_value _ s]
  · exact Finset.sum_congr rfl fun P _ => by rw [valuation_agrees_with L hf]
  · intro P hP
    rw [Finsupp.mem_support_iff, valuation_agrees_with L hf] at hP
    exact hs P hP

theorem sum_max_pos_eq_sum_max_neg {f : K} (hf : f ≠ 0) (s : Finset (valuation_subring_data_reduced_basis_valuation k K))
    (hs : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (P.to_fin_conversion f) = ∑ P ∈ s, max 0 (-P.to_fin_conversion f) := by
  have h0 : (reduced_basis_valuation.property_closed_under_division k f).degree_2 = 0 := L.valuation_sep k K f hf
  rw [frame_sum_formula _ s (fun P hP => hs P (by rwa [Finsupp.mem_support_iff, valuation_agrees_with L hf] at hP))] at h0
  have h1 : ∑ P ∈ s, reduced_basis_valuation.property_closed_under_division k f P = ∑ P ∈ s, (max 0 (P.to_fin_conversion f) - max 0 (-P.to_fin_conversion f)) :=
    Finset.sum_congr rfl fun P _ => by
      rw [valuation_agrees_with L hf]; simp only [max_def]; split_ifs <;> omega
  rw [h1, Finset.sum_sub_distrib] at h0
  linarith

theorem valuation_inv_negates {f : K} (hf : f ≠ 0) (P : valuation_subring_data_reduced_basis_valuation k K) : P.to_fin_conversion f⁻¹ = -P.to_fin_conversion f := by
  have h := L.valuation_log_index_multiplicative_height_valuation_decompositio k K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf] at h
  have h1 : P.to_fin_conversion (1 : K) = 0 := by
    have := L.trivial_on_base k K P 1 one_ne_zero
    rwa [map_one] at this
  omega

end bounded_height_framework.algebraic_independence_bounding.divisor_valuation_degree
