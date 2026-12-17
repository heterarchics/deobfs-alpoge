import Proofs.frame_valuation_bounds_2

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_bounds_and_frames
open reduced_basis_valuation divisor_valuation_degree
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (L : conjecture_bundle_reduced_basis_valuation)
include L

theorem frame_support_sum_bound (X : Frame k K) (s : Finset (valuation_subring_data_reduced_basis_valuation k K)) (hs1 : X.K.support ⊆ s)
    (pfaffian_as_determinant_of_submatrix : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion X.x ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (X.K P) ≤ 2 * (genus_2 k K : ℤ) - 2 + 2 * element_degree_as_nat k X.x := by
  have total_coeff_degree : X.K.degree_2 = 2 * (genus_2 k K : ℤ) - 2 := L.rank_formula_3 k K X
  rw [frame_sum_formula X.K s hs1] at total_coeff_degree
  have h1 : ∑ P ∈ s, max 0 (X.K P) = ∑ P ∈ s, X.K P + ∑ P ∈ s, max 0 (-X.K P) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by simp only [max_def]; split_ifs <;> omega
  have h2 : ∑ P ∈ s, max 0 (-X.K P) ≤ 2 * element_degree_as_nat k X.x := by
    rw [integer_val_as_sum_neg_valuations L (eval_ratio_nonzero X) s pfaffian_as_determinant_of_submatrix, Finset.mul_sum]
    exact Finset.sum_le_sum fun P _ => (frame_K_bound_by_valuation_x L X P).1
  linarith

theorem ncard_nonzero_points_bound (X : Frame k K) :
    {P | X.K P ≠ 0}.ncard ≤ 2 * genus_2 k K + 4 * element_degree_as_nat k X.x := by
  let s := X.K.support ∪ (reduced_basis_valuation.property_closed_under_division k X.x).support
  have hs1 : X.K.support ⊆ s := Finset.subset_union_left
  have pfaffian_as_determinant_of_submatrix : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_prime_factors_iff L (eval_ratio_nonzero X) h)
  have e1 : {P | X.K P ≠ 0} = ↑X.K.support := by ext P; simp
  rw [e1, Set.ncard_coe_finset]
  have hc : (X.K.support.card : ℤ) ≤ ∑ P ∈ s, (max 0 (X.K P) + max 0 (-P.to_fin_conversion X.x)) := by
    calc (X.K.support.card : ℤ) = ∑ P ∈ X.K.support, (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ X.K.support, (max 0 (X.K P) + max 0 (-P.to_fin_conversion X.x)) :=
          Finset.sum_le_sum fun P hP => by
            have hK : X.K P ≠ 0 := Finsupp.mem_support_iff.mp hP
            have h2 := (frame_K_bound_by_valuation_x L X P).2
            by_cases h : X.K P < 0
            · have := h2 h; simp only [max_def]; split_ifs <;> omega
            · simp only [max_def]; split_ifs <;> omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs1 fun P _ _ => by
          simp only [max_def]; split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← integer_val_as_sum_neg_valuations L (eval_ratio_nonzero X) s pfaffian_as_determinant_of_submatrix] at hc
  have := frame_support_sum_bound L X s hs1 pfaffian_as_determinant_of_submatrix
  have hp : (0 : ℤ) ≤ element_degree_as_nat k X.x := by positivity
  zify; linarith

theorem degree_bound_on_radius (X : Frame k K) (w : ℕ) :
    ∀ φ ∈ X.R w 0, element_degree_as_nat k φ ≤ w * (2 * genus_2 k K + 2 * element_degree_as_nat k X.x) := by
  intro φ hφ
  by_cases h0 : φ = 0
  · rw [h0, integer_valuation_zero_divisor_valuation_degree]; exact Nat.zero_le _
  have hφ' : φ ∈ bounded_element_submodule k ((w : ℤ) • X.K + 0) := hφ
  have hm : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.upper_tail_sup (-((w : ℤ) * X.K P)) φ := by
    intro P
    have := (L.valuation_ring_membership k K _ φ).mp hφ' P
    simpa using this
  let s := X.K.support ∪ (reduced_basis_valuation.property_closed_under_division k X.x).support ∪ (reduced_basis_valuation.property_closed_under_division k φ).support
  have hs1 : X.K.support ⊆ s := fun P h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have pfaffian_as_determinant_of_submatrix : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_prime_factors_iff L (eval_ratio_nonzero X) h))
  have h_unit_valuation_2 : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion φ ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_prime_factors_iff L h0 h)
  have hw : (0 : ℤ) ≤ w := by positivity
  have hK := frame_support_sum_bound L X s hs1 pfaffian_as_determinant_of_submatrix
  zify
  rw [integer_val_as_sum_neg_valuations L h0 s h_unit_valuation_2]
  calc ∑ P ∈ s, max 0 (-P.to_fin_conversion φ) ≤ ∑ P ∈ s, (w : ℤ) * max 0 (X.K P) :=
        Finset.sum_le_sum fun P _ => by
          rcases hm P with h | h
          · exact absurd h h0
          rcases le_total 0 (X.K P) with hk | hk
          · rw [max_eq_right hk]; exact max_le (mul_nonneg hw hk) (by linarith)
          · rw [max_eq_left hk, mul_zero]
            exact max_le le_rfl (by nlinarith [mul_nonneg hw (neg_nonneg.mpr hk)])
    _ = (w : ℤ) * ∑ P ∈ s, max 0 (X.K P) := by rw [Finset.mul_sum]
    _ ≤ (w : ℤ) * (2 * (genus_2 k K : ℤ) + 2 * element_degree_as_nat k X.x) :=
        mul_le_mul_of_nonneg_left (by linarith) hw

theorem degree_of_D_applied_bound (X : Frame k K) (f : K) :
    element_degree_as_nat k (X.D f) ≤ 2 * element_degree_as_nat k f + 2 * genus_2 k K + 2 * element_degree_as_nat k X.x := by
  by_cases hf : f = 0
  · rw [hf, map_zero, integer_valuation_zero_divisor_valuation_degree]; exact Nat.zero_le _
  by_cases hD : X.D f = 0
  · rw [hD, integer_valuation_zero_divisor_valuation_degree]; exact Nat.zero_le _
  let s := X.K.support ∪ (reduced_basis_valuation.property_closed_under_division k X.x).support ∪ (reduced_basis_valuation.property_closed_under_division k f).support ∪
    (reduced_basis_valuation.property_closed_under_division k (X.D f)).support
  have hs1 : X.K.support ⊆ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have pfaffian_as_determinant_of_submatrix : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (mem_prime_factors_iff L (eval_ratio_nonzero X) h)))
  have h_unit_valuation_2 : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_prime_factors_iff L hf h))
  have h_matroid_closure : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion (X.D f) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_prime_factors_iff L hD h)
  zify
  rw [integer_val_as_sum_neg_valuations L hD s h_matroid_closure]
  have h1 : ∑ P ∈ s, max 0 (-P.to_fin_conversion (X.D f)) ≤
      ∑ P ∈ s, (max 0 (X.K P) + 2 * max 0 (-P.to_fin_conversion f)) :=
    Finset.sum_le_sum fun P _ => frame_valuation_D_bound L X P hf hD
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← integer_val_as_sum_neg_valuations L hf s h_unit_valuation_2] at h1
  have := frame_support_sum_bound L X s hs1 pfaffian_as_determinant_of_submatrix
  linarith

end bounded_height_framework.algebraic_independence_bounding.valuation_bounds_and_frames
