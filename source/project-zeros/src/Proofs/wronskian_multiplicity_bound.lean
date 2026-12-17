module
public import Proofs.resultant_degree_bound_2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

variable {k : Type} [Field k]

theorem wronskian_sub_const_multiple (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_C_mul]
  ring

theorem wronskian_degree_bound_frobenius_polynomial_weights_3 {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * max_nat_degree f g := by
  have hf := natDegree_le_fst f g
  have hg := natDegree_le_snd f g
  rcases hf.lt_or_eq with hlt | heq
  · have := natDegree_wronskian_lt_add hW
    omega
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hW (wronskian_zero_left g)
  have hlc : f.coeff (max_nat_degree f g) ≠ 0 := by
    rw [← heq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr rational_in_zmultiples_implies_zero
  obtain ⟨c, hc⟩ : ∃ c, c * f.coeff (max_nat_degree f g) = g.coeff (max_nat_degree f g) := ⟨_, div_mul_cancel₀ _ hlc⟩
  have hh : (g - C c * f).natDegree ≤ max_nat_degree f g - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    obtain rfl | hn' : n = max_nat_degree f g ∨ max_nat_degree f g < n := by omega
    · rw [coeff_sub, coeff_C_mul, hc, sub_self]
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hn'),
        coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hW' : wronskian f (g - C c * f) ≠ 0 := by rwa [wronskian_sub_const_multiple]
  have := natDegree_wronskian_lt_add hW'
  rw [wronskian_sub_const_multiple] at this
  omega

theorem local_multiplicity_bound {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) ≤ boundary_weight_probabilistic_independence_bounds v (2 * max_nat_degree f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    rw [one_point_transform_at_infinity, degree_at_infinity, degree_at_infinity]
    have h1 := wronskian_degree_bound_frobenius_polynomial_weights_3 hW
    have h2 := natDegree_wronskian_lt_add hW
    have h3 := natDegree_le_snd f g
    omega
  | coe c =>
    rw [one_point_transform_at_finite, eq_root_multiplicity, eq_root_multiplicity]
    have hdvd := pow_rootMultiplicity_dvd (g - C c * f) c
    have hd : (X - C c) ^ (rootMultiplicity c (g - C c * f) - 1) ∣ wronskian f g := by
      rw [← wronskian_sub_const_multiple f g c, wronskian]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hdvd) _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hdvd) _)
    have := (le_rootMultiplicity_iff hW).mpr hd
    omega

theorem sum_local_multiplicity_bound {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) + 2 ≤ 2 * max_nat_degree f g + N.card := by
  have total_coeff_degree := wronskian_degree_bound_frobenius_polynomial_weights_3 hW
  have hsum := sum_le_degree hW (show (wronskian f g).natDegree ≤ 2 * max_nat_degree f g - 2 by omega) N
  have hle : ∑ v ∈ N, boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) ≤
      ∑ v ∈ N, (boundary_weight_probabilistic_independence_bounds v (2 * max_nat_degree f g - 2) (wronskian f g) + 1) :=
    Finset.sum_le_sum fun v _ => local_multiplicity_bound hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle
  omega

theorem degree_one_implies_g_eq_fX {f g : k[X]} (hD : max_nat_degree f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, boundary_weight_probabilistic_independence_bounds v 1 (linear_combination_at_point v f g) ≠ 0) : g = f * X := by
  have hf := natDegree_le_fst f g
  have hg := natDegree_le_snd f g
  rw [hD] at hf hg
  by_contra kernel_nonzero_2
  have hP : g - f * X ≠ 0 := sub_ne_zero.mpr kernel_nonzero_2
  have hfX : (f * X).natDegree ≤ f.natDegree + 1 :=
    natDegree_mul_le.trans (Nat.add_le_add_left natDegree_X_le _)
  have h_subset_span : ∀ n, g.natDegree ≤ n → f.natDegree + 1 ≤ n → (g - f * X).natDegree ≤ n :=
    fun n h1 h2 => (natDegree_sub_le _ _).trans (max_le h1 (hfX.trans h2))
  have key : ∀ v ∈ N, 1 ≤ boundary_weight_probabilistic_independence_bounds v 2 (g - f * X) := by
    intro v boolean_component_weight
    have hv' := hfix v boolean_component_weight
    induction v using OnePoint.rec with
    | infty =>
      rw [one_point_transform_at_infinity, degree_at_infinity] at hv'
      rw [degree_at_infinity]
      have := h_subset_span 1 (by omega) (by omega)
      omega
    | coe c =>
      rw [one_point_transform_at_finite, eq_root_multiplicity] at hv'
      rw [eq_root_multiplicity]
      have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hv')).2
      apply (rootMultiplicity_pos hP).mpr
      simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_X] at hr ⊢
      linear_combination hr
  have hsum := sum_le_degree hP (h_subset_span 2 (by omega) (by omega)) N
  have hcard := Finset.card_nsmul_le_sum N _ 1 key
  rw [smul_eq_mul, mul_one] at hcard
  omega

end entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights
