module

public import Proofs.projective_line_degree

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

variable {k : Type} [Field k]

theorem wronskian_invariant_under_scalar_shift (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring

theorem wronskian_degree_bound_frobenius_polynomial_weights_2 {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * max_nat_degree f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := natDegree_le_fst f g
  have hg := natDegree_le_snd f g
  by_cases hfg : f.natDegree = g.natDegree
  swap
  · omega
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun e => hW (by simp [e])
  have hg0 : g ≠ 0 := fun e => hW (by simp [e])
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 rational_in_zmultiples_implies_zero
  set c := g.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← wronskian_invariant_under_scalar_shift f g c] at hW ⊢
  have kernel_nonzero_3 : g - C c * f ≠ 0 := fun e => hW (by simp [e])
  have total_coeff_degree : (g - C c * f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree rational_in_zmultiples_implies_zero, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree kernel_nonzero_3 total_coeff_degree
  have h₂ := natDegree_wronskian_lt_add hW
  omega

theorem wronskian_local_degree_inequality {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    local_deficiency v (max_nat_degree f g) (linear_combination_at_point v f g) ≤ local_deficiency v (2 * max_nat_degree f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := natDegree_le_snd f g
    have hf := natDegree_le_fst f g
    simp only [degree_at_infinity, one_point_transform_at_infinity]
    omega
  | coe v =>
    simp only [degree_at_finite_is_root_multiplicity, one_point_transform_at_finite]
    set q := g - C v * f with hq
    set o := rootMultiplicity v q
    have h₁ : (X - C v) ^ o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂ : (X - C v) ^ (o - 1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃ : (X - C v) ^ (o - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄ : (X - C v) ^ (o - 1) ∣ wronskian f g := by
      rw [← wronskian_invariant_under_scalar_shift f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega

theorem wronskian_sum_local_degree_bound {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, local_deficiency v (max_nat_degree f g) (linear_combination_at_point v f g) + 2 ≤ 2 * max_nat_degree f g + N.card := by
  have total_coeff_degree := wronskian_degree_bound_frobenius_polynomial_weights_2 hW
  have h₁ := sum_root_multiplicities_le_degree hW (D := 2 * max_nat_degree f g - 2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_ : v ∈ N) => wronskian_local_degree_inequality hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega

theorem wronskian_degree_one_implies_g_eq_fX {f g : k[X]} (hD : max_nat_degree f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, local_deficiency v 1 (linear_combination_at_point v f g) ≠ 0) : g = f * X := by
  by_contra kernel_nonzero_3
  have hq : g - f * X ≠ 0 := sub_ne_zero.2 kernel_nonzero_3
  have hf := natDegree_le_fst f g
  have hg := natDegree_le_snd f g
  have total_coeff_degree : (g - f * X).natDegree ≤ max g.natDegree (f.natDegree + 1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := sum_root_multiplicities_le_degree hq (D := 2) (by omega) N
  have h₂ : ∀ v ∈ N, 1 ≤ local_deficiency v 2 (g - f * X) := by
    intro v boolean_component_weight
    have hv' := hfix v boolean_component_weight
    induction v using OnePoint.rec with
    | infty =>
      simp only [degree_at_infinity, one_point_transform_at_infinity] at hv' ⊢
      omega
    | coe v =>
      simp only [degree_at_finite_is_root_multiplicity, one_point_transform_at_finite] at hv' ⊢
      have bounded_integral_power_and_root : (g - C v * f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using bounded_integral_power_and_root
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega

end entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights
