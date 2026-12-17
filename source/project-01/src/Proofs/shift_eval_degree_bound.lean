import Proofs.polynomial_divisibility_conditions

noncomputable section
namespace bounded_height_framework_2.D
open Polynomial

variable {K : Type} [Field K]

def shift_eval_ring_hom (a : ℕ) : K[X][X] →+* K[X][X] :=
  eval₂RingHom (mapRingHom C) (C X * X ^ a)

theorem shift_coeff_formula_root_height_bounds_3 (a : ℕ) (u : K[X][X]) (m i : ℕ) :
    ((shift_eval_ring_hom a u).coeff m).coeff i =
      if a * i ≤ m then (u.coeff i).coeff (m - a * i) else 0 := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i' c =>
    have h : shift_eval_ring_hom a (monomial i' c) = (c.map C * C (X ^ i')) * X ^ (a * i') := by
      rw [shift_eval_ring_hom, coe_eval₂RingHom, eval₂_monomial, coe_mapRingHom, mul_pow, ← C_pow, ← pow_mul]
      ring
    rw [h, coeff_mul_X_pow', coeff_monomial]
    by_cases hi : i = i'
    · subst hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all
    · have hi' : i' ≠ i := Ne.symm hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all

theorem shift_degree_bound_root_height_bounds_3 {a n : ℕ} {u : K[X][X]} (hu : weight_data a (n : ℤ) u) :
    (shift_eval_ring_hom a u).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  ext i
  rw [shift_coeff_formula_root_height_bounds_3, coeff_zero]
  split_ifs with h
  · by_cases hc : u.coeff i = 0
    · simp [hc]
    · apply coeff_eq_zero_of_natDegree_lt
      have h' : (u.coeff i).natDegree + a * i ≤ n := by exact_mod_cast hu i hc
      generalize a * i = w at h h'
      omega
  · rfl

theorem shift_degree_lower_bound {a i : ℕ} {u : K[X][X]} (hc : u.coeff i ≠ 0) :
    (u.coeff i).natDegree + a * i ≤ (shift_eval_ring_hom a u).natDegree ∧ shift_eval_ring_hom a u ≠ 0 := by
  have h1 : ((shift_eval_ring_hom a u).coeff ((u.coeff i).natDegree + a * i)).coeff i ≠ 0 := by
    rw [shift_coeff_formula_root_height_bounds_3]
    split_ifs with h
    · rw [Nat.add_sub_cancel]
      exact leadingCoeff_ne_zero.mpr hc
    · exact absurd (Nat.le_add_left _ _) h
  have h2 : (shift_eval_ring_hom a u).coeff ((u.coeff i).natDegree + a * i) ≠ 0 := fun h => h1 (by rw [h, coeff_zero])
  exact ⟨le_natDegree_of_ne_zero h2, fun h => h2 (by rw [h, coeff_zero])⟩

theorem valuation_factor_preservation_result : valuation_factor_preservation := by
  intro K _ a N G G₁ G₂ hG h₁ h₂ hN hw
  have homogeneous_poly_norm_bound_variety_ideal_tools := shift_degree_bound_root_height_bounds_3 hw
  have total_coeff_degree : N = G₁.natDegree + G₂.natDegree := by rw [← hN, hG, h₁.natDegree_mul h₂]
  have l₁ := shift_degree_lower_bound (a := a) (i := G₁.natDegree) (u := G₁)
    (by rw [h₁.coeff_natDegree]; exact one_ne_zero)
  have l₂ := shift_degree_lower_bound (a := a) (i := G₂.natDegree) (u := G₂)
    (by rw [h₂.coeff_natDegree]; exact one_ne_zero)
  have hmul : (shift_eval_ring_hom a G).natDegree =
      (shift_eval_ring_hom a G₁).natDegree + (shift_eval_ring_hom a G₂).natDegree := by
    rw [hG, map_mul, natDegree_mul l₁.2 l₂.2]
  have b₁ := l₁.1
  have b₂ := l₂.1
  simp only [h₁.coeff_natDegree, h₂.coeff_natDegree, natDegree_one, zero_add] at b₁ b₂
  rw [total_coeff_degree, mul_add] at homogeneous_poly_norm_bound_variety_ideal_tools
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := (shift_degree_lower_bound (a := a) hi).1
    have key : (G₁.coeff i).natDegree + a * i ≤ a * G₁.natDegree := by linarith
    exact_mod_cast key
  · have := (shift_degree_lower_bound (a := a) hi).1
    have key : (G₂.coeff i).natDegree + a * i ≤ a * G₂.natDegree := by linarith
    exact_mod_cast key

end bounded_height_framework_2.D
