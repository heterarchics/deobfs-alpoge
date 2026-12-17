import Proofs.schanuel_height_determinant

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open NumberField witt_vector_height_assembly.hensel_lift_transcendence

namespace eval_matrix_height_bound

theorem evaluation_linear_combination_evaluation_height_norm_bounds {d s : ℕ} (t : Fin d → ℚ) (C : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) (a : Fin s) :
    mv_polynomial_log_derivative t ((C * v) a) f = ∑ b, C a b * mv_polynomial_log_derivative t (v b) f := by
  simp only [mv_polynomial_log_derivative, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem bounded_evaluation_under_matrix_transform {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ}
    (h : evaluation_data_conditions d s e x₀ v x V)
    {C : Matrix (Fin s) (Fin s) ℚ} (hC : ∀ a l, |(C * V) a l / x l| ≤ 1) (a : Fin s)
    {f : MvPolynomial (Fin d) ℚ} (hf : f ∈ reversed_hasse_list
        (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) :
    |mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) ((C * v) a) f| ≤ 1 := by
  by_cases h0 : MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f = 0
  · simp [mv_polynomial_log_derivative, h0]
  obtain ⟨l, -, hl⟩ := h.2.2.2.2.2 f hf h0
  have hs : mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) ((C * v) a) f = (C * V) a l / x l := by
    rw [evaluation_linear_combination_evaluation_height_norm_bounds, Matrix.mul_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_div_assoc, hl b]
  rw [hs]
  exact hC a l

theorem log_min_bound {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : 1 ≤ A + B) :
    -Real.log A + max (-Real.log B) 0 ≤ -Real.log (min A B) + Real.log 2 := by
  rcases le_or_gt 1 B with hB1 | hB1
  · rw [max_eq_right (by linarith [Real.log_nonneg hB1])]
    have := Real.log_le_log (lt_min hA hB) (min_le_left A B)
    linarith [Real.log_pos one_lt_two]
  · have hmax : (2 : ℝ)⁻¹ ≤ max A B :=
      le_max_iff.2 (by by_contra hc; rw [not_or, not_le, not_le] at hc; linarith [hc.1, hc.2])
    have nonvanishing_log_representation : Real.log (min A B) + Real.log (max A B) = Real.log A + Real.log B := by
      rw [← Real.log_mul (lt_min hA hB).ne' (lt_max_of_lt_left hA).ne', min_mul_max,
        Real.log_mul hA.ne' hB.ne']
    have h2 : -Real.log 2 ≤ Real.log (max A B) := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) hmax
    rw [max_eq_left (by linarith [Real.log_neg hB hB1])]
    linarith

theorem valuation_max_bound_adic_absolute_value_2 {L : Type} [Field L] (τ : L →+* ℂ) {y : L} (h0 : y ≠ 0) (h1 : y ≠ 1) :
    number_field_height_closure.truncated_valuation_sum
        (fun z => -Real.log ‖τ z‖) y ≤ -Real.log (min ‖τ y‖ ‖τ (1 - y)‖) + Real.log 2 := by
  have hA : 0 < ‖τ y‖ := norm_pos_iff.2 ((map_ne_zero τ).2 h0)
  have hB : 0 < ‖τ (1 - y)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (sub_ne_zero.2 h1.symm))
  have hAB : 1 ≤ ‖τ y‖ + ‖τ (1 - y)‖ := by
    calc (1 : ℝ) = ‖τ y + τ (1 - y)‖ := by rw [← map_add]; simp
      _ ≤ _ := norm_add_le _ _
  have key := log_min_bound hA hB hAB
  have hy : max (-Real.log ‖τ y‖) 0 - max (-(-Real.log ‖τ y‖)) 0 = -Real.log ‖τ y‖ := by
    rw [neg_neg]
    rcases le_total 0 (Real.log ‖τ y‖) with h | h
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
  simp only [number_field_height_closure.truncated_valuation_sum]
  linarith

theorem norm_bound_via_height {F L ι : Type} [Field F] [NumberField F] [Field L] [NumberField L] {d s e : ℕ}
    {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} (hB : norm_and_recursive_inequality_bounds)
    (h : evaluation_data_conditions d s e x₀ v x V) {C : Matrix (Fin s) (Fin s) ℚ}
    (hC : ∀ a l, |(C * V) a l / x l| ≤ 1)
    (ψ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (a : Fin s) :
    ‖τ (ψ (hensel_lift_transcendence.ratio_mod_p x₀ ((C * v) a)))‖ ≤ (4 * d * 4 ^ d) ^ d * min ‖τ (ψ x₀)‖ ‖τ (ψ (1 - x₀))‖ :=
        by
  let φ : F →+* ℂ := τ.comp (ψ : F →+* L)
  have hφ : ∀ z, place φ z = ‖τ (ψ z)‖ := fun z => place_apply φ z
  obtain ⟨γ, hγ⟩ := h.2.2.2.2.1 (C a)
  have hu : (fun l => ∑ b, C a b * v b l) = (C * v) a := funext fun l => (Matrix.mul_apply ..).symm
  rw [hu] at hγ
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := (hB F (place φ) d x₀ ((C * v) a) γ h.1 h.2.1 h.2.2.1 hγ
    (Or.inr ⟨φ, fun z => place_apply φ z⟩) (fun f hf => by
      rw [place_apply, map_ratCast, Complex.norm_ratCast]
      exact_mod_cast bounded_evaluation_under_matrix_transform h hC a hf)).1
  have hfac : max 1 (place φ (d.factorial : F))⁻¹ = 1 := by
    rw [place_apply, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (by exact_mod_cast d.factorial_pos))
  rw [hfac, mul_one, hφ, hφ, hφ] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure

end eval_matrix_height_bound

open eval_matrix_height_bound in
theorem main_theorem_chain_4_assembly : eval_matrix_height_bound := by
  intro hM hB hD F L ι _ _ _ _ d s e x₀ v x V ψ τ C h det_bound_divisibility h_criterion hC
  have hx0 : ∀ a', τ (ψ a' x₀) ≠ 0 := fun a' => (map_ne_zero τ).2 ((map_ne_zero (ψ a')).2 h.2.1)
  have hx1 : ∀ a', τ (ψ a' (1 - x₀)) ≠ 0 := fun a' =>
    (map_ne_zero τ).2 ((map_ne_zero (ψ a')).2 (sub_ne_zero.2 (Ne.symm h.2.2.1)))
  set m : Fin s → ℝ := fun a' => min ‖τ (ψ a' x₀)‖ ‖τ (ψ a' (1 - x₀))‖ with hm
  have hm0 : ∀ a', 0 < m a' := fun a' => lt_min (norm_pos_iff.2 (hx0 a')) (norm_pos_iff.2 (hx1 a'))
  set K : ℝ := (4 * d * 4 ^ d) ^ d with hK
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hK, hd]
    · positivity
  have h_scalar_det_zero : τ (evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v)).det ≠ 0 := by
    rw [map_ne_zero, hM F L d s x₀ ψ C v]
    exact mul_ne_zero (by exact_mod_cast h_criterion) det_bound_divisibility
  have hd_applied := hD s (τ.mapMatrix (evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v))) K m hK0.le fun a a' => by
    simpa [evaluation_matrix_schanuel_height_assembly, hK, hm] using norm_bound_via_height hB h hC (ψ a') τ a
  rw [← RingHom.map_det] at hd_applied
  have hpos : 0 < ‖τ (evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v)).det‖ := norm_pos_iff.2 h_scalar_det_zero
  have nonvanishing_log_representation := Real.log_le_log hpos hd_applied
  rw [Real.log_mul (by positivity) (Finset.prod_pos fun a' _ => hm0 a').ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, hK, Real.log_pow,
    Real.log_prod fun a' _ => (hm0 a').ne'] at nonvanishing_log_representation
  have h_aeval_eq_submodule : ∑ a', number_field_height_closure.truncated_valuation_sum (fun y => -Real.log ‖τ y‖) (ψ a' x₀) ≤ ∑ a',
      (-Real.log (m a') + Real.log 2) :=
    Finset.sum_le_sum fun a' _ => by
      have := valuation_max_bound_adic_absolute_value_2 τ ((map_ne_zero (ψ a')).2 h.2.1)
          (fun h1 => h.2.2.1 ((map_eq_one_iff _ (ψ a').injective).1 h1))
      simpa [hm] using this
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h_aeval_eq_submodule
  have h2 : 0 ≤ (s : ℝ) * Real.log 2 := by positivity
  linarith

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
