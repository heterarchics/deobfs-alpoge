import Proofs.matrix_entry_bounds_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.orthogonal_approximation_stability
open Matrix theta_series_lie_algebra theta_series_lie_algebra.lie_algebra_height_and_submodule theta_series_lie_algebra.matrix_entry_bounds_2 matrix_quadratic_form_bounds

theorem hypothesis_implication_opaque (choice_cp_log_q_bound : matrix_quadratic_form_bounds.analytic_coordinate_subalgebra) (hA : theta_series_lie_algebra.lie_algebra_height_and_submodule.matrix_lattice_approximation_existence) : theta_series_lie_algebra.lie_algebra_height_and_submodule.zero_sum_existence := by
  intro g r m
  obtain ⟨c, hc⟩ := hA (fin_g_coproduct g) (Fin r)
  refine ⟨(m * r + 3 + 2 + m) * c, fun τ hτ v ψ D X boolean_component_weight hψ hE hR => ?_⟩
  have hasFDeriv_re_of_hasDerivAt := fun b => linear_combination_real_formula ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (omega_is_good (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR hasFDeriv_re_of_hasDerivAt
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : fin_g_coproduct g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, q_bracket_bound, integer_matrix_one, beta_representation_prop, derivation_integrality, submonoid_of_integrality, non_integer_endomorphism_implies_property⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = matrix_entry_from_coefficients ψ D b i} (real_cast_bound_at_level v) (fun i j => (boolean_component_weight i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨bound_iterated, e, a, e0, e1, e2⟩ := hb
      have g_inverse_lipschitz : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (matrix_entry_bound_matrix_entry_bounds ψ D b i (fun p => by exact_mod_cast bound_iterated p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((matrix_entry_from_coefficients ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [matrix_entry_sum_eq_linear_combination, hasFDeriv_re_of_hasDerivAt, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [real_cast_bound_at_level, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (power_bound_from_linear _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, linear_combination_eval_matrix_entry_bounds ψ D b w i = 0 := fun w => (derivation_integrality w).trans
    ⟨fun h b hb i => (matrix_entry_sum_eq_linear_combination ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (matrix_entry_sum_eq_linear_combination ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, q_bracket_bound.trans hb, fun i j => (integer_matrix_one i j).trans (by exact_mod_cast hb), bound_matrix_monotone beta_representation_prop hb, fun a ha w hw => ?_,
    (non_integer_endomorphism_implies_property ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (choice_cp_log_q_bound g).2.2.2.1 (Set.range fun l => omega_is_good (ψ l))
    have h3 := (h1 a).1 (((choice_cp_log_q_bound g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -cast_to_complex τ * toR (omega_is_good (ψ l)) = toR (omega_is_good (ψ l)) * -cast_to_complex τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [linear_combination_left_mult ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := submonoid_of_integrality a ha
    have h2 : ∀ i j, (v + map_to_real_x (scale_integer_matrix q z)) i j = v i j + z i j / q := fun i j => by
      simp [map_to_real_x, scale_integer_matrix, div_eq_inv_mul]
    simp only [real_cast_bound_at_level, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, triangular_action_conditions, n, hn⟩ := common_denominator_for_rationals fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := common_denominator_for_rationals fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (hasFDeriv_re_of_hasDerivAt n i).symm.trans (linear_combination_rational_scaling ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, linear_combination_eval_matrix_entry_bounds ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [linear_combination_eval_matrix_entry_bounds]
      | add _ _ _ _ p p' => rw [linear_combination_additive, p, p', add_zero]
      | smul _ _ _ p => rw [linear_combination_smul, p, mul_zero]
    have h3 := h2 _ hs
    rw [linear_combination_smul, linear_combination_rational_scaling ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 triangular_action_conditions.ne') (Nat.cast_ne_zero.2 P0))

end theta_series_lie_algebra.orthogonal_approximation_stability
