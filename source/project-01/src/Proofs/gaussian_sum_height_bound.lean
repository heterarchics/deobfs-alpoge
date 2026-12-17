import Proofs.theta_weighted_homogeneity

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix Height

theorem logHeight_eq_of_absVal_eq {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem ex_mul_pow (n : ℤ) (t : ℂ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem gaussian_sum_decomposition_matrix_quadratic_forms_3 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} (h : symmetric_positive_definite_imaginary Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : extended_index_type_sieve_bilinear_intersection_axioms ν N) :
    ∃ (n : ℤ) (r : extended_index_type_sieve_bilinear_intersection_axioms ν M), evaluation_2 N Ω (main_result_degree_four M l) b = ex (1 / M ^ 2) ^ n * evaluate_quadratic_form M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, scaled_y0 b = (M : ℝ)⁻¹ • lattice_span u := ⟨(j : ℤ) • up b, by
    rw [eq_scaled_up, embed_int_smul, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := subgroup_map (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : extended_index_type_sieve_bilinear_intersection_axioms ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : main_result_degree_four M l + scaled_y0 b = scaled_y0 r + lattice_span q := by
    rw [main_result_degree_four, hu, ← smul_add, ← isogeny_addition_formula, hq, isogeny_addition_formula, embed_int_smul, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← eq_scaled_up]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (up r).2 - q.2 ⬝ᵥ (up r).1), r, ?_⟩
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, sqrt_eight_lambda_eta, e, gaussian_shift_identity_complex_exponential_fundamentals h, ← exp_int_one, ← ex_additive_law, ← mul_assoc, ← ex_additive_law, ← ex_mul_pow, evaluate_quadratic_form]
  congr 2
  rw [hu, eq_scaled_up r, main_result_degree_four, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, sym_of_embed_pair_formula, sym_of_embed_pair_formula]
  push_cast
  field_simp
  ring

theorem height_bounded_proportional_point_exists : height_bounded_proportional_point := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  choose n r hr using gaussian_sum_decomposition_matrix_quadratic_forms_3 z.symm_implies M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← ex_mul_pow, ex_periodic_mod_two (t := 0) 1 (by push_cast; field_simp; ring),
      ex_zero])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, infinite_place_coefficient_data, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (logHeight_eq_of_absVal_eq fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end matrix_quadratic_forms_2
