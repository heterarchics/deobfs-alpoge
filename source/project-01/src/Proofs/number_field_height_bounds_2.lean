import Proofs.minkowski_diophantine_approx
import Proofs.house_function_bounds
import Proofs.log_height_subadditivity_2

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
open NumberField Module MvPolynomial bounded_height_framework_2.number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

private theorem eval_rename_two_vars {R : Type} [CommRing R] {r : ℕ} (z : index_type_algebraic_number_theory_minkowski r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : index_type_algebraic_number_theory_minkowski r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : index_type_algebraic_number_theory_minkowski r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem infinite_place_product_bound_diophantine_approximation_minkowski {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F) (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem log_bound_by_mean_log_abs_norm (hL : height_log_norm_formula) {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤ mean_log_abs_norm x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have nonvanishing_log_representation : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [nonvanishing_log_representation] at key
  nlinarith

theorem main_result_51 : ∀ (_ : minkowski_hypotheses) (_ : height_log_norm_formula) (_ : auxiliary_height_bound_existence_diophantine_approximation_minkowski) (_ : power_approximation_existence)
    (_ : infinite_place_height_bounds) (_ : infinite_place_house_bounds) (_ : house_and_place_bounds), existence_of_constrained_solution := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH h_deg hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, rank_subset_le, hensel_lift_result, hnorm, h_extra_bound, delta_bound_hypothesis, h_last_destructured⟩ :=
    hP F q G H a b hG hH h_deg hb hab hh
  set Y := eval ![x, y] (shifted_polynomial_algebraic_number_theory_minkowski j G) with h_y_def_4
  obtain ⟨β, ζ, s₀, h_obtain_result, hs₀, h_beta_zeta_exists, h_bound_29, h_beta_zeta⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, hu_bound_2, h_obtained_cond2, hlu, factorization_bound, cl_plus_aj_bound, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have psi_zero_eq : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have phi_bound : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) psi_zero_eq
  have h_w_def_3 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    infinite_place_product_bound_diophantine_approximation_minkowski x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, split_bound, split_exists⟩ := hS F β ζ s₀ (x ^ K * ψ) h_obtain_result phi_bound h_w_def_3
  obtain ⟨s', t', M, h_bezout, omega1_relation, w_bound, hlt', h_bound_13⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have h_height_bound_43 : diophantine_approximation_height_bounds.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ mean_log_abs_norm x :=
    log_bound_by_mean_log_abs_norm hL x hx0 _ fun w => (hw w).2
  have hlφ : mean_log_abs_norm (x ^ K * ψ) = K * mean_log_abs_norm x + mean_log_abs_norm ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) psi_zero_eq).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have log_house_subadditive : log_house (x ^ K * ψ) ≤ K * log_house x + log_house ψ := by
    linarith [(bounded_height_framework_2.F.integral_element_height_axioms_hold F (x ^ K) ψ).1, bounded_height_framework_2.F.log_height_power_subadditive bounded_height_framework_2.F.integral_element_height_axioms_hold x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      nonzero_iff_nonvanishing := hY
      ne := ⟨hs₀, hn₀, omega1_relation, hx0, phi_bound⟩
      coeff := h_last_destructured
      const := ⟨h_beta_zeta_exists, hu_bound_2, w_bound⟩
      value := h_extra_bound
      point := ⟨rank_subset_le, hensel_lift_result, h_height_bound_43⟩
      unit := ⟨h_bound_29, h_beta_zeta⟩
      modified_energy_functional := ?_
      house_bound_3 := ?_
      sizes := ⟨split_bound, (by linarith : log_house ρ' ≤ log_house β + 3 * minkowski_log_constant F), h_obtained_cond2, h_bound_13, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [constraint_system_algebraic_number_theory_minkowski, eval_rename_two_vars, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← h_y_def_4]
    · rw [← h_obtain_result]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr h_bezout
  · show K * mean_log_abs_norm x + ((1 - 2 / (r : ℝ)) * mean_log_abs_norm Y - valuation_sum_over_height_one_spectrum q G a b - minkowski_log_constant F) ≤
      mean_log_abs_norm (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show log_house (x ^ K * ψ) ≤ K * log_house x + mean_log_abs_norm Y + r ^ 4 * minkowski_log_constant F
    linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
