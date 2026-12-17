import Proofs.empty_module_20
import Proofs.matrix_quadratic_forms_3
import Proofs.algebraic_height_bounds_2

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix bounded_height_framework_2.gaussian_theta_transformations multivariable_power_series_bounds Height Module

private theorem base_fibre_nonzero {g M : ℕ} (hM : M ≠ 0) (h₄ : 4 ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) :
    ∃ χ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, covering_condition_matrix_quadratic_forms_2 χ ∧ ∀ c, theta_series_zero_linear_term M Ω (χ c) ≠ 0 := by
  obtain ⟨χ, a, b⟩ := exists_character_nonvanishing_mod_M theta_quasi_periodicity_holds theta_nonvanishing_holds hM h₄ h
  exact ⟨χ, a, fun c => by
    rw [twisted_eval_symmetric_case h.1]
    exact mul_ne_zero (Complex.exp_ne_zero _) (b c)⟩

private theorem step_three {N M : ℕ} (hM : 0 < M) (h : 4 * (N + 1) ∣ M) : N ≤ M ∧ Even M ∧ 4 ∣ M :=
  ⟨by have := Nat.le_of_dvd hM h; omega, even_iff_two_dvd.2 (.trans ⟨2 * (N + 1), by ring⟩ h),
    (dvd_mul_right _ _).trans h⟩

private theorem imp_exists_swap (p : Prop) (q : ℕ → Prop) : (p → ∃ n, q n) ↔ ∃ n, p → q n := by
  by_cases h : p <;> simp [h]

private theorem dimension_formula_g_positive (g : ℕ) : 0 < dimension_formula_g g := by
  unfold dimension_formula_g
  omega

theorem uniform_height_bound_existence_proof : uniform_height_bound_existence_gaussian_theta_transformations_2 := by
  intro g _ ε hε
  obtain ⟨e, he, coroot_commutes_with_other_e⟩ : ∃ e : ℕ, 4 ^ g ≤ e ∧ (4 : ℝ) ^ g ≤ e * ε := by
    refine ⟨⌈4 ^ g / ε⌉₊ + 4 ^ g, Nat.le_add_left _ _, (div_le_iff₀ hε).1 ((Nat.le_ceil _).trans ?_)⟩
    exact_mod_cast Nat.le_add_right _ _
  have ht : 0 < Real.pi / (32 * (g + 1).factorial) := by positivity
  generalize hr : Real.pi / (32 * (g + 1).factorial) = t at ht
  obtain ⟨N, hN⟩ := main_existence_theorem_matrix_quadratic_forms_2 g (r := t / (e + 1)) (by positivity)
  refine ⟨4 * (N + 1), by omega, fun M hM hd => ?_⟩
  obtain ⟨l, h₂, h₄⟩ := step_three hM hd
  obtain ⟨S, _, X, decay, cubic_growth_dominance, s, n, -, hX⟩ := hN M l h₂
  have card : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) = 4 ^ g := by simp [← mul_pow]
  have := fun (χ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) => (imp_exists_swap _ _).1 fun h : covering_condition_matrix_quadratic_forms_2 χ =>
    X.log_height_bound_via_matrix (hr ▸ decay χ h) cubic_growth_dominance (e := e)
      (by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith)
      (by rw [card]; exact he.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos four_pos (dimension_formula_g_positive g))))
  choose C hC using this
  refine ⟨fun d => (Finset.univ.sup C : ℕ) * d, fun Ω sym_implies L L' _ _ _ _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩ => ?_⟩
  obtain ⟨χ, hχ, ne⟩ := base_fibre_nonzero hM.ne' h₄ sym_implies
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX Ω sym_implies
  have h := hC χ hχ L' i _ (w ^ 4) s ξ hξ κ (n * κ' ^ 4) (h₀.trans hy)
    (h₁.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) (h₀ ▸ ne)
  have m : (0 : ℝ) < finrank L L' := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by rw [← finrank_mul_finrank ℚ L L', Nat.cast_mul]
  have k : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := by
    have := number_field_discriminant_height_bounds.height_axiom_structure.log_height_ratio_invariant (algebraMap L L') y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  have c : (C χ : ℝ) ≤ (Finset.univ.sup C : ℕ) := Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ χ))
  have e₁ : (1 : ℝ) ≤ e := Nat.one_le_cast.2 (Nat.one_le_two_pow.trans ((Nat.pow_le_pow_left (by omega) g).trans he))
  rw [logHeight_pow, k, f, card] at h
  rw [normalized_log_height_gaussian_theta_transformations_3, div_add' _ _ _ m.ne', le_div_iff₀ m]
  push_cast at h
  have p := mul_nonneg m.le (logHeight_nonneg y)
  have q := mul_le_mul_of_nonneg_right coroot_commutes_with_other_e p
  have r := mul_le_mul_of_nonneg_right (c.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by linarith : (1 : ℝ) ≤ 4 * e))) (mul_pos d m).le
  have u := mul_nonneg (mul_pos (one_pos.trans_le e₁) hε).le p
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * e)
  linarith

theorem of_gaussian_theta_transformations_4 : uniform_frame_lifting_existence := by
  intro g _
  obtain ⟨N, hN⟩ := main_existence_theorem_matrix_quadratic_forms_2 g one_pos
  refine ⟨4 * (N + 1), by omega, fun M hM hd Ω sym_implies L _ _ i y ⟨κ, hy⟩ => ?_⟩
  obtain ⟨l, h₂, h₄⟩ := step_three hM hd
  obtain ⟨S, _, X, decay, -, s, n, hn, hX⟩ := hN M l h₂
  obtain ⟨χ, hχ, ne⟩ := base_fibre_nonzero hM.ne' h₄ sym_implies
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX Ω sym_implies
  have hκ : κ ≠ 0 := fun o => ne (0, 0) (by simp [hy, o])
  let _ := i.toAlgebra
  have alg (f) : IsIntegral L (extended_frame_determinant M Ω f / κ ^ dimension_formula_g g) := by
    have h := X.extension_is_algebraic (decay χ hχ) (by positivity) (Nat.mul_pos four_pos (dimension_formula_g_positive g)).ne' s hξ hκ
      (fun a => by
        rw [h₀, hy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hκ]
        exact (Algebra.IsAlgebraic.isAlgebraic (y a)).algHom i.toRatAlgHom) (h₀ ▸ ne) f
    rw [h₁, mul_comm 4, pow_mul, mul_div_assoc, ← div_pow] at h
    have := ((isAlgebraic_natCast (R := ℚ) n).inv.mul h)
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)] at this
    exact ((this.of_pow four_pos).tower_top L).isIntegral
  let E := IntermediateField.adjoin L (Set.range fun f => extended_frame_determinant M Ω f / κ ^ dimension_formula_g g)
  have : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun _ ⟨f, e⟩ => e ▸ alg f
  exact ⟨E, inferInstance, .of_module_finite L E, inferInstance, algebraMap E ℂ,
    fun f => ⟨_, IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩⟩, rfl, κ ^ dimension_formula_g g,
    funext fun f => (mul_div_cancel₀ _ (pow_ne_zero _ hκ)).symm⟩

end matrix_quadratic_forms_2
