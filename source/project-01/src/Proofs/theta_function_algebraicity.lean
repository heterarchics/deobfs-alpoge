import Proofs.gaussian_sum_height_bound

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix

theorem algebraic_from_quartic_relation_matrix_quadratic_forms_2 {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a, c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem theta_fourier_decomposition (h : symmetric_positive_definite_imaginary Ω) : ∃ c : extended_index_type_sieve_bilinear_intersection_axioms ν 2 → ℂ,
    (∀ x, Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms ν 2) * relation_data_fast_growing_bounds_algebraic Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * evaluation_2 2 Ω x b) ∧
      ∀ b, c b * relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) = ∑ d : extended_index_type_sieve_bilinear_intersection_axioms ν 2,
        ex (-2 * sym (scaled_y0 b) (lattice_span (up d))) * (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 d) ^ 4) := by
  have c_prime_is_valid : structure_differentiable_at_zero Ω 1 fun x => relation_data_fast_growing_bounds_algebraic Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using four_gaussian_product_integral h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using theta_projection_eigenvalue (m := 2) h even_two c_prime_is_valid fun l => funext fun x => by
    rw [sqrt_eight_lambda_eta, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, gaussian_shift_identity_complex_exponential_fundamentals h, ← exp_int_one,
      ← ex_additive_law, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← ex_mul_pow, ← ex_additive_law,
      ex_periodic_mod_two (t := 0) (2 * (l.1 ⬝ᵥ l.2)), ex_zero, one_mul]
    rw [sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (theta_projection_sum_identity (m := 2) (F := fun x => relation_data_fast_growing_bounds_algebraic Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => theta_shift_identity_matrix_quadratic_forms_2 h x b ▸ congrFun (hc b) x))
  · simpa [P, S, sqrt_eight_lambda_eta, sym_zero_right, ex_zero, eq_scaled_up] using (congrFun (hc b) 0).symm

theorem algebraicity_of_theta_ratios (h : symmetric_positive_definite_imaginary Ω) {κ : ℂ} (infinite_place_coefficient_data : κ ≠ 0) (alg : ∀ d : extended_index_type_sieve_bilinear_intersection_axioms ν 2, IsAlgebraic ℚ (relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 d) / κ))
    (odd : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms ν 2, relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) = 0 → ∀ x, evaluation_2 2 Ω (-x) b = -evaluation_2 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : extended_index_type_sieve_bilinear_intersection_axioms ν M) : IsAlgebraic ℚ (evaluate_quadratic_form M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := theta_fourier_decomposition h
  have card : (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) / κ ^ 4 / (relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) / κ) / ((2 * Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms ν 2) : ℕ) : ℂ)
  have complex_cancel_product_inverse : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * ex (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by simpa using ex_sym_is_algebraic (is_rat_theta_exponential_symmetry_3 b) (is_rat_theta_exponential_symmetry_2 (up d)) (-2))
        (IsAlgebraic.mul (by simpa using ex_rational_is_algebraic ((up d).1 ⬝ᵥ (up d).2 : ℤ)) ((alg d).pow 4))
    · rw [← ex_mul_pow]
      simpa using ex_rational_is_algebraic (n * (1 / M ^ (2 : ℕ)))
  refine algebraic_from_quartic_relation_matrix_quadratic_forms_2 (α := extended_index_type_sieve_bilinear_intersection_axioms ν 2 ⊕ extended_index_type_sieve_bilinear_intersection_axioms ν 2) (y := fun r => evaluate_quadratic_form M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using gaussian_sum_decomposition_matrix_quadratic_forms_3 h M₀ hM ((2 : ℤ) • up r)
  choose n₂ r₂ h₂ using gaussian_sum_decomposition_matrix_quadratic_forms_3 h M₀ hM ((-2 : ℤ) • up r)
  rw [main_result_degree_four, embed_int_smul, smul_comm, ← eq_scaled_up] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • scaled_y0 r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • scaled_y0 r))
  rw [smul_neg, gaussian_even_symmetry] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * ex (1 / M ^ 2) ^ n₁ b) fun b => c' b * ex (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => complex_cancel_product_inverse b _) fun b => complex_cancel_product_inverse b _, ?_⟩
  have e : (evaluate_quadratic_form M Ω r / κ) ^ 4 = (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms ν 2) * relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 r) ^ 4 + Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms ν 2) * relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms ν 2))) := by
    rw [evaluate_quadratic_form]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem holds_for_positive_t [Finite ν] {τ : ℂ} (h : 0 < τ.im) : symmetric_positive_definite_imaginary (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem diagonal_theta_product_formula {τ : ℂ} (h : 0 < τ.im) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : V ν, relation_data_fast_growing_bounds_algebraic (diagonal fun _ => τ) a =
    c * ∏ i, relation_data_fast_growing_bounds_algebraic (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := holds_for_positive_t (ν := Unit) h
  have h₂ := holds_for_positive_t (ν := ν) h
  let T : ν → V ν →ₗ[ℝ] V Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, sym (T i a) (T i b) = sym a b := fun a b => by simp [T, sym, dotProduct]
  obtain ⟨c, hc⟩ := h₂.unique_2 (structure_differentiable_at_zero.prod_2 h₂ (k := 1) (fun _ => h₁) (fun _ => h₁.c_prime_is_valid) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by ext; simp [T, affine_transform, cast_to_complex, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (lattice_span l) = lattice_span (fun _ => l.1 i, fun _ => l.2 i) := fun i => rfl
      simp only [sqrt_eight_lambda_eta, map_add, e, gaussian_shift_identity_complex_exponential_fundamentals h₁, ← exp_int_one, ← ex_additive_law, Finset.prod_mul_distrib, ← complex_exp_finset_sum,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (lattice_span l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.nonzero_complex_exponential_fundamentals
  have c₀ : c ≠ 0 := left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end matrix_quadratic_forms_2
