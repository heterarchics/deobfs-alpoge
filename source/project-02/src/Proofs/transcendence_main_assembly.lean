import Proofs.bounded_height_approximation
import Proofs.diophantine_approx_main
import Proofs.place_height_bound

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3.sieve_data_structure_sieve_approximation_bounds_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial algebraic_independence_bounding
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

theorem main_theorem_assembly_integrability_main_assembly (hPL : main_hypotheses_bundle_main_approximation_theorem) (h_norm_bound_4 : nonarchimedean_density_approximation) (hIM : diophantine_approximation_bound_diophantine_approximation_main_8) (h_hypothesis_2 : has_basis_decomposition) (h_extra_25 : place_height_bound)
    (h_extra_22 : linear_independence_determinant) : extension_matrix_bound := by
  obtain ⟨c₁, t₁, h_extra_25⟩ := h_extra_25
  obtain ⟨c₂, t₂, hIM⟩ := hIM
  refine ⟨fun p => p.2.2.2.1 * (p.2.1 + 1) * Real.log p.2.1.factorial + p.2.2.2.1 * Real.log (2 *
    max (c₂ (p.1, p.2.1, p.2.2.1, mk_positive_real (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)))) 1) + p.2.2.2.2.val, ?_,
    fun N₀ N w r ε hε hN hw => ?_⟩
  · have h : admissible_growth fun p : ℕ × ℕ × ℕ × ℕ × positive_real => mk_positive_real (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)) :=
      admissible_growth.bounded_ratio_of_bounded_functions (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
    refine admissible_growth.real_add (admissible_growth.real_add (admissible_growth.real_mul (by fun_prop) (admissible_growth.log_of_nat_bounded (by fun_prop)))
      (admissible_growth.real_mul (by fun_prop) (admissible_growth.log_of_bounded (admissible_growth.real_mul (.const _) (admissible_growth.max_of_two (t₂.comp
        (admissible_growth.prod_mk_2 (by fun_prop) (admissible_growth.prod_mk_2 (by fun_prop) (admissible_growth.prod_mk_2 (by fun_prop) h)))) (.const _)))
        (admissible_growth.measurable_inv_of_ge_one _ fun p => one_le_mul_of_one_le_of_one_le one_le_two (le_max_right _ _))))) (by fun_prop)
  obtain ⟨bounded_functional_submodule, e₁, normalized_cross_term⟩ := h_extra_25 N₀
  have h_ih_result_3 : 0 < (r : ℝ) * max bounded_functional_submodule 0 + 1 := by positivity
  set δ : ℝ := ε / (r * max bounded_functional_submodule 0 + 1) with h_det_eq_8
  have hδ : 0 < δ := div_pos hε h_ih_result_3
  have h_mul_nonneg_3 : (r : ℝ) * δ * bounded_functional_submodule ≤ ε := by
    have h1 : (r : ℝ) * max bounded_functional_submodule 0 / (r * max bounded_functional_submodule 0 + 1) ≤ 1 := by
      rw [div_le_one h_ih_result_3]; linarith
    have h2 : (r : ℝ) * δ * max bounded_functional_submodule 0 = ε * ((r : ℝ) * max bounded_functional_submodule 0 / (r * max bounded_functional_submodule 0 + 1)) := by
      rw [h_det_eq_8]; ring
    have h3 : (r : ℝ) * δ * bounded_functional_submodule ≤ (r : ℝ) * δ * max bounded_functional_submodule 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    nlinarith
  obtain ⟨consistency_condition_masking_complexity_framework, e₂, h_key_result⟩ := hIM N₀ N w δ hδ
  set A' : ℝ := max consistency_condition_masking_complexity_framework 1 with hA'
  have one_le_a_prime : 1 ≤ A' := le_max_right _ _
  refine ⟨r * (N + 1) * Real.log N.factorial + r * Real.log (2 * A') + ε, by rw [hA', e₂, h_det_eq_8, e₁], ?_⟩
  clear e₁ e₂
  intro F K _ _ _ _ _ _ n C X s b f hP hli homogeneous_submodule_as_span
  have hmem : ∀ j, f j ∈ X.R w 0 := fun j => homogeneous_submodule_as_span ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨quotient_eval_jacobian_determinant, jac_det_field⟩ := h_extra_22 N₀ N w K X s b hP.branch hP.le hN hw r f hli hmem
  obtain ⟨quadratic_form_lattice_bounds, hZ2⟩ := h_hypothesis_2 F K n C (Finset.univ.image f)
  refine ⟨quotient_eval_jacobian_determinant ∪ quadratic_form_lattice_bounds ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ hFE morphism_evaluation_at_points T
  have hb : ∀ i, is_rational_over E (b i) := fun i => morphism_evaluation_at_points _ (by simp)
  choose b' hb' using hb
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  obtain ⟨morphism_eval_point, hγ⟩ := jac_det_field E (fun a ha => morphism_evaluation_at_points a (by simp [ha]))
  choose h_gamma_nonneg h_diag_bound using hγ
  have log_height_rational_bound := hZ2 E (fun a ha => morphism_evaluation_at_points a (by simp [ha]))
  have hs : s ≤ N₀ := by have := hP.le; omega
  have hinj : Function.Injective b' := fun i j h => hP.branch.inj (by simp only [h])
  obtain ⟨rr, total_rank_sum, h_size_bound_9, hsum⟩ := normalized_cross_term E s hs b' hinj
  have h_approx_bound_16 : 0 ≤ ht fun i => up (b' i) :=
    (hPL.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have h_rank_sum : ∀ v, 1 ≤ total_rank_sum v / rr v := fun v => by
    have h0 := (h_size_bound_9 v).2.1
    rw [le_div_iff₀ h0]; linarith [(h_size_bound_9 v).1]
  have hX1 : ∀ v, 1 ≤ A' * (total_rank_sum v / rr v) ^ δ := fun v => by
    have := Real.one_le_rpow (h_rank_sum v) hδ.le
    nlinarith
  set M : InfinitePlace E → ℕ := fun v => ⌈A' * (total_rank_sum v / rr v) ^ δ⌉₊ with matrix_def_proof
  have hM1 : ∀ v, A' * (total_rank_sum v / rr v) ^ δ ≤ M v := fun v => Nat.le_ceil _
  have hM2 : ∀ v, (M v : ℝ) ≤ 2 * A' * (total_rank_sum v / rr v) ^ δ := fun v => by
    have := Nat.ceil_lt_add_one (show 0 ≤ A' * (total_rank_sum v / rr v) ^ δ by linarith [hX1 v])
    have h' : (M v : ℝ) = (⌈A' * (total_rank_sum v / rr v) ^ δ⌉₊ : ℝ) := rfl
    linarith [hX1 v]
  have m_pos_x : ∀ v, (0 : ℝ) < M v := fun v => by linarith [hX1 v, hM1 v]
  have h_log_nonneg_4 : ∀ v, Real.log (M v) ≤ Real.log (2 * A') + δ * Real.log (total_rank_sum v / rr v) :=
    fun v => by
    have h1 := Real.log_le_log (m_pos_x v) (hM2 v)
    have hp : 0 < total_rank_sum v / rr v := by linarith [h_rank_sum v]
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp] at h1
    exact h1
  have h_matrix_2 : ∀ (c : E) (g : Matrix (Fin r) (Fin r) E) i,
      ∑ j, up ((c • g) i j) • f j = up c • ∑ j, up (g i j) • f j := by
    intro c g i
    simp [Matrix.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
  have h_phi_in_field : ∀ (g : Matrix (Fin r) (Fin r) E) i, ∑ j, up (g i j) • f j ∈ X.R w 0 :=
    fun g i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
  have h_tendsto_6 : ∀ v : InfinitePlace E,
      v (h_gamma_nonneg v.1).det * sup_weighted_function_def (T.inf v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (h_diag_bound v.1 (T.inf v) (T.inf_eq v)).1
  have h_top_val_finite : ∀ v : FinitePlace E,
      v (h_gamma_nonneg v.1).det * sup_weighted_function_def (T.fin v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (h_diag_bound v.1 (T.fin v) (T.finite_homogeneous_polynomial_vanishing v)).1
  have submatrix_det_ne_zero : ∀ (v : InfinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have h_matrix_prop : ∀ (v : FinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have norm_bound_4 : ∀ v : InfinitePlace E, v (((M v : ℚ)⁻¹ : ℚ) : E) = (M v : ℝ)⁻¹ :=
    fun v => by
    rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀, ← v.norm_embedding_eq, map_natCast,
      Complex.norm_natCast]
  have h_log_factorial_bound : ((N.factorial : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_finrank_nonneg : ∀ v : FinitePlace E, 0 < v ((N.factorial : ℕ) : E) := fun v =>
    FinitePlace.pos_iff.2 h_log_factorial_bound
  obtain ⟨hsupp, H_product_rule⟩ := (hPL.plain E).2.2.2.2 N.factorial (Nat.factorial_ne_zero N)
  set q : InfinitePlace E → ℚ := fun v => ((M v : ℚ))⁻¹ with hq_def
  have zero_character_bounded_denominator : ∀ v, ((q v : ℚ) : E) ≠ 0 := fun v => by
    have : (M v : ℚ) ≠ 0 := by exact_mod_cast (m_pos_x v).ne'
    exact Rat.cast_ne_zero.2 (inv_ne_zero this)
  refine ⟨fun v => ((q v : ℚ) : E) • h_gamma_nonneg v.1,
    fun v => (((N.factorial : ℕ) : E) ^ (N + 1)) • h_gamma_nonneg v.1,
    ⟨fun j => log_height_rational_bound (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j)), ⟨hli, homogeneous_submodule_as_span⟩,
      ?_, ?_, ?_⟩, ?_⟩
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (zero_character_bounded_denominator v)) fun h => ?_
      have := h_tendsto_6 v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i σ hσ
      rw [h_matrix_2]
      have bound_monotone_exponent : up ((q v : ℚ) : E) = ((q v : ℚ) : dual_algebraic_closure_Q) := map_ratCast _ _
      rw [bound_monotone_exponent]
      set v' : AbsoluteValue dual_algebraic_closure_Q ℝ := (NormedField.toAbsoluteValue ℂ).comp σ.injective
        with hv'_def
      have hv' : ∀ a, v' a = ‖σ a‖ := fun a => by
        rw [hv'_def, AbsoluteValue.comp_apply, NormedField.toAbsoluteValue_apply]
      have h_v_up_eq_v : ∀ a : E, v' (up a) = v.1 a := fun a => by rw [hv']; exact hσ a
      obtain ⟨_, h_bound_56⟩ := h_diag_bound v.1 v' h_v_up_eq_v
      have h_sum_elim_eq_2 : (⇑v' : dual_algebraic_closure_Q → ℝ) = fun a => ‖σ a‖ := funext hv'
      rw [h_sum_elim_eq_2] at h_bound_56
      refine h_key_result K X s _ hP.branch hP.le hN hw σ (rr v) (total_rank_sum v) _ (h_phi_in_field _ i) (h_bound_56 i)
        ⟨(h_size_bound_9 v).2.1, fun i j hij => ?_⟩ (q v) ?_
      · show rr v ≤ ‖σ (up (b' i) - up (b' j))‖ ∧
          ‖σ (up (b' i) - up (b' j))‖ ≤ total_rank_sum v
        rw [← map_sub, hσ]; exact (h_size_bound_9 v).2.2 i j hij
      · have hqr : ((q v : ℚ) : ℝ) = (M v : ℝ)⁻¹ := by simp [hq_def]
        rw [hqr, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (m_pos_x v), mul_one]
        calc consistency_condition_masking_complexity_framework * (total_rank_sum v / rr v) ^ δ ≤ A' * (total_rank_sum v / rr v) ^ δ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg (by linarith [h_rank_sum v]) _)
          _ ≤ M v := hM1 v
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h_log_factorial_bound)) fun h => ?_
      have := h_top_val_finite v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i v' V h_v_up_eq_v hV
      obtain ⟨_, h_bound_56⟩ := h_diag_bound v.1 v' h_v_up_eq_v
      have hna : IsNonarchimedean v' := valuation_finite_place_aux.bounded_absolute_value_is_nonarchimedean_tensor_valuation_subring v' fun m => by
        have := h_v_up_eq_v (m : E)
        rw [show up (m : E) = (m : dual_algebraic_closure_Q) from map_natCast _ _] at this
        rw [this]
        exact valuation_finite_place_aux.finite_place_nat_le_one_valuation_finite_place_aux v m
      obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ :=
        h_norm_bound_4 N₀ N w K X s _ hP.branch hP.le hN hw v' hna _ (h_phi_in_field _ i) (h_bound_56 i) V hV
      refine ⟨_, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, X.x - algebraMap dual_algebraic_closure_Q K (up (b' i0)), ?_, ?_⟩
      · show C.is_fixed E _
        intro γ hγ
        rw [map_sub, valuation_finite_place_aux.valuation_base_change_le C hFE hP.rat γ hγ, C.aeval_intertwining, hγ]
      · have hD : X.D (X.x - algebraMap dual_algebraic_closure_Q K (up (b' i0))) = 1 := by
          rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
        have hu : X.x - algebraMap dual_algebraic_closure_Q K (up (b' i0)) ≠ 0 := fun h => by
          rw [h, map_zero] at hD
          exact zero_ne_one hD
        have hc : algebraMap dual_algebraic_closure_Q K (up (((N.factorial : ℕ) : E) ^ (N + 1))) =
            ((N.factorial : ℕ) : K) ^ (N + 1) := by simp [up]
        beta_reduce
        rw [h_matrix_2, hD, Algebra.smul_def, hc, div_pow, one_pow, mul_one_div, mul_div_assoc,
          div_self (pow_ne_zero _ hu), mul_one]
  ·
    refine (hsupp.union (morphism_eval_point T)).subset fun v frame_derivative_formula => ?_
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    have h_coeff_eq_15 : Real.log (v ((N.factorial : ℕ) : E)) = 0 := by
      by_contra kernel_nonzero; exact h1 kernel_nonzero
    have h2' : sup_weighted_function_def (T.fin v) X (fun i => up (b' i)) N w f = 1 := by simpa using h2
    have lift_seq_one := Real.eq_one_of_pos_of_log_eq_zero (h_finrank_nonneg v) h_coeff_eq_15
    have h3 := h_top_val_finite v
    rw [h2', mul_one] at h3
    apply frame_derivative_formula
    show v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_gamma_nonneg v.1).det = 1
    rw [h_matrix_prop, map_pow, lift_seq_one, h3]
    simp
  ·
    simp only [Ext.sum_phi, main_approximation_theorem.atom_2]
    have h_val_pos : ∀ v : InfinitePlace E, v ((q v : ℚ) : E) = (M v : ℝ)⁻¹ := fun v => by
      rw [hq_def]; exact norm_bound_4 v
    have hinf : ∀ v : InfinitePlace E,
        (v.mult : ℝ) * -Real.log (sup_weighted_function_def (T.inf v) X (fun i => up (b' i)) N w f)
          ≤ v.mult * Real.log (v ((((q v : ℚ) : E)) • h_gamma_nonneg v.1).det)
            + v.mult * r * (Real.log (2 * A') + δ * Real.log (total_rank_sum v / rr v)) := by
      intro v
      have moller_character_formula : v (h_gamma_nonneg v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (h_tendsto_6 v)
      have integral_valued_implies_bounded_denominator : v ((q v : ℚ) : E) ^ r ≠ 0 := by
        rw [h_val_pos]; exact pow_ne_zero _ (inv_ne_zero (m_pos_x v).ne')
      rw [valuation_finite_place_aux.log_inverse_of_unit _ _ (h_tendsto_6 v), submatrix_det_ne_zero, Real.log_mul integral_valued_implies_bounded_denominator moller_character_formula, Real.log_pow, h_val_pos,
        Real.log_inv]
      have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left (h_log_nonneg_4 v) (mul_nonneg hm hr)]
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
    rw [Finset.sum_add_distrib] at hI
    have hm : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    have exp_nilpotent_intertiner : ∑ v : InfinitePlace E,
        (v.mult : ℝ) * r * (Real.log (2 * A') + δ * Real.log (total_rank_sum v / rr v))
        = r * Real.log (2 * A') * ∑ v : InfinitePlace E, (v.mult : ℝ)
          + r * δ * ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (total_rank_sum v / rr v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have valuation_subring_cond_2 : ∀ v : FinitePlace E,
        Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_gamma_nonneg v.1).det)
          = -Real.log (sup_weighted_function_def (T.fin v) X (fun i => up (b' i)) N w f)
            + (r * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E)) := by
      intro v
      have moller_character_formula : v (h_gamma_nonneg v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (h_top_val_finite v)
      rw [h_matrix_prop, map_pow, ← pow_mul, Real.log_mul (pow_ne_zero _ (h_finrank_nonneg v).ne') moller_character_formula,
        Real.log_pow, valuation_finite_place_aux.log_inverse_of_unit _ _ (h_top_val_finite v)]
      push_cast; ring
    have ha : (Function.support fun v : FinitePlace E =>
        -Real.log (sup_weighted_function_def (T.fin v) X (fun i => up (b' i)) N w f)).Finite :=
      (morphism_eval_point T).subset fun v frame_derivative_formula => by
        rw [Function.mem_support] at frame_derivative_formula
        simp only [Set.mem_ofPred_eq]
        intro h
        exact frame_derivative_formula (by rw [h, Real.log_one, neg_zero])
    have hb2 : (Function.support fun v : FinitePlace E =>
        ((r : ℝ) * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E))).Finite :=
      hsupp.subset fun v frame_derivative_formula => by
        rw [Function.mem_support] at frame_derivative_formula ⊢
        intro h
        exact frame_derivative_formula (by rw [h, mul_zero])
    have hF :
        ∑ᶠ v : FinitePlace E, Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_gamma_nonneg v.1).det)
        = ∑ᶠ v : FinitePlace E, -Real.log (sup_weighted_function_def (T.fin v) X (fun i => up (b' i)) N w f)
          - (r * (N + 1)) * (finrank ℚ E * Real.log (N.factorial : ℕ)) := by
      rw [finsum_congr valuation_subring_cond_2, finsum_add_distrib ha hb2, ← mul_finsum, H_product_rule]
      ring
    have key : (r : ℝ) * δ * (finrank ℚ E * (bounded_functional_submodule * ((ht fun i => up (b' i)) + 1)))
        ≤ finrank ℚ E * (ε * ((ht fun i => up (b' i)) + 1)) := by
      have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
      have e1 : (r : ℝ) * δ * bounded_functional_submodule * ((ht fun i => up (b' i)) + 1)
          ≤ ε * ((ht fun i => up (b' i)) + 1) :=
        mul_le_mul_of_nonneg_right h_mul_nonneg_3 (by linarith)
      calc _ = (finrank ℚ E : ℝ) * ((r : ℝ) * δ * bounded_functional_submodule * ((ht fun i => up (b' i)) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hd
    have hsum' := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ r * δ by positivity)
    rw [exp_nilpotent_intertiner, hm] at hI
    linarith [hI, hF, key, hsum']

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3.sieve_data_structure_sieve_approximation_bounds_3

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.diophantine_approximation_main_3

theorem secondary_conclusion_transcendence_main_implications : implication_chain_j_transcendence_main_implications := fun g m =>
  sieve_data_structure_sieve_approximation_bounds_3.main_theorem_assembly_integrability_main_assembly g.place (nonarchimedean_valuation_bound_type_5 g.val g.valuation_main_theorems (lattice_reduction_main_result g.def_X g.val g.frame_extension.eq bounded_eval_degree_bound_result)) m lattice_reduction_implication_holds
    (sieve_data_structure_sieve_approximation_bounds_3.place_height_bound_from_main_hypotheses g.place) (argmin_valuation_identity g.def_X g.frame_extension.eq (reduction_valuation_ring_properties g.def_X g.val) main_result_valuation_matrix_supremum_identity)

end bounded_height_framework.algebraic_independence_bounding
