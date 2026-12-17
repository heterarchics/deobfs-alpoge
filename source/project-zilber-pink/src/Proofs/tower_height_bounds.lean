import Proofs.sym_analytic_continuity
import Proofs.automorphism_specialization

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bound_and_fiber_analysis
open Filter Topology Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra.height_bounds_and_theta_series_approximation NumberField matrix_quadratic_form_bounds.number_theoretic_transfer.I
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym restrict_upper extend_action transcendence_flatness_framework bezout_coprime_data)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (covering_set_property shift_le_out bounded_rational_point matrix_to_complex rename_polynomial_with_factor int_to_complex_polynomial size_bound_class)
open matrix_quadratic_form_bounds.number_theoretic_transfer.R (sym_is_symm_inv)
variable {g r M m n : ℕ}

theorem dependent_on_Z {k κ : Type} [Field k] [NumberField k] [Fintype κ] {x : κ → k} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ ∀ φ : k →+* ℂ, ‖φ (x i)‖ ≤ Real.exp η) :
    Height.logHeight x ≤ Module.finrank ℚ k * η := by
  obtain rfl | x0 := eq_or_ne x 0
  · rw [Height.logHeight_zero]; positivity
  have : Nonempty κ := ⟨(Function.ne_iff.1 x0).choose⟩
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _),
    NumberField.mulHeight_eq x0, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have f := finprod_induction (f := fun v : FinitePlace k => ⨆ i, v (x i)) (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
    ⟨zero_le_one, le_rfl⟩ (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun v =>
    ⟨Real.iSup_nonneg fun i => apply_nonneg v _, ciSup_le fun i => by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one k v.maximalIdeal ⟨_, (h i).1⟩⟩
  have a : ∀ v : InfinitePlace k, 0 ≤ ⨆ i, v (x i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (a v) _) f.2).trans
    (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (a v) _) fun v _ => pow_le_pow_left₀ (a v) (ciSup_le fun i => ?_) _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact (h i).2 v.embedding

theorem is_pow_two_of_pow (X : ℕ) : (2 : ℝ) ^ X ≤ Real.exp X := by
  rw [← mul_one (X : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X

theorem mul_closed_in {a b c R : Type} [Fintype b] [SeminormedRing R] {A : Matrix a b R} {B : Matrix b c R} {x y : ℝ}
    (h : shift_le_out x A) (h' : shift_le_out y B) : shift_le_out (Fintype.card b * (x * y)) (A * B) := fun i j =>
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i l) (h' l j) (norm_nonneg _) ((norm_nonneg _).trans (h i l)))).trans_eq (nsmul_eq_mul _ _))

theorem tower_bound_base_case_at_one (R : Type) [NormedField R] : shift_le_out 1 (J (Fin g) R) := by
  rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite norm] <;> split_ifs <;> simp

theorem exists_bound_K_times_P (galois_division_valuation : complex_conjugation_axioms) : ∃ K : ℕ, ∀ (T : triplet_structure (g + r)) (c P : ℝ), bounded_element_condition c T → 1 ≤ P → shift_le_out P (cast_to_complex (delta_i T)) →
    (∀ i j, |(at_5 T i j).im| ≤ P) → shift_le_out (K * P) (to_onnf_abbrev T) := by
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (fin_g_coproduct g) = q := ⟨_, rfl⟩
  refine ⟨q ^ 3 + q ^ 2 + q + 4, fun T c P h poly_q h1 h2 => ?_⟩
  have v : shift_le_out 1 (abs_ev T) := h.2.2.1
  have w := mul_closed_in h1 v
  have x : shift_le_out (1 + Fintype.card (fin_g_coproduct g) * (P * 1)) (I • real_cast_bound_at_level (abs_ev T) - real_cast_bound_at_level (cast_to_complex (delta_i T) * abs_ev T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [real_cast_bound_at_level] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := mul_closed_in (A := _ᵀ) (fun i j => x j i) (tower_bound_base_case_at_one ℂ)
  have y := mul_closed_in (mul_closed_in (A := _ᵀ) (fun i j => w j i) (tower_bound_base_case_at_one ℝ)) v
  have y' := mul_closed_in (mul_closed_in (A := _ᵀ) (fun i j => v j i) (tower_bound_base_case_at_one ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left poly_q q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans poly_q)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans poly_q)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : neighborhood_structure r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(galois_division_valuation g r T h.1).2.2.1]
  intro i j
  rw [submodule_of_sub, fromBlocks_2, reindex_apply, submatrix_apply]
  generalize (g_inverse_lipschitz g r).symm i = a, (g_inverse_lipschitz g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem cond_preserves_structure {I : extended_configuration_data g r M m} {c₀ T T'} {s : Fin m → ℂ} (h : shift_le_x I c₀ T T' s) (j) : cond j T' T ∈ extended_siegel_domain g r ∧
    theta_series_lie_algebra.co M (cond j T' T) (none, c₀) ≠ 0 ∧ F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) (cond j T' T) = s ∘ cond j I.u' I.u :=
  j.rec ⟨h.1, h.2.2.1, funext fun c => (h.2.2.2.2.2 c).1.symm⟩
    ⟨h.2.1, h.2.2.2.1, funext fun c => (h.2.2.2.2.2 c).2.symm⟩

theorem arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (choice_q_H_pi_bound : symplectic_action_axiom) (analytic_zeta_polynomial_dependence_result : gaussian_sum_period_domain.form_preservation_diophantine) (integer_null_vector_existence_result : gaussian_sum_period_domain.dvr_uniformizer_order) (f2 : bilinear_form_shift_operator.zmod_two) (c1 : bilinear_form_shift_operator.zero_sum_existence) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms)
    (card_bound_2 : pair_product_compatibility_axioms) (bound_iterated : germ_valuation_axioms) {c 𝒯} (h_mu_property : good_function_structure_probabilistic_independence_bounds g M c 𝒯) (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (lc : bounded_degree_property_height_bounds_and_theta_series_approximation (g + g) M) :
    ∃ C e : ℕ, ∀ (I : extended_configuration_data g r M m) c₀ T T' (s : Fin m → ℂ) (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      shift_le_x I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) → C * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, spectral_gap_data (lie_subalgebra_construction ⊥ (combine_integrals T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : multiplicative_submultiplicative (g + r), fixes_low_vectors α ∧ shift_le_out P (to_onnf_abbrev (multiplicative_action_instance α.1 (cond j T' T))) := by
  obtain ⟨C1, H1⟩ := integer_null_vector_existence_result g M c 𝒯 h_mu_property.base h_mu_property.red.1
  obtain ⟨c1_upper_bound, h1⟩ := exists_nat_ge C1
  obtain ⟨main_rank_bound, H2⟩ := grow_function b h_mu_property.base.card
  obtain ⟨K, tensor_extension_with_matrix_compatibility⟩ := exists_bound_K_times_P (g := g) (r := r) galois_division_valuation
  obtain ⟨e, hermite_polynomial_family⟩ := lc (r + r)
  obtain ⟨π₁, π₂, hπ, -⟩ := (bound_iterated g r).2 g r M
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (coefficient_sum_type (g + g) (r + r) M × coefficient_sum_type (g + g) (r + r) M) = q := ⟨_, rfl⟩
  refine ⟨K * (c1_upper_bound + main_rank_bound + 1) + (2 * q + 2), e, fun I c₀ T T' s k _ D η P h zero_pos_def hη hs hP => ?_⟩
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have matrix_map_subtype : ∀ j c, theta_series_lie_algebra.co M (cond j T' T) c = theta_series_lie_algebra.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (cond_preserves_structure h j).2.2 c, F.proportional_entries_from, ← mul_assoc,
        div_mul_cancel₀ _ zero_pos_def, mul_div_cancel₀ _ (cond_preserves_structure h j).2.1]
  have n0 := fun j => div_ne_zero (cond_preserves_structure h j).2.1 zero_pos_def
  have A_succ2_E1 := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have mu_prime_at_base : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : coefficient_sum_type (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := bilinear_form_shift_operator.field_automorphism_extension_bilinear_form_shift_operator c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, shift_two⟩ := hermite_polynomial_family (combine_integrals T T') k (fun i => a i.1 / a i.2) ⟨((card_bound_2 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, theta_series_lie_algebra.co M (combine_integrals T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (matrix_map_subtype false _) (matrix_map_subtype true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [scaling_factor_existence, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (dependent_on_Z (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, shift_two.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (c1_upper_bound + main_rank_bound + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := cond_preserves_structure h j
    replace matrix_map_subtype := matrix_map_subtype j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 matrix_map_subtype n0
    have nu : ∀ c, rational_theta_series M (delta_i T₀) c = _ := fun c => (((bound_iterated g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (matrix_map_subtype _)
    obtain ⟨α, a1, a2⟩ := (ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c h_mu_property.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := action_preserves_structure choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed a1 t1
    obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := (analytic_zeta_polynomial_dependence_result g γ (delta_i T₀)).2 M c 𝒯 k h_mu_property.base h_mu_property.compatible_structure_canonical_family.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : height_bounds_and_theta_series_approximation.epsilon_M M ∈ k), fun c c' => by
      rw [growth_factor_growth_sequence_moments, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have bound_iterated := H1 _ k η (a3 ▸ a2.2.1) i_two_ge_one (inv_gamma_mul_eq_one η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have k_leq_R_bound := H2 T₀ t1 (theta_series_lie_algebra.co M T₀ · ≠ 0) E mu_prime_at_base ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [matrix_map_subtype c, matrix_map_subtype c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (matrix_map_subtype c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at bound_iterated
    have := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans mu_prime_at_base)
    have : 0 ≤ c1_upper_bound * E := by positivity
    have : 0 ≤ main_rank_bound * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (tensor_extension_with_matrix_compatibility _ c ((c1_upper_bound + main_rank_bound + 1) * E) a2 (by linarith) (fun i j => (bound_iterated i j).trans (by linarith))
      (fun i j => a_le_t_minus_invR_times_J_with_Q i j ▸ (k_leq_R_bound i j).trans (by linarith)) x y).trans (by linarith)⟩

section
variable {L : Type} [Field L] [CharZero L] {C X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L} {ξ : Fin m → L}
  {ev : integral_closure_with_rationals T →+* ℂ} {I : extended_configuration_data g r M m} {t : padic_matrix_convergence g r M}

theorem is_rat_theta_exponential_symmetry_3 [IsAlgClosed L] (p1 : linear_recurrence_and_polynomial_bounds.poly_q) (h3 : linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (monic_weighted_homogeneous_structure : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (φ : integral_closure_with_rationals T →+* ℂ) {W : ℝ}
    (hW : 0 ≤ W) (h : bounded_rational_point W (matrix_to_complex fun i => val φ (T i))) : ∃ (k : vector_field_and_frame_conditions) (D : ℂ), FiniteDimensional ℚ k ∧
      Module.finrank ℚ k ≤ X ^ m ∧ D ≠ 0 ∧ ∀ i, val φ (ξ i) ∈ k ∧ D * val φ (ξ i) ∈ k ∧ IsIntegral ℤ (D * val φ (ξ i)) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * val φ (ξ i))‖ ≤ Real.exp (X + 2 * (X * W)) := by
  obtain ⟨q, a, q0, q_bracket_bound, ha⟩ := h
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by rw [← (ha _).2]; simp [matrix_to_complex]
  have boolean_component_weight : ∀ i, val φ (N * ξ i) = N * val φ (ξ i) := fun i => by
    rw [linear_recurrence_and_polynomial_bounds.val_map_mul φ (natCast_mem _ N) (xi_i_in_T_span monic_weighted_homogeneous_structure i), linear_recurrence_and_polynomial_bounds.val_phi_nat_cast]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * val φ (ξ i))) ∧
      (minpoly ℚ ((q : ℂ) ^ X * (N * val φ (ξ i)))).natDegree ≤ X := fun i => by
    obtain ⟨P, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h3 _ L T monic_weighted_homogeneous_structure.basis _ (monic_weighted_homogeneous_structure.hs i).1
    have ackermann_bound_by_A := number_theoretic_transfer.R.eval2_ring_hom_compatibility φ (monic_weighted_homogeneous_structure.hs i).val_in_ring_of_int (P := P) (by
      rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
    simp only [hT, boolean_component_weight] at ackermann_bound_by_A
    have := torus_fourier_theta_series.scaled_root_integrality_and_degree_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a_le_t_minus_invR_times_J_with_Q _ _ (one_le_pow₀ one_le_two) (monic_weighted_homogeneous_structure.hs i) k)).1) _ ackermann_bound_by_A
    exact ⟨this.1, this.2.trans (a2 ▸ number_theoretic_transfer.R.norm_le_total_norm monic_weighted_homogeneous_structure i)⟩
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := torus_fourier_theta_series.finite_dimensional_field_containing_integral_elements _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast monic_weighted_homogeneous_structure.pos.ne')
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  refine ⟨k, _, matrix_right_inverse, by simpa using matrix_left_inverse, s0, fun i => ⟨?_, ?_⟩⟩
  · have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (unit_shift_lemma i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  rw [mul_assoc]
  refine ⟨unit_shift_lemma _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
  have e2_matrix_product : ∀ x ∈ integral_closure_with_rationals T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
    rw [linear_recurrence_and_polynomial_bounds.for_all_F_S _ hx, linear_recurrence_and_polynomial_bounds.for_all_F_S _ hx]; rfl
  have bound_iterated := (monic_weighted_homogeneous_structure.hs i).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
    rw [e2_matrix_product _ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
    exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
  rw [e2_matrix_product _ (monic_weighted_homogeneous_structure.hs _).val_in_ring_of_int, boolean_component_weight] at bound_iterated
  have k_leq_R_bound := is_pow_two_of_pow X
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
    Real.exp_add, Real.exp_nat_mul, mul_comm]
  exact mul_le_mul (bound_iterated.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

omit [CharZero L] in
theorem is_relation_preserved_under_ring_hom (h : Is I C X ξ t) (a1 : ∀ i, ξ i ∈ integral_closure_with_rationals T) (φ : integral_closure_with_rationals T →+* ℂ) : Is I C X (fun i => val φ (ξ i)) t := by
  lift ξ to Fin m → integral_closure_with_rationals T using a1
  have K : ∀ a b : integral_closure_with_rationals T, (a : L) = b → φ a = φ b := fun a b e => congrArg φ (Subtype.ext e)
  simp only [linear_recurrence_and_polynomial_bounds.val_finite_eq_eval]
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨q, h1, h2, h3, h4⟩ := h
    exact ⟨q, by simpa using K (ξ I.χ * ∏ c ∈ U, ξ (I.u c)) 1 (by push_cast; exact h1),
      by simpa using K (ξ I.χ' * ∏ c ∈ U, ξ (I.u' c)) 1 (by push_cast; exact h2), by simpa using K _ (_ - _) h3,
      fun c => by simpa using K (_ - _) (_ * _) (h4 c)⟩
  · obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, h1, h2, h3, h4, q⟩ := h
    exact ⟨q_bracket_bound, pm_identity, ev_negation_identity, K _ _ h1, fun c => K _ _ (h2 c), fun c hc => (K _ 0 (h3 c hc)).trans (map_zero φ), fun c hc =>
      ⟨(map_pow φ _ _).symm.trans ((K _ _ (by exact (h4 c hc).1)).trans ((map_mul φ _ _).trans
        (congrArg (· * _) (map_pow φ _ _)))), by simpa using K (ξ _ * ξ _) 1 (h4 c hc).2⟩, q⟩

theorem Z_satisfies_relation (D : data_bundle_almost_complex_lattice_automorphic I C t S X Z T ξ ev N) (J : MvPolynomial (Fin (n + 1)) ℤ) : ∃ A : ℝ, ∀ p ∈ number_theoretic_transfer.I.family_of_points T ξ,
    MvPolynomial.eval p.1 (int_to_complex_polynomial (rename_polynomial_with_factor J)) ≠ 0 → Is I C X p.2 t ∧ p.2 I.z ≠ 0 ∧ ∀ R, 1 ≤ R → ‖p.1‖ ≤ Real.exp R →
      (∀ i, ‖p.2 i‖ ≤ Real.exp (2 * X * R)) ∧
        (Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (int_to_complex_polynomial (rename_polynomial_with_factor J))‖ → |Real.log ‖p.2 I.z‖| ≤ A * R) := by
  obtain ⟨Y, hY⟩ := (eventually_for_mvpoly J).exists
  obtain ⟨Q, hQ, e⟩ := D.div
  have a1 := xi_i_in_T_span D.mod
  refine ⟨2 * X + X * (2 * X) + 2 * Y + 1, ?_⟩
  rintro ⟨_, s⟩ ⟨φ, rfl, h2⟩ h
  obtain rfl : s = _ := funext h2
  rw [eval_mul_X0_identity, map_mul, MvPolynomial.aeval_X, e, linear_recurrence_and_polynomial_bounds.val_map_mul φ (a1 _) (linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ a1 Q), linear_recurrence_and_polynomial_bounds.val_phi_aeval φ a1] at h ⊢
  have z := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  refine ⟨is_relation_preserved_under_ring_hom D.ty a1 φ, z, fun R hR hw => ?_⟩
  have k : ∀ {x y : ℝ} (a : ℕ), x ≤ 2 ^ a * Real.exp y ^ a → x ≤ Real.exp (a * R + a * y) := fun a h => h.trans (by
    rw [Real.exp_add, Real.exp_nat_mul _ a, Real.exp_nat_mul _ a]
    gcongr
    linarith [Real.add_one_le_exp R])
  have pair_relation_def := zero_le_one.trans hR
  have t1 : ∀ i, ‖val φ (T i)‖ ≤ Real.exp R := fun i => le_trans (by
    simpa [matrix_to_complex] using norm_le_pi_norm (matrix_to_complex fun i => val φ (T i)) (finSuccEquiv n i)) hw
  have t2 : ∀ i, ‖val φ (ξ i)‖ ≤ Real.exp (2 * X * R) := fun i =>
    (k X (norm_xi_bound D.mod φ (Real.one_le_exp pair_relation_def) t1 i)).trans_eq (by ring_nf)
  refine ⟨t2, fun h' => ?_⟩
  rw [norm_mul, norm_mul] at h'
  replace h' := h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (k X (hQ _ _ (Real.one_le_exp (by positivity)) t2))
    (norm_nonneg _)) (k Y (hY _ _ (Real.one_le_exp pair_relation_def) t1)) (norm_nonneg _) (by positivity))
  rw [← Real.exp_log (norm_pos_iff.2 z), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h'
  have := (Real.log_le_iff_le_exp (norm_pos_iff.2 z)).2 (t2 _)
  have : 0 ≤ X * R := by positivity
  have : 0 ≤ X * (X * R) := by positivity
  have : 0 ≤ Y * R := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

theorem exists_finite_monoid_separation (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : multiplicative_submultiplicative G →* R),
    ∀ γ, f γ = 1 → approx_mod_integer 32 γ.1 1 :=
  ⟨_, _, inferInstance, (torus_fourier_theta_series.t_pow_r_eq 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype, fun _ h =>
    torus_fourier_theta_series.zmod_matrix_equiv_iff.2 (h.trans (map_one _).symm)⟩

theorem lift_concat (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (c0 : good_uniformization_hypotheses.eigenvalue_bound_set) (ci : good_uniformization_hypotheses.analytic_inverse_function_theorem_symmetric_matrix_foundation_3) (c2 : good_uniformization_hypotheses.connected_component_subgroup) (double_poly_map : symplectic_embedding_axioms)
    (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (card_bound_2 : pair_product_compatibility_axioms) (bound_iterated : germ_valuation_axioms) {𝒯} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {R : Type} [Monoid R] [Fintype R]
    {f : multiplicative_submultiplicative (exists_renaming_subgroup g r) →* R} (hf : ∀ γ, f γ = 1 → approx_mod_integer 32 γ.1 1) {X a : ℕ} {I : extended_configuration_data g r M m} {c₀ h}
    {Q : bezout_coprime_data (Option (Fin n)) (Fin m)} {𝒟} (ev_negation_identity : Q.h = h ^ (a + 1)) (four_arg_typed_product : ∀ k, (Q.P k).natDegree ≤ X) (B : analytic_set_structure Q 𝒟)
    (hD : ∀ p ∈ 𝒟, MvPolynomial.eval p.1 h ≠ 0 → ∃ T T', shift_le_x I c₀ T T' p.2) {w s T T'} (h0 : (w, s) ∈ 𝒟)
    (h1 : MvPolynomial.eval w h ≠ 0) (h2 : shift_le_x I c₀ T T' s) : ∃ (𝒮 : Set (TM g r n m)) (Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r)))
      (ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)),
      good_uniformization_hypotheses.good_set_conditions h 𝒮 Γ ∧ IsConnected 𝒮 ∧ number_theoretic_transfer.finite_covering_number (X ^ m * Fintype.card R : ℕ) 𝒮 Γ ∧
      (∀ γ : Γ, γ.1.1 = map_finset_sum_matrix (ρ false γ).1 (ρ true γ).1 ∧ approx_mod_integer 4 γ.1.1 1 ∧ ∀ j, good_tuple_structure_polynomial_representation_and_determinant_solvers M (ρ j γ)) ∧
      (∀ p ∈ 𝒮, (p.1, p.2.2) ∈ 𝒟 ∧ sym p.2.1 = combine_integrals (coordinate_growth_bound false p.2.1) (coordinate_growth_bound true p.2.1) ∧
        shift_le_x I c₀ (coordinate_growth_bound false p.2.1) (coordinate_growth_bound true p.2.1) p.2.2) ∧
      ∃ p ∈ 𝒮, p.1 = w ∧ coordinate_growth_bound false p.2.1 = T ∧ coordinate_growth_bound true p.2.1 = T' ∧ p.2.2 = s := by
  obtain ⟨φ, f1, f2, l_fixes_vector_c⟩ := bound_two_a choice_q_H_pi_bound delta_eq_difference double_poly_map ad_J_is_idempotent_cubed card_bound_2 fun γ h => ((b.mem γ).1 h).1
  have on : ∀ {T T' s}, shift_le_x I c₀ T T' s → ∀ j, is_pull_family {v | sym v ∈ extended_siegel_domain g r} (fun v => theta_series_lie_algebra.co M (sym v)) (none, c₀)
      (restrict_upper (cond j T' T)) (s ∘ cond j I.u' I.u) := fun h j => by
    have := cond_preserves_structure h j
    rwa [← sym_is_symm_inv this.1.1] at this
  obtain ⟨c, tr⟩ := diophantine_union (teichm_ller_lift choice_q_H_pi_bound delta_eq_difference h_main_implication double_poly_map ad_J_is_idempotent_cubed bound_iterated b) c0 ci group_action_cocycle B ev_negation_identity bool_pair_to_sym_analytic (π := fun v j => restrict_upper (coordinate_growth_bound j v))
    (continuous_pi fun j => submatrix_sym_continuous _) (fun v => funext fun j => by rw [bool_pair_to_sym_projection delta_eq_difference, ((delta_eq_difference _).2.1 _).1]) φ l_fixes_vector_c
    (u := fun j => cond j I.u' I.u) fun p hp h j => (hD p hp h).elim fun _ h => h.elim fun _ h => ⟨_, on h j⟩
  have p0 : (w, matrix_update_algebra_hom fun j => restrict_upper (cond j T' T), s) ∈ extended_structure_polynomial_ring_hom_triangulation _ _ _ matrix_update_algebra_hom h 𝒟 fun j => cond j I.u' I.u :=
    ⟨h1, h0, _, rfl, on h2⟩
  obtain ⟨Γ, g1, g2, eta2_over_eta3_cubed⟩ := predicate_monotone_in_radius_v2 c2 group_action_cocycle c tr f (N := X ^ m) (fun w => (few_optimal_unfold Q four_arg_typed_product w).imp fun F h =>
      ⟨by simpa using h.1, fun q hq => h.2 (by rw [ev_negation_identity, map_pow]; exact pow_ne_zero _ hq.1) _ (B.root _ hq.2.1)⟩) p0
  obtain ⟨l, hl⟩ : ∃ l : Γ →* (Bool → star_preserves_lie_bracket g r M), ∀ γ, φ (l γ) = γ.1 :=
    ⟨(MonoidHom.ofInjective f1).symm.toMonoidHom.comp (Subgroup.inclusion (g1.trans inf_le_left)),
      fun γ => MonoidHom.apply_ofInjective_symm f1 ⟨γ.1, (g1 γ.2).1⟩⟩
  have e0 := bool_pair_to_sym_projection delta_eq_difference fun j => restrict_upper (cond j T' T)
  refine ⟨_, Γ, fun j => (star_preserves_lie_bracket g r M).subtype.comp ((Pi.evalMonoidHom _ j).comp l), g2,
    isConnected_connectedComponentIn_iff.2 p0, eta2_over_eta3_cubed, fun γ => ?_, fun p hp => ?_, _, mem_connectedComponentIn p0, rfl,
    (e0 false).trans (sym_is_symm_inv h2.1.1), (e0 true).trans (sym_is_symm_inv h2.2.1.1), rfl⟩
  · have e : γ.1.1 = map_finset_sum_matrix (l γ false).1.1 (l γ true).1.1 :=
      (congrArg Subtype.val (hl γ)).symm.trans (f2 _)
    have k : approx_mod_integer 32 γ.1.1 1 := hf _ (g1 γ.2).2
    have k' := coprime_components_of_pair ((congrArg (approx_mod_integer 32 · 1) e).mp k)
    exact ⟨e, torus_fourier_theta_series.congruent_mod_n.congruent_mod_divisor k (by norm_num), Bool.forall_bool.2 ⟨⟨(l γ false).2, k'.1⟩, (l γ true).2, k'.2⟩⟩
  · obtain ⟨a1, a2, v, e, o⟩ := connectedComponentIn_subset _ _ hp
    obtain ⟨_, _, a3⟩ := hD _ a2 a1
    simp only [e, bool_pair_to_sym_projection delta_eq_difference, bool_pair_to_sym_unfold delta_eq_difference, true_and]
    exact ⟨a2, Set.mem_setOf.1 (o false).1, Set.mem_setOf.1 (o true).1, (o false).2.1, (o true).2.1, a3.2.2.2.2.1, fun c =>
      ⟨(congrFun (o false).2.2 c).symm, (congrFun (o true).2.2 c).symm⟩⟩

theorem finite_cover_implies_main (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (c0 : good_uniformization_hypotheses.eigenvalue_bound_set) (ci : good_uniformization_hypotheses.analytic_inverse_function_theorem_symmetric_matrix_foundation_3) (c2 : good_uniformization_hypotheses.connected_component_subgroup) (p1 : linear_recurrence_and_polynomial_bounds.poly_q)
    (block_embed : linear_recurrence_and_polynomial_bounds.algebra_extension_step) (h3 : linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (dq : number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (re : number_theoretic_transfer.definable_lattice_transfer) (lt_def_2 : number_theoretic_transfer.definable_set_for_groups) (op : number_theoretic_transfer.embedding_continuity) (analytic_zeta_polynomial_dependence_result : gaussian_sum_period_domain.form_preservation_diophantine) (integer_null_vector_existence_result : gaussian_sum_period_domain.dvr_uniformizer_order)
    (f2 : bilinear_form_shift_operator.zmod_two) (c1 : bilinear_form_shift_operator.zero_sum_existence) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (card_bound_2 : pair_product_compatibility_axioms) (bound_iterated : germ_valuation_axioms) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability)
    (gc : galois_equivariance_prop) (cl : prop_canonical_bound) : main_existence_statement_height_bounds_and_theta_series_approximation_3 := fun g r M m n ⟨_, lv, lc⟩ => by
  obtain ⟨c', 𝒯, h_mu_property, hT⟩ := lv g (.inl rfl)
  have b := graded_alg_hom_iterated g r M c' 𝒯 h_mu_property
  obtain ⟨𝔭, -, hp⟩ := (transfer_integral_closure g r).2.1
  obtain ⟨C, C', C0, lo⟩ := congr_ae_exp (m := m) ad_J_is_idempotent_cubed bound_iterated b hT
  obtain ⟨main_rank_bound, iterated_power_tower_bounded_height_finiteness⟩ := both (m := m) b hT
  obtain ⟨ring_hom_commutes, e, ar⟩ := arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (m := m) choice_q_H_pi_bound analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result f2 c1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation card_bound_2 bound_iterated h_mu_property b lc
  obtain ⟨e', he⟩ := number_theoretic_transfer.R.polynomial_growth_bound_gauss_sum_identities m 0 ring_hom_commutes
  choose 𝓔 A_succ2_E1 E2 using exists_nonindep_polynomial dq (Y := extended_siegel_domain g r) (θ := theta_series_lie_algebra.co M) (ζ := height_bounds_and_theta_series_approximation.epsilon_M M)
    (O := fun x => (extended_siegel_domain g r).Nonempty ∧ bounded_prime_predicate 𝒯 x) (fun x ⟨⟨T, h⟩, o⟩ => (hp T h).2.1 ▸
      (cl g r M c' 𝒯 h_mu_property 𝔭 T (hp T h).1).2.2.2 x o) fun σ u p v => (gc g r M h_mu_property.compatible_structure_canonical_family.1 h_mu_property.p_adic_main_theorem σ (by
        rw [compatible_complex_real_algebra_structure.epsilon_M_exp_identity, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2
  obtain ⟨nat_matrix_to_real, R⟩ := re m
  obtain ⟨c, Eq⟩ := lt_def_2 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_for_mvpoly (MvPolynomial.X (none : Option (coefficient_sum_type g r M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_for_mvpoly f))
  obtain ⟨R', _, _, f, hf⟩ := exists_finite_monoid_separation (exists_renaming_subgroup g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * nat_matrix_to_real +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D approx_of_leq_R one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  have c0_prime_bound := D.two
  have monomial_to_poly : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := xi_i_in_T_span D.mod
  have h_loc_nested := approx_of_leq_R.2.2.2.2.1
  obtain ⟨one_le_y_x, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self c0_prime_bound).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : coefficient_sum_type g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (c0_prime_bound.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (monomial_to_poly (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds) _ (rank_preserved_under_injective_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le c0_prime_bound fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      norm_le_total_norm D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have witt_index_inr_inr_inr_inl : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) c0_prime_bound
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have h_mono_bound_4 := fun Y (h : X ^ (c + 1) ≤ Y) => ((integer_matrix_properties.X 0).mul pm_identity).mono (witt_index_inr_inr_inr_inl.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, fiber_norm_scaling⟩ := Z_satisfies_relation D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset⟩ := lift_concat choice_q_H_pi_bound delta_eq_difference group_action_cocycle h_main_implication c0 ci c2 double_poly_map ad_J_is_idempotent_cubed card_bound_2 bound_iterated b hf ev_negation_identity four_arg_typed_product (ext_galois_basis block_embed op D.mod
    (fun φ i => field_extension_rational_function_closure φ i _ (by simp [linear_recurrence_and_polynomial_bounds.val_map_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := h_mu_property.compatible_structure_canonical_family.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ one_le_y_x (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h_mu_property.compatible_structure_canonical_family.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, h_loc_nested,
          height_bounds_and_theta_series_approximation.epsilon_M, compatible_complex_real_algebra_structure.exp_power_rule, sub_eq_zero]
        convert torus_fourier_theta_series.exp_int_one 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, shift_two, -⟩ := fiber_norm_scaling p hp.2 h
      choose U u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← A_succ2_E1 _ _ (cond_preserves_structure approx_of_leq_R j).1 (cond_preserves_structure approx_of_leq_R j).2.1 f hf, (cond_preserves_structure approx_of_leq_R j).2.2, ← h_loc_nested]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [linear_recurrence_and_polynomial_bounds.val_phi_aeval φ a1, ← funext h2, linear_recurrence_and_polynomial_bounds.val_phi_zero, MvPolynomial.aeval_rename] at this
        rw [← this, ← h_loc_nested, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨⟨_, approx_of_leq_R.1⟩, by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, bound_g_by_beta_J, -⟩ := degree_threshold_bound n1 C0 shift_two (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (bound_g_by_beta_J _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (bound_g_by_beta_J _ hc).1⟩⟩
      exact ⟨U false, U true, u1 _, u1 _, double_submodule_via_product _, double_submodule_via_product _, hp.1.trans h_loc_nested, fun c =>
        ⟨(congrFun (triple_product_of_t_minus_one_is_zero false) c).symm, (congrFun (triple_product_of_t_minus_one_is_zero true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.eval_linear_map_equals_eval i).symm⟩ (fun h => q_bracket_bound (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (h_mono_bound_4 Z ((monomial_to_poly (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds)) ((eval_mul_X0_identity _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) approx_of_leq_R
  clear R one_le_y_x y2 A_succ2_E1 E2 hk Eq field_extension_rational_function_closure
  replace fiber_norm_scaling := fun p hp => fiber_norm_scaling _ (iterated_ack_right_bound p hp).1.2 (s1.mem p hp).1
  have complex_analytic_bound : ∀ j (v : upper_triangle_function (exists_renaming_subgroup g r)), cond j (coordinate_growth_bound true v) (coordinate_growth_bound false v) = coordinate_growth_bound j v := fun j v => j.rec rfl rfl
  have transition_matrix_e7_padic_matrix_and_dense_action := fun p hp j => complex_analytic_bound j _ ▸ cond_preserves_structure (iterated_ack_right_bound p hp).2.2 j
  have span_of_pair : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 c0_prime_bound
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨q_bracket_bound, ⟨size p1 (rank_preserved_under_injective_rename (h_mono_bound_4 _ le_rfl) _) (le_trans ?_ (monomial_to_poly (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(iterated_ack_right_bound p hp).2.1 ▸ ((card_bound_2 g r g r).1 _ _).1.2 ⟨(transition_matrix_e7_padic_matrix_and_dense_action p hp _).1, (transition_matrix_e7_padic_matrix_and_dense_action p hp _).1⟩, (iterated_ack_right_bound p hp).2.1⟩,
    fun γ => ⟨(existence_bound_nat_param γ).1, (existence_bound_nat_param γ).2.1, fun j => ((b.mem _).1 ((existence_bound_nat_param γ).2.2 j).1).1⟩, fun w => (cancellation_mod_three w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self c0_prime_bound).le).trans
        ((pow_add _ _ _).ge.trans (monomial_to_poly (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (transition_matrix_e7_padic_matrix_and_dense_action p hp j).1
      (fiber_norm_scaling p hp).1 (fiber_norm_scaling p hp).2.1 (one hR) ((fiber_norm_scaling p hp).2.2 R hR hw).1 (transition_matrix_e7_padic_matrix_and_dense_action p hp j).2.1 (transition_matrix_e7_padic_matrix_and_dense_action p hp j).2.2 ?_,
    ⟨main_rank_bound * (2 * X + X * A), fun p hp R hR hw hh j i i' => (iterated_power_tower_bounded_height_finiteness I C X t _ _ _ j _ _ (transition_matrix_e7_padic_matrix_and_dense_action p hp j).1 (fiber_norm_scaling p hp).1 C0
      (fiber_norm_scaling p hp).2.1 (one hR) ((fiber_norm_scaling p hp).2.2 R hR hw).1 (transition_matrix_e7_padic_matrix_and_dense_action p hp j).2.1 (transition_matrix_e7_padic_matrix_and_dense_action p hp j).2.2
      (((fiber_norm_scaling p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (existence_bound_nat_param γ).2.2 j, fun p hp => ⟨(iterated_ack_right_bound p hp).2.2, (iterated_ack_right_bound p hp).1.2⟩, pointwise_has_witness⟩, e6_weight_finset⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self c0_prime_bound).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self c0_prime_bound).le).trans ((pow_succ _ _).ge.trans
      (monomial_to_poly (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, g_inverse_lipschitz, eventually_property_c_at_top⟩ := iterated_ack_right_bound p hp
    obtain ⟨k, d, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := is_rat_theta_exponential_symmetry_3 p1 h3 D.mod φ hW (e1 ▸ h)
    have symplectic_block_embed := (pow_one X).ge.trans (monomial_to_poly (by omega))
    have ax_schining_main : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, minimum_exponential_sum_implies_zero_derivative⟩ := ar I c₀ _ _ _ k d _ _ eventually_property_c_at_top unit_shift_lemma (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ pair_four_eq_neg_2 i) (he X _ _ W c0_prime_bound symplectic_block_embed hW matrix_left_inverse).2
    simp only [complex_analytic_bound] at minimum_exponential_sum_implies_zero_derivative
    refine ⟨⟨N', g_inverse_lipschitz ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ ax_schining_main (by omega)))⟩, fun j =>
      (minimum_exponential_sum_implies_zero_derivative j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ ax_schining_main (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end theta_series_lie_algebra.height_bound_and_fiber_analysis
