import Proofs.theta_series_quadratic
import Proofs.modular_form_differentiability
import Proofs.gaussian_theta_decomposition
import Proofs.gaussian_sum_bounds
import Proofs.gaussian_weighted_polynomial
import Proofs.gaussian_theta_transforms_2

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.B
open bounded_height_framework.gaussian_theta_transformations Matrix Complex MvPolynomial matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.extended_scheme_height_properties (prod_pow_units alternating_bilinear_form_siegel_parabolic_covering tomatrix_inverse_data)

variable {g M : ℕ}

theorem theta_function_factorization_theta_series_quadratic_forms (τ : triplet_structure g) (x : fin_g_coproduct g → ℝ) (z : Fin g → ℂ) :
    witt_vector_iterated_verschiebung τ x z = ex (embed_inr_to_complex x ⬝ᵥ main_result_step_two x / 2) * shifted_lattice_sum 0 τ (fun j => -x (.inr j)) (main_result_step_two x + z) := by
  rw [witt_vector_iterated_verschiebung, shifted_lattice_sum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((n j : ℝ) + -x (.inr j) : ℝ) : ℂ)) = int_to_complex_vec n - embed_inr_to_complex x := by
    funext j; simp [int_to_complex_vec, embed_inr_to_complex, sub_eq_add_neg]
  rw [multiset_product_of_reals, Multiset.map_zero, Multiset.prod_zero, one_mul, gaussian_exponential_summand, hu, theta_summand_theta_series_quadratic_forms, ex, ex, ← exp_add]
  congr 1; ring

theorem theta_function_scaling [NeZero M] (τ : triplet_structure g) (c : separating_model_data g M) (z : Fin g → ℂ) :
    witt_vector_iterated_verschiebung τ (fun i => ((c i : ℕ) : ℝ) / M) z = alternating_bilinear_form_siegel_parabolic_covering c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (prod_pow_units c) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have e : (fun i => -(((c (.inr i) : ℕ) : ℝ) / M)) = fun i => (((prod_pow_units c).1 i : ℕ) : ℝ) / M +
      ((fun i => if (c (.inr i) : ℕ) = 0 then (0 : ℤ) else -1) i : ℤ) := by
    funext i
    show _ = (((-c (.inr i) : Fin M) : ℕ) : ℝ) / M + _
    rcases extended_scheme_height_properties.fin_neg_cases (c (.inr i)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr i) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr i)).2; omega
      have h' : (((-c (.inr i) : Fin M) : ℕ) : ℝ) + (c (.inr i) : ℕ) = M := by exact_mod_cast h
      simp only [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  rw [theta_function_factorization_theta_series_quadratic_forms, e, integer_shift_first_arg]
  congr 1
  · rw [alternating_bilinear_form_siegel_parabolic_covering]
    congr 1
    simp only [dotProduct, main_result_step_two, embed_inr_to_complex]
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · refine tsum_congr fun n => ?_
    have hb : main_result_step_two (fun i => ((c i : ℕ) : ℝ) / M) + z = fun j => z j + (((prod_pow_units c).2 j : ℕ) : ℂ) / M := by
      funext j
      show _ = z j + ((c (.inl j) : ℕ) : ℂ) / M
      simp [main_result_step_two, add_comm]
    rw [hb]
    simp [multiset_product_of_reals, gaussian_exponential_summand]

theorem transformed_theta_identity [NeZero M] {τ : triplet_structure g} (hτ : τ.IsSymm) (y : fin_g_coproduct g → ℝ) :
    tomatrix_inverse_data (box_sum_over_finite_set M τ y) = ex (-(embed_inr_to_complex y ⬝ᵥ shifted_complex_vec τ y) / 2) • theta_function_gaussian_theta_transformations_3 M τ (shifted_complex_vec τ y) := by
  ext c
  obtain ⟨i, rfl⟩ := prod_pow_units.surjective c
  refine mul_left_cancel₀ (extended_scheme_height_properties.frame_nonzero i) ?_
  rw [extended_scheme_height_properties.dft_inverse_scaling, box_sum_over_finite_set, lower_tail_eq_indicator_icio hτ, theta_function_scaling, mul_left_comm]; rfl

theorem theta_injective_and_smooth (hM : 0 < M) (h2 : 2 ∣ M) {τ : triplet_structure g} (hτ : symmetric_positive_definite_imag τ) : ContDiff ℂ 1 (theta_function_gaussian_theta_transformations_3 M τ) ∧
    ∀ (z : Fin g → ℂ) (s : ℂ) (v : Fin g → ℂ),
      s • theta_function_gaussian_theta_transformations_3 M τ z + fderiv ℂ (theta_function_gaussian_theta_transformations_3 M τ) z v = 0 → s = 0 ∧ v = 0 := by
  have hd := fun c => riemann_theta_function_differentiable g M τ c hτ
  refine ⟨?_, fun z s v boolean_component_weight => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := main_theorem_gaussian_theta_transformations_7 g M τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : upper_triangle_indices g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, tau_deformation_by_basis, theta_function_gaussian_theta_transformations_3] using this
  · have hl := Fintype.linearIndependent_iff.1 (bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities.theta_derivative_linear_independence_theta_function_gaussian_sum_identities g M τ z hM h2 hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← boolean_component_weight]
        congr 1
        ext c
        have e1 : fderiv ℂ (theta_function_gaussian_theta_transformations_3 M τ) z v c =
            fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] shift_pair g M → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩

theorem theta_map_image_characterization (hF : analytic_zariski_dense_extension) (hM : 0 < M) (h2 : 2 ∣ M) {τ : triplet_structure g} (hτ : symmetric_positive_definite_imag τ) (x : shift_pair g M → ℂ)
    (hx : x ≠ 0) (h : ∀ k (P : MvPolynomial (shift_pair g M) ℂ), P.IsHomogeneous k →
      (∀ z, eval (theta_function_gaussian_theta_transformations_3 M τ z) P = 0) → eval x P = 0) :
    ∃ (s : ℂ) (z : Fin g → ℂ), x = s • theta_function_gaussian_theta_transformations_3 M τ z := by
  classical
  obtain ⟨hs, h_pred_trace_3⟩ := theta_injective_and_smooth hM h2 hτ
  obtain ⟨k, hrel⟩ := extended_scheme_height_properties.homogeneous_poly_theta_linear_dependence g M hM
  replace hrel := hrel τ hτ
  have kernel_nonzero := fun z => theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities g M τ z hM h2 hτ
  have hper : ∀ z, ∃ y ∈ Set.Icc (0 : fin_g_coproduct g → ℝ) fun _ => 2 * M, ∃ κ : ℂ,
      theta_function_gaussian_theta_transformations_3 M τ z = κ • theta_function_gaussian_theta_transformations_3 M τ (shifted_complex_vec τ y) := by
    intro z
    obtain ⟨y, rfl⟩ := complexification_surjective hτ z
    have hM' : (0 : ℝ) < 2 * M := by positivity
    let l : fin_g_coproduct g → ℤ := fun i => ⌊y i / (2 * M)⌋
    refine ⟨fun i => y i - l i * (2 * M), ⟨fun i => Int.sub_floor_div_mul_nonneg _ hM',
      fun i => (Int.sub_floor_div_mul_lt _ hM').le⟩, ?_⟩
    have e : shifted_complex_vec τ y = shifted_complex_vec τ (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 (fun j => l (.inl j)) +
        (2 * M : ℂ) • τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 fun j => -l (.inr j) := by
      have e1 : main_result_step_two y = main_result_step_two (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 fun j => l (.inl j) := by
        funext j; simp [main_result_step_two, int_to_complex_embedding_gaussian_theta_transformations_2]; ring
      have e2 : embed_inr_to_complex y = embed_inr_to_complex (fun i => y i - l i * (2 * M)) - (2 * M : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 fun j => -l (.inr j) := by
        funext j; simp [embed_inr_to_complex, int_to_complex_embedding_gaussian_theta_transformations_2]; ring
      rw [shifted_complex_vec, shifted_complex_vec, e1, e2, mulVec_sub, mulVec_smul]; abel
    exact ⟨_, funext fun c => by
      rw [e, theta_function_gaussian_theta_transformations_3, extended_scheme_height_properties.theta_shift_quadratic_phase hM hτ.1, extended_scheme_height_properties.theta_shift_invariance_theta_modular_forms_and_root_of_unity hM hτ.1]; rfl⟩
  have coeff_complex_height_bound : Continuous (shifted_complex_vec τ) := by unfold shifted_complex_vec main_result_step_two embed_inr_to_complex; fun_prop
  generalize theta_function_gaussian_theta_transformations_3 M τ = φ at *
  have hd : Differentiable ℂ φ := hs.differentiable one_ne_zero
  have hcd : Differentiable ℂ (smooth_theta_and_homogeneous_polynomials.span_membership_set φ) := by unfold smooth_theta_and_homogeneous_polynomials.span_membership_set; fun_prop
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed (Set.range (smooth_theta_and_homogeneous_polynomials.span_membership_set φ)) := by
    haveI : CompactSpace (Set.Icc (0 : fin_g_coproduct g → ℝ) fun _ => 2 * M) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hc := hd.continuous
    have := isClosedMap_fst_of_compactSpace (X := shift_pair g M → ℂ)
      {p : (shift_pair g M → ℂ) × Set.Icc (0 : fin_g_coproduct g → ℝ) fun _ => 2 * M |
        ∀ a b, φ (shifted_complex_vec τ p.2) a * p.1 b = φ (shifted_complex_vec τ p.2) b * p.1 a}
      (by simp only [Set.setOf_forall]
          exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop))
    convert this using 1
    ext w
    constructor
    · rintro ⟨⟨s, z⟩, rfl⟩
      obtain ⟨y, hy, κ, e⟩ := hper z
      exact ⟨(_, ⟨y, hy⟩), fun a b => by simp only [smooth_theta_and_homogeneous_polynomials.span_membership_set, e, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩
    · rintro ⟨⟨w, y⟩, hp, rfl⟩
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (kernel_nonzero (shifted_complex_vec τ y))
      exact ⟨(_, _), (smooth_theta_and_homogeneous_polynomials.proportional_vectors_from_cross_product ha (hp a)).symm⟩
  have hmem : ∀ P, P ∈ vanishingIdeal ℂ (Set.range (smooth_theta_and_homogeneous_polynomials.span_membership_set φ)) ↔ ∀ q, eval (smooth_theta_and_homogeneous_polynomials.span_membership_set φ q) P = 0 := fun P =>
    ⟨fun h q => h _ ⟨q, rfl⟩, by rintro h _ ⟨q, rfl⟩; exact h q⟩
  generalize hP : vanishingIdeal ℂ (Set.range (smooth_theta_and_homogeneous_polynomials.span_membership_set φ)) = P at hmem
  haveI hprime : P.IsPrime := ⟨fun h1 => by simpa using (hmem 1).1 (h1 ▸ Submodule.mem_top) 0, fun {p q} hpq => by
    by_contra hc
    rw [not_or, hmem, hmem, not_forall, not_forall] at hc
    obtain ⟨w, hw⟩ := smooth_theta_and_homogeneous_polynomials.finite_product_nonvanishing Finset.univ (fun (b : Bool) w => eval (smooth_theta_and_homogeneous_polynomials.span_membership_set φ w) (cond b p q))
      (fun b => by
        have := (smooth_theta_and_homogeneous_polynomials.mv_poly_differentiable_smooth_theta_and_homogeneous_polynomials (cond b p q)).comp hcd
        exact this) (by rintro (_ | _); exacts [hc.2, hc.1])
    exact hw (by simpa using (hmem _).1 hpq w)⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hx
  obtain ⟨q, e⟩ := hF _ P (X c₀) (g + 1) _ hprime hP
    (fun q => by
      by_contra hc
      push Not at hc
      have hi : AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (q i) := by
        rw [algebraicIndependent_iff]
        intro R hR
        by_contra r_nonneg
        refine hc R r_nonneg (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
        rw [← comp_aeval] at hR
        exact hR
      haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
          (MvPolynomial (shift_pair g M) ℂ ⧸ P) := ⟨fun d => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P d
        refine isAlgebraic_algebraMap (⟨_, ?_⟩ : Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨f, (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ ℂ P)) f).symm⟩⟩
      haveI : FaithfulSMul ℂ (MvPolynomial (shift_pair g M) ℂ ⧸ P) :=
        (faithfulSMul_iff_algebraMap_injective _ _).2 hi.algebraMap_injective
      obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := ℂ)
        (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c))
      have hle : Cardinal.mk (Option (Option (Fin g))) ≤ Cardinal.mk t := by
        rw [hb.cardinalMk_eq_trdeg]
        exact le_trans (by simp) hi.cardinalMk_le_trdeg
      obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 hle
      choose j hj using fun o => ht (ι o).2
      obtain ⟨R, pair_relation_def, h_pair_result_2, weakly_in_subalgebra⟩ := hrel (LinearMap.funLeft ℂ ℂ j)
      refine pair_relation_def (algebraicIndependent_iff.1 (hb.1.comp ι ι.injective) R ?_)
      rw [show (Subtype.val ∘ ι) = fun o => Ideal.Quotient.mkₐ ℂ P (X (j o)) from funext fun o => (hj o).symm,
        ← comp_aeval]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ((hmem _).2 fun w => ?_)
      have := smooth_theta_and_homogeneous_polynomials.eval_homogeneous_smul_smooth_theta_and_homogeneous_polynomials h_pair_result_2 w.1 (LinearMap.funLeft ℂ ℂ j (φ w.2))
      rw [weakly_in_subalgebra, mul_zero] at this
      rw [← this]
      change eval (smooth_theta_and_homogeneous_polynomials.span_membership_set φ w) (aeval (fun o => X (j o)) R) = _
      rw [show aeval (fun o => X (j o)) R = rename j R from DFunLike.congr_fun (rename_eq_aeval j).symm R,
        eval_rename]
      rfl)
    (fun w hw _ => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation.closure_subset hw)
    (by
      rintro _ ⟨q, rfl⟩ h0
      have hq : q.1 ≠ 0 := fun e => h0 (by simp [smooth_theta_and_homogeneous_polynomials.span_membership_set, e])
      let e : (Fin (g + 1) → ℂ) ≃L[ℂ] ℂ × (Fin g → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
      have h3 := (hasFDerivAt_fst (𝕜 := ℂ) (p := q)).smul ((hd q.2).hasFDerivAt.comp q hasFDerivAt_snd)
      have h4 : HasFDerivAt (fun w => q + e w) (e : (Fin (g + 1) → ℂ) →L[ℂ] ℂ × (Fin g → ℂ)) 0 :=
        e.hasFDerivAt.const_add q
      have h5 := HasFDerivAt.comp (g := smooth_theta_and_homogeneous_polynomials.span_membership_set φ) 0 (by rw [map_zero, add_zero]; exact h3) h4
      refine ⟨smooth_theta_and_homogeneous_polynomials.span_membership_set φ ∘ fun w => q + e w, 1, one_pos, by simp,
        (hcd.comp (e.differentiable.const_add q)).differentiableOn, ?_, fun w _ => ⟨_, rfl⟩⟩
      rw [h5.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v boolean_component_weight => ?_
      have hv' : (e v).1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • (e v).2) = 0 := by
        rw [map_smul, add_comm]
        simpa using boolean_component_weight
      obtain ⟨e1, e2⟩ := h_pred_trace_3 _ _ _ hv'
      exact e.map_eq_zero_iff.1 (Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)))
    x (fun p hp => by
      show eval x p = 0
      rw [← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun k _ => h k _ (homogeneousComponent_isHomogeneous k p) fun z =>
        extended_scheme_height_properties.homogeneous_component_vanishes_on_scaled_eval_theta_modular_forms_and_root_of_unity p _ (fun s => by simpa only [smooth_theta_and_homogeneous_polynomials.span_membership_set] using (hmem p).1 hp (s, z)) k)
    (by simpa using hc₀)
  exact ⟨q.1, q.2, e.symm⟩

theorem combine_hypotheses (hF : analytic_zariski_dense_extension) : pushout_property := by
  intro g M hM h2 τ hτ
  haveI : NeZero M := ⟨hM.ne'⟩
  have e := transformed_theta_identity (M := M) hτ.1
  refine ⟨fun y h0 => ?_, fun y y' ⟨s, hs, twisted_eval_hom⟩ => ?_, fun y η s hd => ?_, fun x hx h => ?_⟩
  · have := e y
    rw [h0, map_zero] at this
    exact theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities g M τ _ hM h2 hτ ((smul_eq_zero.1 this.symm).resolve_left (complex_exp_ne_zero_torus_fourier_theta_series _))
  · have h1 := congrArg tomatrix_inverse_data twisted_eval_hom
    rw [map_smul, e, e, ← eq_inv_smul_iff₀ (complex_exp_ne_zero_torus_fourier_theta_series _), smul_smul, smul_smul] at h1
    obtain ⟨p, q, h3⟩ := trivial_congruence_lattice_implication theta_function_gaussian_sum_identities.two_congruence_implies_lattice_membership_holds_theta_function_gaussian_sum_identities
      theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities g M τ _ _ hM h2 hτ
      ⟨_, mul_ne_zero (mul_ne_zero (inv_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series _)) hs) (complex_exp_ne_zero_torus_fourier_theta_series _), h1⟩
    refine ⟨Sum.elim q (-p), eval_injective_bounded_families_cusp_forms hτ ?_⟩
    rw [h3, shifted_vec_additive]
    congr 1
    funext j
    simp [shifted_complex_vec, main_result_step_two, embed_inr_to_complex, shift_vector, mulVec, dotProduct, Finset.mul_sum, mul_add, add_comm, mul_left_comm]
  · obtain ⟨hs, h_pred_trace_3⟩ := theta_injective_and_smooth hM h2 hτ
    have d0 : HasDerivAt (fun t : ℂ => shifted_complex_vec τ y + t • shifted_complex_vec τ η) (shifted_complex_vec τ η) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (shifted_complex_vec τ η)).const_add (shifted_complex_vec τ y)
    have d1 := HasFDerivAt.comp_hasDerivAt (l := theta_function_gaussian_theta_transformations_3 M τ) (0 : ℂ)
      (by rw [zero_smul, add_zero]; exact (hs.differentiable one_ne_zero (shifted_complex_vec τ y)).hasFDerivAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => ex (-((embed_inr_to_complex y + t • embed_inr_to_complex η) ⬝ᵥ (shifted_complex_vec τ y + t • shifted_complex_vec τ η)) / 2)) 0 := by
      unfold ex dotProduct; fun_prop
    obtain ⟨κ, d3⟩ : ∃ κ, HasDerivAt (fun t : ℂ => ex (-((embed_inr_to_complex y + t • embed_inr_to_complex η) ⬝ᵥ (shifted_complex_vec τ y + t • shifted_complex_vec τ η)) / 2)) κ 0 :=
      ⟨_, d2.hasDerivAt⟩
    refine complexification_injective_kernel_trivial hτ ((smul_eq_zero.1 (h_pred_trace_3 (shifted_complex_vec τ y) (κ - s * ex (-(embed_inr_to_complex y ⬝ᵥ shifted_complex_vec τ y) / 2))
      (ex (-(embed_inr_to_complex y ⬝ᵥ shifted_complex_vec τ y) / 2) • shifted_complex_vec τ η) (funext fun c => ?_)).2).resolve_left (complex_exp_ne_zero_torus_fourier_theta_series _))
    obtain ⟨i, rfl⟩ := prod_pow_units.surjective c
    have D4_vec_mul_injective := ((d3.mul (hasDerivAt_pi.1 d1 (prod_pow_units i))).const_mul (alternating_bilinear_form_siegel_parabolic_covering i)).comp_ofReal (z := 0)
    have e1 : ∀ w, box_sum_over_finite_set M τ w i = alternating_bilinear_form_siegel_parabolic_covering i * (ex (-(embed_inr_to_complex w ⬝ᵥ shifted_complex_vec τ w) / 2) * theta_function_gaussian_theta_transformations_3 M τ (shifted_complex_vec τ w) (prod_pow_units i)) :=
      fun w => by rw [← extended_scheme_height_properties.dft_inverse_scaling (box_sum_over_finite_set M τ w), e]; rfl
    have complex_sum_bounded_by := hd i
    simp only [e1, embed_inr_additive, embed_inr_smul, shifted_vec_additive, complexification_smul] at complex_sum_bounded_by
    have derivation_six_is_zero := complex_sum_bounded_by.unique D4_vec_mul_injective
    simp only [Function.comp_apply, zero_smul, add_zero] at derivation_six_is_zero
    refine mul_left_cancel₀ (extended_scheme_height_properties.frame_nonzero i) ?_
    simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -derivation_six_is_zero
  · obtain ⟨s, z, h1⟩ := theta_map_image_characterization hF hM h2 hτ (tomatrix_inverse_data x) (fun h0 => hx (extended_scheme_height_properties.tow_map_injective (by rw [h0, map_zero])))
      fun k P hP boolean_component_weight => by
        obtain ⟨Q, hQ, modular_e4⟩ := smooth_theta_and_homogeneous_polynomials.is_homogeneous_poly_func_comp_linear hP (tomatrix_inverse_data (g := g) (M := M))
        refine (modular_e4 x).trans (h k Q hQ fun y => (modular_e4 _).symm.trans ?_)
        show eval (tomatrix_inverse_data (box_sum_over_finite_set M τ y)) P = 0
        rw [e, smooth_theta_and_homogeneous_polynomials.eval_homogeneous_smul_smooth_theta_and_homogeneous_polynomials hP, boolean_component_weight, mul_zero]
    obtain ⟨y, rfl⟩ := complexification_surjective hτ z
    have h3 : x = (s / ex (-(embed_inr_to_complex y ⬝ᵥ shifted_complex_vec τ y) / 2)) • box_sum_over_finite_set M τ y :=
      extended_scheme_height_properties.tow_map_injective (by rw [map_smul, e, smul_smul, div_mul_cancel₀ _ (complex_exp_ne_zero_torus_fourier_theta_series _), h1])
    exact ⟨y, _, fun h0 => hx (by rw [h3, h0, zero_smul]), h3⟩

end theta_series_lie_algebra.B
