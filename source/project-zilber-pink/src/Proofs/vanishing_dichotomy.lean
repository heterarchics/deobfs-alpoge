import Proofs.analytic_cover_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.F.vanishing_preservation_and_main_dichotomy

noncomputable section

open Filter Topology

theorem tendsto_nhds_within_of_eventually_mem {α E : Type} [TopologicalSpace α] [TopologicalSpace E] {g : α → E}
    {a : α} {x : E} {Z : Set E} (hc : ContinuousAt g a) (ha : g a = x)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ᶠ y in 𝓝 a, g y ∈ Z) : Tendsto g (𝓝 a) (𝓝[Z] x) := by
  subst ha
  exact tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, one_point_weighted_sum_probabilistic_independence_bounds⟩

theorem transitive_vanishing_preservation_and_main_dichotomy {N ℓ : ℕ} {S₁ S₂ S₃ : finite_set_sequence_pair N ℓ} (h₁ : good_decomposition_data_basis_existence_decomposition S₁ S₂) (h₂ : good_decomposition_data_basis_existence_decomposition S₂ S₃) :
    good_decomposition_data_basis_existence_decomposition S₁ S₃ := fun m => (h₁ m).trans (h₂ m)

theorem base_preserved_under {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : finite_set_sequence_pair N ℓ} (h : Base T S) (hs : good_decomposition_data_basis_existence_decomposition S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, holds_respects_refinement h hs⟩

theorem congruence_preservation_under_equiv {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : finite_set_sequence_pair N ℓ} {π : valid_params_probabilistic_independence_bounds ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ} (h : admissible_frame_data T S s π A P)
    (hs : good_decomposition_data_basis_existence_decomposition S' S) : admissible_frame_data T S' s π A P :=
  ⟨h.1, fun C => holds_respects_refinement (h.2.1 C) hs, fun j =>
    ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1, holds_respects_refinement (h.2.2 j).2.2.2 hs⟩⟩

theorem nonempty_configuration_exists {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T good_element_structure_graded_factorization_step atTop) {S : finite_set_sequence_pair N ℓ}
    (h : growth_param_conditions T S) : ∃ m, ∃ x, x ∈ S m := by
  obtain ⟨η, -, hb⟩ := h
  obtain ⟨m, hm, h1⟩ := (hb.and (hT.eventually_ge_atTop 1)).exists
  have h0 : (0 : ℝ) < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have hc : 0 < (S m).card := by exact_mod_cast (lt_of_lt_of_le h0 hm)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
  exact ⟨m, x, hx⟩

def trivial_parameters (ℓ : ℕ) : valid_params_probabilistic_independence_bounds ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ j => j.elim0
  κ := fun j => j.elim0
  c_is_nonzero := fun _ j => j.elim0
  tendsto_lambda_real_valued := tendsto_const_nhds

theorem vanishing_at_zero_vanishing_preservation_and_main_dichotomy {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair N ℓ) :
    flat_sequence T S 0 := by
  refine ⟨trivial_parameters ℓ, LinearEquiv.refl ℂ _, fun j => j.elim0, Nat.zero_le _, ?_, fun j => j.elim0⟩
  intro C
  filter_upwards [hT.eventually_ge_atTop 1] with m hm x _
  have h0 : (trivial_parameters ℓ).nonunit_iff_valuation_lt_one m x.2 = 0 := funext fun j => j.elim0
  rw [h0, norm_zero]
  exact Real.rpow_nonneg (by linarith) _

theorem zero_function_vanishing {N ℓ : ℕ} (h_cover_refinement : closure_under_scalar_mult_analytic_properties_cover_refinement) (h_constants_coords_2 : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (T : ℕ → ℝ) (hT : Tendsto T good_element_structure_graded_factorization_step atTop)
    (S : finite_set_sequence_pair N ℓ) : has_analytic_factorization T S (fun _ _ => (0 : ℂ)) := by
  have h := h_cover_refinement N ℓ T hT S (fun _ => 0) _ (h_constants_coords_2 N ℓ T hT S).1
  simpa using h

theorem finite_sum_preserves_T_S_bounded {N ℓ : ℕ} (h_weierstrass_curve : sum_closure_property_analytic_properties_cover_refinement) (h_cover_refinement : closure_under_scalar_mult_analytic_properties_cover_refinement) (h_constants_coords_2 : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (T : ℕ → ℝ)
    (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, has_analytic_factorization T S (g i)) :
    has_analytic_factorization T S (fun m x => ∑ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_function_vanishing h_cover_refinement h_constants_coords_2 T hT S
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := h_weierstrass_curve N ℓ T hT S _ _ h1 h2
    simpa [Finset.sum_insert hb] using h3

theorem product_preserves_vanishing {N ℓ : ℕ} (h_torsion_height_2 : main_theorem_chain_1_elliptic_curve_torsion_height_bounds) (h_constants_coords_2 : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (T : ℕ → ℝ)
    (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, has_analytic_factorization T S (g i)) :
    has_analytic_factorization T S (fun m x => ∏ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (h_constants_coords_2 N ℓ T hT S).1
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := h_torsion_height_2 N ℓ T hT S _ _ h1 h2
    simpa [Finset.prod_insert hb] using h3

theorem matrix_det_preserves_vanishing {N ℓ : ℕ} (h_weierstrass_curve : sum_closure_property_analytic_properties_cover_refinement) (h_torsion_height_2 : main_theorem_chain_1_elliptic_curve_torsion_height_bounds) (h_cover_refinement : closure_under_scalar_mult_analytic_properties_cover_refinement) (h_constants_coords_2 : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (T : ℕ → ℝ)
    (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair N ℓ) {n : Type} [Fintype n] [DecidableEq n]
    (algebraic_structure_data_centralizer_adjoin_approximation : n → n → ℕ → X N ℓ → ℂ) (hM : ∀ a b, has_analytic_factorization T S (algebraic_structure_data_centralizer_adjoin_approximation a b)) :
    has_analytic_factorization T S (fun m x => (Matrix.of fun a b => algebraic_structure_data_centralizer_adjoin_approximation a b m x).det) := by
  have key : (fun m x => (Matrix.of fun a b => algebraic_structure_data_centralizer_adjoin_approximation a b m x).det) =
      fun m x => ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        (fun (σ : Equiv.Perm n) (m : ℕ) (x : X N ℓ) =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ Finset.univ, algebraic_structure_data_centralizer_adjoin_approximation (σ i) i m x) σ m x := by
    funext m x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [key]
  refine finite_sum_preserves_T_S_bounded h_weierstrass_curve h_cover_refinement h_constants_coords_2 T hT S _ _ fun σ _ => ?_
  exact h_cover_refinement N ℓ T hT S (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) _
    (product_preserves_vanishing h_torsion_height_2 h_constants_coords_2 T hT S Finset.univ (fun i => algebraic_structure_data_centralizer_adjoin_approximation (σ i) i) fun i _ => hM _ _)

theorem additive_complex_linear_implies_analytic {ℓ : ℕ} (κ : Fin ℓ → ℂ) (mu_prime_at_base : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) mu_prime_at_base := by
  have h := (∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)).analyticAt mu_prime_at_base
  have e : (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) =
      ⇑(∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)) := by
    funext E
    rw [sum_apply]
    rfl
  rw [e]
  exact h

theorem composed_linear_analytic {ℓ : ℕ} (a : ℂ) (κ : Fin ℓ → ℂ) (mu_prime_at_base : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => a * exp_decay_factor (∑ i, κ i * E i)) mu_prime_at_base := by
  have he : AnalyticAt ℂ (fun E : Fin ℓ → ℂ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i, κ i * E i)) mu_prime_at_base :=
    (analyticAt_const.mul (additive_complex_linear_implies_analytic κ mu_prime_at_base)).cexp'
  exact analyticAt_const.mul he

theorem parameter_field_analytic {ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (mu_prime_at_base : Fin ℓ → ℂ) :
    AnalyticAt ℂ (π.nonunit_iff_valuation_lt_one m) mu_prime_at_base :=
  analyticAt_pi_iff.2 fun j => composed_linear_analytic (π.c m j) (fun i => ((π.κ j i : ℚ) : ℂ)) mu_prime_at_base

theorem arg_map_analytic {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (π.arg m) y := by
  have h1 : AnalyticAt ℂ (fun z : X N ℓ => π.nonunit_iff_valuation_lt_one m z.2) y :=
    (parameter_field_analytic π m y.2).comp analyticAt_snd
  have h2 : AnalyticAt ℂ (fun z : X N ℓ => (π.nonunit_iff_valuation_lt_one m z.2, z.1)) y := h1.prod analyticAt_fst
  exact (analyticAt_const (v := π.lam m)).prod h2

theorem continuous_at_from_analytic_components {N ℓ s : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) : ContinuousAt (jacobian_determinant_analytic_properties_cover_refinement π A P m) x := by
  have gauss_theta_witness : ∀ j, AnalyticAt ℂ (compose_polynomial_with_arg π P m j) x := fun j => (hP j).comp (arg_map_analytic π m x)
  have hc : ∀ j k : Fin s, ContinuousAt (fun z => fderiv ℂ (compose_polynomial_with_arg π P m j) z (lift_basis_vector A k)) x :=
    fun j k => (gauss_theta_witness j).fderiv.continuousAt.clm_apply continuousAt_const
  have differentiability_of_matrix_determinant : Continuous (fun B : Matrix (Fin s) (Fin s) ℂ => B.det) := continuous_id.matrix_det
  have hM : ContinuousAt
      (fun z => Matrix.of fun j k : Fin s => fderiv ℂ (compose_polynomial_with_arg π P m j) z (lift_basis_vector A k)) x := by
    exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => hc j k
  exact differentiability_of_matrix_determinant.continuousAt.comp hM


def isomorphism_data_affine_map_intertwining {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M r : ℕ}
    (L : Fin r → E →L[ℂ] ℂ) (Ψ : (Fin M → ℂ) → E) : (Fin M → ℂ) → (Fin r → ℂ) :=
  fun y => ContinuousLinearMap.pi L (Ψ y)

theorem local_structure_trichotomy {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (cone_element_from_finset : analytic_curve_selection) {M r : ℕ} (Z : Set E) (x : E) (Ψ : (Fin M → ℂ) → E)
    (hΨ : AnalyticAt ℂ Ψ 0) (has_fderiv_at : Ψ 0 = x) (hinj : Function.Injective (fderiv ℂ Ψ 0))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ᶠ y in 𝓝 0, Ψ y ∈ Z) (is_special_element_def : E → ℂ) (height_sum_bound_6 : ContinuousAt is_special_element_def x) (hJx : is_special_element_def x ≠ 0)
    (L : Fin r → E →L[ℂ] ℂ) (D : Fin r → Fin M → E → ℂ)
    (hD : ∀ c j, ∀ᶠ y in 𝓝 0,
      L c (fderiv ℂ Ψ y (Pi.single j 1)) * is_special_element_def (Ψ y) = D c j (Ψ y)) :
    (∃ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), q ≤ r ∧
        (Matrix.of fun a b => D (I a) (J b) x).det = 0 ∧
        ∃ᶠ z in 𝓝[Z] x, (Matrix.of fun a b => D (I a) (J b) z).det ≠ 0) ∨
    (∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧ deriv γ 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, γ u ∈ Z ∧ ∀ c, L c (γ u) = L c x) ∨
    (M ≤ r ∧ (r ≤ M → ∃ Θ : (Fin r → ℂ) → E, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ w in 𝓝 0, Θ w ∈ Z ∧ ∀ c, L c (Θ w) = L c x + w c)) := by
  classical
  have analytic_at_g : AnalyticAt ℂ (isomorphism_data_affine_map_intertwining L Ψ) 0 := ((ContinuousLinearMap.pi L).analyticAt _).comp hΨ
  have h_aeval_decompose : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), DifferentiableAt ℂ Ψ y :=
    hΨ.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hentry : ∀ y, DifferentiableAt ℂ Ψ y → ∀ v c,
      fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) y v c = L c (fderiv ℂ Ψ y v) := by
    intro y hy v c
    have h1 : HasFDerivAt (isomorphism_data_affine_map_intertwining L Ψ) ((ContinuousLinearMap.pi L).comp (fderiv ℂ Ψ y)) y :=
      (ContinuousLinearMap.pi L).hasFDerivAt.comp y hy.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have scaled_denominator_result : ∀ c, isomorphism_data_affine_map_intertwining L Ψ 0 c = L c x := fun c => by rw [← has_fderiv_at]; rfl
  have h_matrix_def : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), ∀ᶠ y in 𝓝 (0 : Fin M → ℂ),
      (Matrix.of fun a b => D (I a) (J b) (Ψ y)).det =
        is_special_element_def (Ψ y) ^ q *
          (Matrix.of fun a b => fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) y (Pi.single (J b) 1) (I a)).det := by
    intro q I J
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), ∀ a b,
        L (I a) (fderiv ℂ Ψ y (Pi.single (J b) 1)) * is_special_element_def (Ψ y) = D (I a) (J b) (Ψ y) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hD _ _
    filter_upwards [h1, h_aeval_decompose] with y hy h_directed
    have h2 : (Matrix.of fun a b => D (I a) (J b) (Ψ y)) =
        is_special_element_def (Ψ y) • (Matrix.of fun a b => fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) y (Pi.single (J b) 1) (I a)) := by
      ext a b
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, hentry y h_directed,
        ← hy a b, mul_comm]
    rw [h2, Matrix.det_smul, Fintype.card_fin]
  have hT : Tendsto Ψ (𝓝 0) (𝓝[Z] x) := tendsto_nhds_within_of_eventually_mem hΨ.continuousAt has_fderiv_at one_point_weighted_sum_probabilistic_independence_bounds
  have j_nonzero : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), is_special_element_def (Ψ y) ≠ 0 := by
    have hc : ContinuousAt (fun y => is_special_element_def (Ψ y)) 0 :=
      ContinuousAt.comp (g := is_special_element_def) (by rw [has_fderiv_at]; exact height_sum_bound_6) hΨ.continuousAt
    exact hc.tendsto.eventually_ne (by rw [has_fderiv_at]; exact hJx)
  by_cases hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) 0).toLinearMap) < M
  · by_cases exists_orthogonal_nilpotent_element : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M),
        (Matrix.of fun a b => fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) 0 (Pi.single (J b) 1) (I a)).det = 0 →
        ∀ᶠ y in 𝓝 0,
          (Matrix.of fun a b => fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) y (Pi.single (J b) 1) (I a)).det = 0
    · right; left
      obtain ⟨h_gamma_nonneg, h_card_gamma, h_diag_bound_2, ih_component, h_cone_elem⟩ := cone_element_from_finset M r (isomorphism_data_affine_map_intertwining L Ψ) analytic_at_g exists_orthogonal_nilpotent_element hrank
      have h_analytic_at_6 : AnalyticAt ℂ Ψ (h_gamma_nonneg 0) := by rw [h_diag_bound_2]; exact hΨ
      refine ⟨fun u => Ψ (h_gamma_nonneg u), h_analytic_at_6.comp h_card_gamma, by simp only [h_diag_bound_2, has_fderiv_at], ?_, ?_⟩
      · have hd : HasDerivAt (Ψ ∘ h_gamma_nonneg) (fderiv ℂ Ψ (h_gamma_nonneg 0) (deriv h_gamma_nonneg 0)) 0 :=
          HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) h_analytic_at_6.differentiableAt.hasFDerivAt
            h_card_gamma.differentiableAt.hasDerivAt
        show deriv (Ψ ∘ h_gamma_nonneg) 0 ≠ 0
        rw [hd.deriv, h_diag_bound_2]
        intro h0
        exact ih_component (hinj (h0.trans (map_zero _).symm))
      · have hγt : Tendsto h_gamma_nonneg (𝓝 0) (𝓝 0) := by
          have := h_card_gamma.continuousAt.tendsto
          rwa [h_diag_bound_2] at this
        filter_upwards [hγt.eventually one_point_weighted_sum_probabilistic_independence_bounds, h_cone_elem] with u hu1 hu2
        refine ⟨hu1, fun c => ?_⟩
        have h3 := congrFun hu2 c
        rw [scaled_denominator_result c] at h3
        exact h3
    · left
      push Not at exists_orthogonal_nilpotent_element
      obtain ⟨q, I, J, h0, hnot⟩ := exists_orthogonal_nilpotent_element
      have hq : q ≤ r := by
        by_contra hlt
        push Not at hlt
        obtain ⟨a, a', kernel_nonzero, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt I (by simpa using hlt)
        refine (Filter.not_eventually.2 hnot) (Filter.Eventually.of_forall fun y => ?_)
        refine Matrix.det_zero_of_row_eq kernel_nonzero ?_
        funext b
        simp only [Matrix.of_apply, heq]
      refine ⟨q, I, J, hq, ?_, ?_⟩
      · have h1 := (h_matrix_def q I J).self_of_nhds
        rw [has_fderiv_at] at h1
        rw [h1, h0, mul_zero]
      · refine Filter.not_eventually.1 fun homogeneous_form_eval_diophantine_approximation_main_2 => (Filter.not_eventually.2 hnot) ?_
        filter_upwards [hT.eventually homogeneous_form_eval_diophantine_approximation_main_2, h_matrix_def q I J, j_nonzero] with y h1 h2 h3
        rw [h2] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h3)
  · right; right
    push Not at hrank
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) 0).toLinearMap
    rw [Module.finrank_fin_fun] at hrn
    have existence_of_differentiable_determinant_function : LinearMap.ker (fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) 0).toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    have fderiv_injective_2 : Function.Injective (fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) 0).toLinearMap :=
      LinearMap.ker_eq_bot.1 existence_of_differentiable_determinant_function
    have hMr : M ≤ r := by
      have := LinearMap.finrank_le_finrank_of_injective fderiv_injective_2
      simpa using this
    refine ⟨hMr, fun hrM => ?_⟩
    have hfr : Module.finrank ℂ (Fin M → ℂ) = Module.finrank ℂ (Fin r → ℂ) := by
      simp only [Module.finrank_fin_fun]; omega
    have hsurj : Function.Surjective (fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) 0).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 fderiv_injective_2
    let f' : (Fin M → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) 0).toLinearMap
        ⟨fderiv_injective_2, hsurj⟩).toContinuousLinearEquiv
    have h_preimage_bound : (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) = fderiv ℂ (isomorphism_data_affine_map_intertwining L Ψ) 0 := by
      ext v : 1
      rfl
    have hGf : HasFDerivAt (isomorphism_data_affine_map_intertwining L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 := by
      rw [h_preimage_bound]; exact analytic_at_g.differentiableAt.hasFDerivAt
    have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (isomorphism_data_affine_map_intertwining L Ψ) 0 := analytic_at_g.contDiffAt
    have hn : (⊤ : WithTop ℕ∞) ≠ 0 := ne_of_gt (WithTop.coe_lt_top (0 : ℕ∞))
    have hstrict : HasStrictFDerivAt (isomorphism_data_affine_map_intertwining L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 :=
      hcd.hasStrictFDerivAt' hGf hn
    obtain ⟨φ, h_analytic_at_13, phi_bound, hright⟩ : ∃ φ : (Fin r → ℂ) → (Fin M → ℂ),
        AnalyticAt ℂ φ (isomorphism_data_affine_map_intertwining L Ψ 0) ∧ φ (isomorphism_data_affine_map_intertwining L Ψ 0) = 0 ∧
          ∀ᶠ w in 𝓝 (isomorphism_data_affine_map_intertwining L Ψ 0), isomorphism_data_affine_map_intertwining L Ψ (φ w) = w :=
      ⟨hcd.localInverse hGf hn, (hcd.to_localInverse hGf hn).analyticAt,
        hcd.localInverse_apply_image hGf hn, hstrict.eventually_right_inverse⟩
    refine ⟨fun w => Ψ (φ (isomorphism_data_affine_map_intertwining L Ψ 0 + w)), ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : Fin r → ℂ => isomorphism_data_affine_map_intertwining L Ψ 0 + w) 0 :=
        analyticAt_const.add analyticAt_id
      have h2 : AnalyticAt ℂ φ (isomorphism_data_affine_map_intertwining L Ψ 0 + 0) := by rw [add_zero]; exact h_analytic_at_13
      have h3 : AnalyticAt ℂ Ψ ((fun w => φ (isomorphism_data_affine_map_intertwining L Ψ 0 + w)) 0) := by
        show AnalyticAt ℂ Ψ (φ (isomorphism_data_affine_map_intertwining L Ψ 0 + 0))
        rw [add_zero, phi_bound]; exact hΨ
      exact AnalyticAt.comp (f := fun w => φ (isomorphism_data_affine_map_intertwining L Ψ 0 + w)) h3 (h2.comp h1)
    · show Ψ (φ (isomorphism_data_affine_map_intertwining L Ψ 0 + 0)) = x
      rw [add_zero, phi_bound, has_fderiv_at]
    · have main_hypothesis_bundle_instance : Tendsto (fun w : Fin r → ℂ => isomorphism_data_affine_map_intertwining L Ψ 0 + w) (𝓝 0) (𝓝 (isomorphism_data_affine_map_intertwining L Ψ 0)) := by
        simpa using (continuous_const_add (isomorphism_data_affine_map_intertwining L Ψ 0)).tendsto (0 : Fin r → ℂ)
      have height_of_pair_u_one : Tendsto φ (𝓝 (isomorphism_data_affine_map_intertwining L Ψ 0)) (𝓝 0) := by
        have := h_analytic_at_13.continuousAt.tendsto
        rwa [phi_bound] at this
      filter_upwards [main_hypothesis_bundle_instance.eventually hright, (height_of_pair_u_one.comp main_hypothesis_bundle_instance).eventually one_point_weighted_sum_probabilistic_independence_bounds] with w hw1 exists_lift_with_decomposition
      refine ⟨exists_lift_with_decomposition, fun c => ?_⟩
      have h4 := congrFun hw1 c
      rw [Pi.add_apply, scaled_denominator_result c] at h4
      exact h4


def extend_duals_with_coordinates {N ℓ w_second k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin w_second → ℂ)) (J : Fin k → Fin N) :
    Fin (w_second + k) → (X N ℓ →ₗ[ℂ] ℂ) :=
  Fin.addCases (motive := fun _ => X N ℓ →ₗ[ℂ] ℂ)
    (fun i => (LinearMap.proj i : (Fin w_second → ℂ) →ₗ[ℂ] ℂ).comp h)
    (fun i => (LinearMap.proj (J i) : (Fin N → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.fst ℂ (Fin N → ℂ) (Fin ℓ → ℂ)))

theorem extend_eval_cast_add {N ℓ w_second k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin w_second → ℂ)) (J : Fin k → Fin N)
    (i : Fin w_second) (z : X N ℓ) : extend_duals_with_coordinates h J (Fin.castAdd k i) z = h z i := by
  simp [extend_duals_with_coordinates]

theorem extend_eval_natAdd {N ℓ w_second k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin w_second → ℂ)) (J : Fin k → Fin N)
    (i : Fin k) (z : X N ℓ) : extend_duals_with_coordinates h J (Fin.natAdd w_second i) z = z.1 (J i) := by
  simp [extend_duals_with_coordinates]

def proj_clm_equiv (N s ℓ : ℕ) : (Fin (N - s + ℓ) → ℂ) →L[ℂ] (reduced_index_type N s ℓ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (finSumFinEquiv i)

theorem proj_clm_equiv_apply {N s ℓ : ℕ} (y : Fin (N - s + ℓ) → ℂ) (i : reduced_index_type N s ℓ) :
    proj_clm_equiv N s ℓ y i = y (finSumFinEquiv i) := rfl

theorem proj_clm_equiv_single {N s ℓ : ℕ} (j : Fin (N - s + ℓ)) :
    proj_clm_equiv N s ℓ (Pi.single j 1) = Pi.single (finSumFinEquiv.symm j) 1 := by
  funext i
  rw [proj_clm_equiv_apply]
  by_cases hij : finSumFinEquiv i = j
  · have hi : i = finSumFinEquiv.symm j := by rw [← hij]; simp
    subst hi
    simp
  · have hi : i ≠ finSumFinEquiv.symm j := fun hh => hij (by rw [hh]; simp)
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hi]

theorem proj_clm_equiv_injective {N s ℓ : ℕ} : Function.Injective (proj_clm_equiv N s ℓ) := by
  intro y y' hy
  funext j
  have h1 := congrFun hy (finSumFinEquiv.symm j)
  simpa [proj_clm_equiv_apply] using h1

def matrix_inverse_pair (w_second k : ℕ) : (Fin k → ℂ) →L[ℂ] (Fin (w_second + k) → ℂ) :=
  ContinuousLinearMap.pi fun c => Fin.addCases (motive := fun _ => (Fin k → ℂ) →L[ℂ] ℂ)
    (fun _ => 0) (fun i => ContinuousLinearMap.proj i) c

theorem extend_clm_cast_add_zero {w_second k : ℕ} (v : Fin k → ℂ) (i : Fin w_second) : matrix_inverse_pair w_second k v (Fin.castAdd k i) = 0 := by
  simp [matrix_inverse_pair]

theorem extend_clm_natAdd {w_second k : ℕ} (v : Fin k → ℂ) (i : Fin k) :
    matrix_inverse_pair w_second k v (Fin.natAdd w_second i) = v i := by
  simp [matrix_inverse_pair]

abbrev sigma_type_vanishing_preservation_and_main_dichotomy (r M : ℕ) : Type := Σ q : Fin (r + 1), (Fin q → Fin r) × (Fin q → Fin M)

def data_structure_height_bounds_and_theta_series_approximation {N ℓ s w_second k : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w_second → ℂ)) (J : Fin k → Fin N)
    (σ : sigma_type_vanishing_preservation_and_main_dichotomy (w_second + k) (N - s + ℓ)) : ℕ → X N ℓ → ℂ :=
  fun m z => (Matrix.of fun a b : Fin σ.1 =>
    bordered_determinant_analytic_properties_cover_refinement π A P (extend_duals_with_coordinates (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)) z).det

theorem main_dichotomy_vanishing_preservation_and_main_dichotomy (cone_element_from_finset : analytic_curve_selection) {N ℓ s a w_second k : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w_second → ℂ)) (J : Fin k → Fin N)
    (hsN : s ≤ N) (hℓ₁ : w_second ≤ ℓ) (h_not_in_range : ¬ (1 ≤ k ∧ N - s + 1 ≤ k))
    (not_degenerate : ¬ (s = N ∧ k = 0 ∧ ℓ = w_second)) (m : ℕ) (x : X N ℓ) (hfx : ∀ i, f i m x = 0)
    (hPa : ∀ j, AnalyticAt ℂ (P j) (π.arg m x))
    (hG : jacobian_determinant_analytic_properties_cover_refinement π A P m x ≠ 0 ∧
      ∃ Ψ : (reduced_index_type N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ definable_by_bounded_degree_polynomials π P m ∧ reduced_coordinate_projection A s (Ψ y) = reduced_coordinate_projection A s x + y) ∧
        ∀ (g : X N ℓ →ₗ[ℂ] ℂ) (i : reduced_index_type N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => g (Ψ y')) y (Pi.single i 1) * jacobian_determinant_analytic_properties_cover_refinement π A P m (Ψ y) =
            bordered_determinant_analytic_properties_cover_refinement π A P g m i (Ψ y)) :
    (∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[definable_by_bounded_degree_polynomials π P m] x, f i m y ≠ 0) ∨
    (∃ σ : sigma_type_vanishing_preservation_and_main_dichotomy (w_second + k) (N - s + ℓ), data_structure_height_bounds_and_theta_series_approximation π A P h J σ m x = 0 ∧
        ∃ᶠ y in 𝓝[definable_by_bounded_degree_polynomials π P m] x, data_structure_height_bounds_and_theta_series_approximation π A P h J σ m y ≠ 0) ∨
    (∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
    (1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i) := by
  classical
  by_cases hF : ∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[definable_by_bounded_degree_polynomials π P m] x, f i m y ≠ 0
  · exact Or.inl hF
  right
  have hfz : ∀ i, ∀ᶠ y in 𝓝[definable_by_bounded_degree_polynomials π P m] x, f i m y = 0 := by
    intro i
    by_contra hc
    exact hF ⟨i, hfx i, Filter.not_eventually.1 hc⟩
  obtain ⟨hJx, Ψ, h_analytic_at_zero_5, has_fderiv_at, h_injective_6, h_aeval_decompose, fiber_product_construction⟩ := hG
  have jacobian_nondegenerate : Tendsto (proj_clm_equiv N s ℓ) (𝓝 0) (𝓝 0) := by
    have h1 := (proj_clm_equiv N s ℓ).continuous.tendsto 0
    rwa [map_zero] at h1
  have analytic_at_2 : AnalyticAt ℂ Ψ (proj_clm_equiv N s ℓ 0) := by rw [map_zero]; exact h_analytic_at_zero_5
  have h_analytic_at_proj : AnalyticAt ℂ (fun y => Ψ (proj_clm_equiv N s ℓ y)) 0 :=
    AnalyticAt.comp (f := proj_clm_equiv N s ℓ) analytic_at_2 ((proj_clm_equiv N s ℓ).analyticAt 0)
  have h_ne_zero_11 : (fun y => Ψ (proj_clm_equiv N s ℓ y)) 0 = x := by
    show Ψ (proj_clm_equiv N s ℓ 0) = x
    rw [map_zero, has_fderiv_at]
  have h_total_degree_bound_2 : ∀ᶠ y in 𝓝 (0 : reduced_index_type N s ℓ → ℂ), DifferentiableAt ℂ Ψ y :=
    h_analytic_at_zero_5.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hfd : ∀ y, DifferentiableAt ℂ Ψ (proj_clm_equiv N s ℓ y) →
      fderiv ℂ (fun y => Ψ (proj_clm_equiv N s ℓ y)) y = (fderiv ℂ Ψ (proj_clm_equiv N s ℓ y)).comp (proj_clm_equiv N s ℓ) :=
    fun y hy => (hy.hasFDerivAt.comp y (proj_clm_equiv N s ℓ).hasFDerivAt).fderiv
  have h_fderiv_injective : Function.Injective (fderiv ℂ (fun y => Ψ (proj_clm_equiv N s ℓ y)) 0) := by
    rw [hfd 0 (by rw [map_zero]; exact h_analytic_at_zero_5.differentiableAt), map_zero,
      ContinuousLinearMap.coe_comp]
    exact h_injective_6.comp proj_clm_equiv_injective
  have h_eventually_definable : ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ), Ψ (proj_clm_equiv N s ℓ y) ∈ definable_by_bounded_degree_polynomials π P m :=
    jacobian_nondegenerate.eventually (h_aeval_decompose.mono fun y hy => hy.1)
  have height_sum_bound_6 := continuous_at_from_analytic_components π A P m x hPa
  have hD : ∀ (c : Fin (w_second + k)) (j : Fin (N - s + ℓ)),
      ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ),
        (extend_duals_with_coordinates (h m) J c).toContinuousLinearMap
            (fderiv ℂ (fun y => Ψ (proj_clm_equiv N s ℓ y)) y (Pi.single j 1)) *
          jacobian_determinant_analytic_properties_cover_refinement π A P m (Ψ (proj_clm_equiv N s ℓ y)) =
        bordered_determinant_analytic_properties_cover_refinement π A P (extend_duals_with_coordinates (h m) J c) m (finSumFinEquiv.symm j) (Ψ (proj_clm_equiv N s ℓ y)) := by
    intro c j
    filter_upwards [jacobian_nondegenerate.eventually (fiber_product_construction (extend_duals_with_coordinates (h m) J c) (finSumFinEquiv.symm j)),
      jacobian_nondegenerate.eventually h_total_degree_bound_2] with y h1 h2
    rw [hfd y h2, ContinuousLinearMap.comp_apply, proj_clm_equiv_single, ← h1]
    congr 1
    have h3 : HasFDerivAt (fun y' => (extend_duals_with_coordinates (h m) J c) (Ψ y'))
        ((extend_duals_with_coordinates (h m) J c).toContinuousLinearMap.comp (fderiv ℂ Ψ (proj_clm_equiv N s ℓ y)))
        (proj_clm_equiv N s ℓ y) :=
      (extend_duals_with_coordinates (h m) J c).toContinuousLinearMap.hasFDerivAt.comp _ h2.hasFDerivAt
    rw [h3.fderiv]
    rfl
  rcases local_structure_trichotomy cone_element_from_finset (definable_by_bounded_degree_polynomials π P m) x (fun y => Ψ (proj_clm_equiv N s ℓ y)) h_analytic_at_proj h_ne_zero_11 h_fderiv_injective h_eventually_definable
      (jacobian_determinant_analytic_properties_cover_refinement π A P m) height_sum_bound_6 hJx (fun c => (extend_duals_with_coordinates (h m) J c).toContinuousLinearMap)
      (fun c j => bordered_determinant_analytic_properties_cover_refinement π A P (extend_duals_with_coordinates (h m) J c) m (finSumFinEquiv.symm j)) hD with
    ⟨q, I, J', hq, h0, hfr⟩ | ⟨γ, h_card_gamma, h_diag_bound_2, ih_component, h_cone_elem⟩ | ⟨hMr, hinv⟩
  · left
    exact ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩, I, J'⟩, h0, hfr⟩
  · right; left
    have h_tendsto_nhds : Tendsto γ (𝓝 0) (𝓝[definable_by_bounded_degree_polynomials π P m] x) :=
      tendsto_nhds_within_of_eventually_mem h_card_gamma.continuousAt h_diag_bound_2 (h_cone_elem.mono fun u hu => hu.1)
    refine ⟨γ, h_card_gamma, h_diag_bound_2, ih_component, ?_⟩
    filter_upwards [h_cone_elem, Filter.eventually_all.2 fun i => h_tendsto_nhds.eventually (hfz i)] with u hu hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hu.2 (Fin.castAdd k i)
      simpa [extend_eval_cast_add] using h1
    · funext i
      have h1 := hu.2 (Fin.natAdd w_second i)
      simpa [extend_eval_natAdd] using h1
  · right; right
    have hk : 1 ≤ k := by
      by_contra transition_matrix_existence
      exact not_degenerate ⟨by omega, by omega, by omega⟩
    have hrM : w_second + k ≤ N - s + ℓ := by
      by_contra hc
      exact h_not_in_range ⟨hk, by omega⟩
    obtain ⟨Θ, combined_param_result, h_cast_nonneg_4, h_eventually_dual⟩ := hinv hrM
    refine ⟨hk, ?_⟩
    have h_index_2 : Tendsto (matrix_inverse_pair w_second k) (𝓝 0) (𝓝 0) := by
      have h1 := (matrix_inverse_pair w_second k).continuous.tendsto 0
      rwa [map_zero] at h1
    have analytic_at_3 : AnalyticAt ℂ Θ (matrix_inverse_pair w_second k 0) := by rw [map_zero]; exact combined_param_result
    have h_analytic_at_zero : AnalyticAt ℂ (fun v => Θ (matrix_inverse_pair w_second k v)) 0 :=
      AnalyticAt.comp (f := matrix_inverse_pair w_second k) analytic_at_3 ((matrix_inverse_pair w_second k).analyticAt 0)
    have hensel_result : Θ (matrix_inverse_pair w_second k 0) = x := by rw [map_zero, h_cast_nonneg_4]
    have homogeneous_form_eval_diophantine_approximation_main_2 := h_index_2.eventually h_eventually_dual
    have h_indep_family_2 : Tendsto (fun v => Θ (matrix_inverse_pair w_second k v)) (𝓝 0) (𝓝[definable_by_bounded_degree_polynomials π P m] x) :=
      tendsto_nhds_within_of_eventually_mem h_analytic_at_zero.continuousAt hensel_result (homogeneous_form_eval_diophantine_approximation_main_2.mono fun v boolean_component_weight => boolean_component_weight.1)
    refine ⟨fun v => Θ (matrix_inverse_pair w_second k v), h_analytic_at_zero, hensel_result, ?_⟩
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, Filter.eventually_all.2 fun i => h_indep_family_2.eventually (hfz i)] with v boolean_component_weight hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := boolean_component_weight.2 (Fin.castAdd k i)
      simpa [extend_eval_cast_add, extend_clm_cast_add_zero] using h1
    · funext i
      have h1 := boolean_component_weight.2 (Fin.natAdd w_second i)
      simpa [extend_eval_natAdd, extend_clm_natAdd] using h1


def main_conjunction_structure {N ℓ a w_second k : ℕ} (T : ℕ → ℝ) (f : Fin a → ℕ → X N ℓ → ℂ)
    (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w_second → ℂ)) (J : Fin k → Fin N) (S' : finite_set_sequence_pair N ℓ) : Prop :=
  rational_linear_form_bounded T S' ∨
  (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
     ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
  (0 < ℓ ∧ ℓ = w_second ∧ ∀ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
     ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
  is_pull_family S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
                 ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
                   (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
  (1 ≤ k ∧ is_pull_family S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
     ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
       (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i))

def alternative_cases {N ℓ s a w_second k : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w_second → ℂ))
    (J : Fin k → Fin N) : Fin a ⊕ (sigma_type_vanishing_preservation_and_main_dichotomy (w_second + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)) → ℕ → X N ℓ → Prop
  | Sum.inl i => fun m x => f i m x = 0 ∧ ∃ᶠ y in 𝓝[definable_by_bounded_degree_polynomials π P m] x, f i m y ≠ 0
  | Sum.inr (Sum.inl σ) => fun m x => data_structure_height_bounds_and_theta_series_approximation π A P h J σ m x = 0 ∧
      ∃ᶠ y in 𝓝[definable_by_bounded_degree_polynomials π P m] x, data_structure_height_bounds_and_theta_series_approximation π A P h J σ m y ≠ 0
  | Sum.inr (Sum.inr (Sum.inl _)) => fun m x =>
      ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)
  | Sum.inr (Sum.inr (Sum.inr _)) => fun m x =>
      1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

theorem refinement_exists_good_subset (hS : all_analytic_properties) (hPf : finite_cover_decomposition_property) (h_transfer_property : neighborhood_limit_transfer_property_analytic_properties_cover_refinement) (h_weierstrass_curve : sum_closure_property_analytic_properties_cover_refinement) (h_torsion_height_2 : main_theorem_chain_1_elliptic_curve_torsion_height_bounds)
    (h_cover_refinement : closure_under_scalar_mult_analytic_properties_cover_refinement) (h_constants_coords_2 : constants_and_coordinates_in_class_analytic_properties_cover_refinement) (h_refinement_invariance : invariance_under_refinement) (h_zero_set_2 : zero_set_refinement_step) (w_analytic_at : local_analytic_chart_condition) (approx_comap_prop : bordered_determinant_growth_condition)
    (hL2 : symplectic_action_axiom) (h_zero_dim_contradiction : zero_dimensional_contradiction) (exp_concentration : exponential_concentration) {N ℓ a w_second k : ℕ} (T : ℕ → ℝ)
    (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w_second → ℂ))
    (hℓ₁ : w_second ≤ ℓ) (J : Fin k → Fin N) (left_kernel_of_one_minus_eps : Function.Injective J) :
    ∀ (d s : ℕ) (S1 : finite_set_sequence_pair N ℓ), N - s = d → growth_param_conditions T S1 → Base T S1 →
      (∀ i, has_analytic_factorization T S1 (f i)) → (∀ i, is_pull_family S1 (fun m x => f i m x = 0)) → is_pull_family S1 (integrality_on_coordinates T J) →
      flat_sequence T S1 s → ∃ S' : finite_set_sequence_pair N ℓ, good_decomposition_data_basis_existence_decomposition S' S1 ∧ growth_param_conditions T S' ∧ main_conjunction_structure T f h J S' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro s S1 hd h_growth_conditions_2 h_exists_base in_tsch_eval rational_in_zmultiples_implies_zero hInt h_extra_param
  classical
  obtain ⟨π, A, P, h_fiber_product⟩ := h_extra_param
  have hsN : s ≤ N := h_fiber_product.1
  have compact_monoid_power_convergence : ∀ extended_structure_polynomial_ring_hom_triangulation : finite_set_sequence_pair N ℓ, good_decomposition_data_basis_existence_decomposition extended_structure_polynomial_ring_hom_triangulation S1 →
      (∃ sl2_triple_structure_matrix_determinant_diophantine_approximation : finite_set_sequence_pair N ℓ, good_decomposition_data_basis_existence_decomposition sl2_triple_structure_matrix_determinant_diophantine_approximation extended_structure_polynomial_ring_hom_triangulation ∧ growth_param_conditions T sl2_triple_structure_matrix_determinant_diophantine_approximation ∧ (rational_linear_form_bounded T sl2_triple_structure_matrix_determinant_diophantine_approximation ∨ flat_sequence T sl2_triple_structure_matrix_determinant_diophantine_approximation (s + 1))) →
      ∃ S' : finite_set_sequence_pair N ℓ, good_decomposition_data_basis_existence_decomposition S' S1 ∧ growth_param_conditions T S' ∧ main_conjunction_structure T f h J S' := by
    rintro extended_structure_polynomial_ring_hom_triangulation h21 ⟨sl2_triple_structure_matrix_determinant_diophantine_approximation, h32, p_adic_instances, hW | implies_chain_step⟩
    · exact ⟨sl2_triple_structure_matrix_determinant_diophantine_approximation, transitive_vanishing_preservation_and_main_dichotomy h32 h21, p_adic_instances, Or.inl hW⟩
    · have hs1 : s + 1 ≤ N := by
        obtain ⟨_, _, _, ht⟩ := implies_chain_step
        exact ht.1
      have h31 := transitive_vanishing_preservation_and_main_dichotomy h32 h21
      obtain ⟨group_element_matrix_bound, h_t_pow, integrality_adjoint_kernel, hO⟩ := ih (N - (s + 1)) (by omega) (s + 1) sl2_triple_structure_matrix_determinant_diophantine_approximation rfl p_adic_instances
        (base_preserved_under h_exists_base h31) (fun i => h_refinement_invariance N ℓ T S1 sl2_triple_structure_matrix_determinant_diophantine_approximation (f i) h31 (in_tsch_eval i))
        (fun i => holds_respects_refinement (rational_in_zmultiples_implies_zero i) h31) (holds_respects_refinement hInt h31) implies_chain_step
      exact ⟨group_element_matrix_bound, transitive_vanishing_preservation_and_main_dichotomy h_t_pow h31, integrality_adjoint_kernel, hO⟩
  by_cases k_range_case : 1 ≤ k ∧ N - s + 1 ≤ k
  · obtain ⟨D, hD⟩ := hL2 hS N ℓ s k T hT S1 π A P h_exists_base h_fiber_product k_range_case.1 k_range_case.2 J left_kernel_of_one_minus_eps hInt
    exact ⟨S1, reflexivity_of_refinement S1, h_growth_conditions_2, Or.inr (Or.inl ⟨k_range_case.1, D, hD⟩)⟩
  by_cases h_case_eq : s = N ∧ k = 0 ∧ ℓ = w_second
  · obtain ⟨s_ne_shifted, transition_matrix_existence, hℓ⟩ := h_case_eq
    subst s_ne_shifted
    by_cases nonneg_l : ℓ = 0
    · exact (h_zero_dim_contradiction hS _ ℓ T hT S1 π A P nonneg_l h_growth_conditions_2 h_exists_base h_fiber_product).elim
    · obtain ⟨S', hsub, hB', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := exp_concentration hS _ ℓ T hT S1 π A P h_growth_conditions_2 h_exists_base h_fiber_product
      exact ⟨S', hsub, hB', Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero nonneg_l, hℓ, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩))⟩
  have h_ga_le_as := w_analytic_at N ℓ s T hT S1 π A P h_exists_base h_fiber_product
  have hF0 := h_transfer_property N ℓ T hT S1 π (fun w => ∀ j, AnalyticAt ℂ (P j) w) h_exists_base h_fiber_product.2.1
    (Filter.eventually_all.2 fun j => (h_fiber_product.2.2 j).1.eventually_analyticAt)
  have h_pull_family_2 : is_pull_family S1 (fun m x => ∀ i, f i m x = 0) :=
    (Filter.eventually_all.2 rational_in_zmultiples_implies_zero).mono fun m hm x hx i => hm i x hx
  have hcov : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x ∈ S1 m,
      ∃ c : Fin a ⊕ (sigma_type_vanishing_preservation_and_main_dichotomy (w_second + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)),
        x ∈ (S1 m).filter (fun x => alternative_cases π A P f h J c m x) := by
    filter_upwards [h_ga_le_as, hF0, h_pull_family_2] with m h1 h2 h3 x hx
    rcases main_dichotomy_vanishing_preservation_and_main_dichotomy hS.2.2.2 π A P f h J hsN hℓ₁ k_range_case h_case_eq m x (h3 x hx)
        (h2 x hx).self_of_nhds (h1 x hx) with ⟨i, hi⟩ | ⟨σ, hσ⟩ | h4 | h5
    · exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨hx, hi⟩⟩
    · exact ⟨Sum.inr (Sum.inl σ), Finset.mem_filter.2 ⟨hx, hσ⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), Finset.mem_filter.2 ⟨hx, h4⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ())), Finset.mem_filter.2 ⟨hx, h5⟩⟩
  obtain ⟨c, extended_structure_polynomial_ring_hom_triangulation, h21, etale_lifting_3, h_18⟩ := finite_cover_decomposition_instance hPf N ℓ T hT S1
    (Fin a ⊕ (sigma_type_vanishing_preservation_and_main_dichotomy (w_second + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)))
    (fun c m => (S1 m).filter (fun x => alternative_cases π A P f h J c m x)) h_growth_conditions_2 hcov
  have h_approx_13 : ∀ m, ∀ x ∈ extended_structure_polynomial_ring_hom_triangulation m, alternative_cases π A P f h J c m x :=
    fun m x hx => (Finset.mem_filter.1 (h_18 m hx)).2
  have h_base_preserved := base_preserved_under h_exists_base h21
  have congruence_preserved := congruence_preservation_under_equiv h_fiber_product h21
  rcases c with i | σ | u | u
  · exact compact_monoid_power_convergence extended_structure_polynomial_ring_hom_triangulation h21 (h_zero_set_2 hS N ℓ s T hT extended_structure_polynomial_ring_hom_triangulation π A P (f i) etale_lifting_3 h_base_preserved congruence_preserved
      (h_refinement_invariance N ℓ T S1 extended_structure_polynomial_ring_hom_triangulation (f i) h21 (in_tsch_eval i)) (Filter.Eventually.of_forall fun m x hx => h_approx_13 m x hx))
  · have h_analytic_fact : has_analytic_factorization T extended_structure_polynomial_ring_hom_triangulation (data_structure_height_bounds_and_theta_series_approximation π A P h J σ) :=
      matrix_det_preserves_vanishing h_weierstrass_curve h_torsion_height_2 h_cover_refinement h_constants_coords_2 T hT extended_structure_polynomial_ring_hom_triangulation
        (fun a b m => bordered_determinant_analytic_properties_cover_refinement π A P (extend_duals_with_coordinates (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)))
        (fun a b => approx_comap_prop N ℓ s T hT extended_structure_polynomial_ring_hom_triangulation π A P h_base_preserved congruence_preserved (fun m => extend_duals_with_coordinates (h m) J (σ.2.1 a))
          (finSumFinEquiv.symm (σ.2.2 b)))
    exact compact_monoid_power_convergence extended_structure_polynomial_ring_hom_triangulation h21 (h_zero_set_2 hS N ℓ s T hT extended_structure_polynomial_ring_hom_triangulation π A P (data_structure_height_bounds_and_theta_series_approximation π A P h J σ) etale_lifting_3 h_base_preserved congruence_preserved h_analytic_fact
      (Filter.Eventually.of_forall fun m x hx => h_approx_13 m x hx))
  · exact ⟨extended_structure_polynomial_ring_hom_triangulation, h21, etale_lifting_3, Or.inr (Or.inr (Or.inr (Or.inl
      (Filter.Eventually.of_forall fun m x hx => h_approx_13 m x hx))))⟩
  · obtain ⟨m0, x0, hx0⟩ := nonempty_configuration_exists hT etale_lifting_3
    have hk : 1 ≤ k := (h_approx_13 m0 x0 hx0).1
    exact ⟨extended_structure_polynomial_ring_hom_triangulation, h21, etale_lifting_3, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hk, Filter.Eventually.of_forall fun m x hx => (h_approx_13 m x hx).2⟩)))⟩

theorem submodule_derivative_comparison : gl_final_implication := by
  intro hS hPf h_intro_7 h_transfer_property h_intro_113 h_extra_hyp_3 h_intro_param_7 h_intro_76 eighth_hypothesis h_ninth_hypothesis h_intro_72 h_weierstrass_curve h_torsion_height_2 h_cover_refinement h_last_20 h_constants_coords_2 h_refinement_invariance
    h_zero_set_2 w_analytic_at approx_comap_prop hL2 h_zero_dim_contradiction exp_concentration N ℓ a w_second k T hT S h_growth_conditions_2 h_exists_base f in_tsch_eval rational_in_zmultiples_implies_zero h hℓ₁ J left_kernel_of_one_minus_eps hInt
  exact refinement_exists_good_subset hS hPf h_transfer_property h_weierstrass_curve h_torsion_height_2 h_cover_refinement h_constants_coords_2 h_refinement_invariance h_zero_set_2 w_analytic_at approx_comap_prop hL2 h_zero_dim_contradiction exp_concentration T hT f h hℓ₁
    J left_kernel_of_one_minus_eps (N - 0) 0 S rfl h_growth_conditions_2 h_exists_base in_tsch_eval rational_in_zmultiples_implies_zero hInt (vanishing_at_zero_vanishing_preservation_and_main_dichotomy T hT S)

end

end ideal_geometry_conjectures.F.vanishing_preservation_and_main_dichotomy

namespace ideal_geometry_conjectures.F

theorem namespace_b_main_theorem : gl_final_implication := vanishing_preservation_and_main_dichotomy.submodule_derivative_comparison

end ideal_geometry_conjectures.F
