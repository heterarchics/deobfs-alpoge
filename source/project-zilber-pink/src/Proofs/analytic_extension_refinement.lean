import Proofs.analytic_cover_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer

noncomputable section

open Filter Topology

theorem additive_complex_linear_implies_analytic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F)
    (bound_add_diophantine_approximation_bounds_7 : ∀ x y, f (x + y) = f x + f y) (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : ℂ) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt ℂ f x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := f, map_add' := bound_add_diophantine_approximation_bounds_7, map_smul' := fun c y => aeval_scaling_homogeneous_norm_and_integral_dependence c y } : E →ₗ[ℂ] F)).analyticAt x

theorem fderiv_as_directional_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ}
    {w : E} (h : DifferentiableAt ℂ F w) (v : E) :
    fderiv ℂ F w v = deriv (fun u : ℂ => F (w + u • v)) 0 := by
  have hl : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have hF := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact hF.deriv.symm

theorem negative_power_tendsto_zero {T : ℕ → ℝ} (hT : Tendsto T good_element_structure_graded_factorization_step atTop) {η : ℝ} (hη : 0 < η) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in good_element_structure_graded_factorization_step, T m ^ (-η) < ε :=
  ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)

theorem lam_tendsto_zero {ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in good_element_structure_graded_factorization_step, ‖π.lam m‖ < ε := by
  have := π.tendsto_lambda_real_valued.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
  simpa using this

theorem lam_norm_eventually_small {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T good_element_structure_graded_factorization_step atTop) {S : finite_set_sequence_pair N ℓ} {π : valid_params_probabilistic_independence_bounds ℓ}
    (hA : good_sequence_properties T π S) {ε : ℝ} (hε : 0 < ε) : is_pull_family S (fun m x => ‖π.nonunit_iff_valuation_lt_one m x.2‖ < ε) := by
  filter_upwards [hA 1, negative_power_tendsto_zero hT one_pos hε] with m h1 h2 x hx
  exact (h1 x hx).trans_lt h2

theorem continuous_arg_map {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) := by
  unfold valid_params_probabilistic_independence_bounds.arg valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one exp_decay_factor
  fun_prop

def extend_map_with_extra_component {a b a' b' N : ℕ} (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) : (Fin a → ℂ) × (Fin b → ℂ) × (Fin N → ℂ) :=
  ((R (w.1, w.2.1)).1, (R (w.1, w.2.1)).2, w.2.2)

theorem extend_map_preserves_analyticity {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)}
    {w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)} (hR : AnalyticAt ℂ R (w.1, w.2.1)) :
    AnalyticAt ℂ (extend_map_with_extra_component R) w := by
  have hp : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => (w.1, w.2.1)) w :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have h : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => R (w.1, w.2.1)) w :=
    hR.comp_of_eq hp rfl
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod
    (analyticAt_snd.comp analyticAt_snd))

theorem extend_map_preserves_zero {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (r_nonneg : R 0 = 0)
    (v : Fin N → ℂ) : extend_map_with_extra_component R ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v) = (0, 0, v) := by
  have h_val_bound_10 : R (0, 0) = 0 := r_nonneg
  simp [extend_map_with_extra_component, h_val_bound_10]

theorem map_zero_gives_zero {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (r_nonneg : R 0 = 0) :
    extend_map_with_extra_component (N := N) R 0 = 0 := by
  exact extend_map_preserves_zero (N := N) r_nonneg 0

theorem map_adds_scaled_third_component {a b a' b' N : ℕ}
    (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) (u : ℂ) (v : Fin N → ℂ) :
    extend_map_with_extra_component R (w + u • ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v)) =
      extend_map_with_extra_component R w + u • ((0 : Fin a → ℂ), (0 : Fin b → ℂ), v) := by
  simp [extend_map_with_extra_component]

theorem arg_preserved_under_compatible_map {N ℓ : ℕ} {π' π : valid_params_probabilistic_independence_bounds ℓ}
    {R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ)} {m : ℕ}
    (hm : ∀ E : Fin ℓ → ℂ, (π.lam m, π.nonunit_iff_valuation_lt_one m E) = R (π'.lam m, π'.nonunit_iff_valuation_lt_one m E)) (y : X N ℓ) :
    extend_map_with_extra_component R (π'.arg m y) = π.arg m y := by
  simp only [extend_map_with_extra_component, valid_params_probabilistic_independence_bounds.arg]
  rw [← hm y.2]

def primrec_fst_of_tuple {ℓ : ℕ} (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) : valid_params_probabilistic_independence_bounds ℓ where
  r := π₁.r + π₂.r
  p := π₁.p + π₂.p
  lam m := Fin.append (π₁.lam m) (π₂.lam m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  c_is_nonzero m j := by
    refine Fin.addCases (motive := fun j => Fin.append (π₁.c m) (π₂.c m) j ≠ 0)
      (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact π₁.c_is_nonzero m i
    · rw [Fin.append_right]; exact π₂.c_is_nonzero m i
  tendsto_lambda_real_valued := by
    refine tendsto_pi_nhds.2 fun j => ?_
    refine Fin.addCases
      (motive := fun j => Tendsto (fun m => Fin.append (π₁.lam m) (π₂.lam m) j) good_element_structure_graded_factorization_step (𝓝 0))
      (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π₁.tendsto_lambda_real_valued i
    · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 π₂.tendsto_lambda_real_valued i

variable {ℓ : ℕ}

theorem pair_lam_left_component (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (i : Fin π₁.r) :
    (primrec_fst_of_tuple π₁ π₂).lam m (Fin.castAdd π₂.r i) = π₁.lam m i := Fin.append_left _ _ _

theorem pair_lam_right_component (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (i : Fin π₂.r) :
    (primrec_fst_of_tuple π₁ π₂).lam m (Fin.natAdd π₁.r i) = π₂.lam m i := Fin.append_right _ _ _

theorem pair_c_right_component (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (i : Fin π₂.p) :
    (primrec_fst_of_tuple π₁ π₂).c m (Fin.natAdd π₁.p i) = π₂.c m i := Fin.append_right _ _ _

theorem pair_kappa_right_component (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) (i : Fin π₂.p) :
    (primrec_fst_of_tuple π₁ π₂).κ (Fin.natAdd π₁.p i) = π₂.κ i := Fin.append_right _ _ _

theorem pair_left_component (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (primrec_fst_of_tuple π₁ π₂).nonunit_iff_valuation_lt_one m E (Fin.castAdd π₂.p j) = π₁.nonunit_iff_valuation_lt_one m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.castAdd π₂.p j) *
      exp_decay_factor (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.castAdd π₂.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_left, Fin.append_left]; rfl

theorem pair_right_component (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (primrec_fst_of_tuple π₁ π₂).nonunit_iff_valuation_lt_one m E (Fin.natAdd π₁.p j) = π₂.nonunit_iff_valuation_lt_one m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.natAdd π₁.p j) *
      exp_decay_factor (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.natAdd π₁.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_right, Fin.append_right]; rfl

theorem pair_leq_left (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) : main_data_structure_sieve_bilinear_intersection_axioms_2 (primrec_fst_of_tuple π₁ π₂) π₁ := by
  refine ⟨fun w => (fun i => w.1 (Fin.castAdd π₂.r i), fun j => w.2 (Fin.castAdd π₂.p j)),
    additive_complex_linear_implies_analytic _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (pair_lam_left_component π₁ π₂ m i).symm)
    (funext fun j => (pair_left_component π₁ π₂ m E j).symm)

theorem pair_leq_right (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) : main_data_structure_sieve_bilinear_intersection_axioms_2 (primrec_fst_of_tuple π₁ π₂) π₂ := by
  refine ⟨fun w => (fun i => w.1 (Fin.natAdd π₁.r i), fun j => w.2 (Fin.natAdd π₁.p j)),
    additive_complex_linear_implies_analytic _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (pair_lam_right_component π₁ π₂ m i).symm)
    (funext fun j => (pair_right_component π₁ π₂ m E j).symm)

theorem pair_preserves_analytic_extension_and_refinement_transfer {N : ℕ} {T : ℕ → ℝ} {S : finite_set_sequence_pair N ℓ} {π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ} (h₁ : good_sequence_properties T π₁ S)
    (h₂ : ∀ C : ℝ, is_pull_family S (fun m x => ∀ j, ‖π₂.nonunit_iff_valuation_lt_one m x.2 j‖ ≤ T m ^ (-C))) :
    good_sequence_properties T (primrec_fst_of_tuple π₁ π₂) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (hm₁ x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (motive := fun j => ‖(primrec_fst_of_tuple π₁ π₂).nonunit_iff_valuation_lt_one m x.2 j‖ ≤ T m ^ (-C))
    (fun i => ?_) (fun i => ?_) j
  · rw [pair_left_component]; exact (norm_le_pi_norm _ i).trans (hm₁ x hx)
  · rw [pair_right_component]; exact hm₂ x hx i

theorem neighborhood_limit_transfer_property_analytic_extension_and_refinement_transfer : ideal_geometry_conjectures.F.neighborhood_limit_transfer_property_analytic_properties_cover_refinement := by
  intro N ℓ T hT S π Q hB hA hQ
  obtain ⟨ε, hε, h_ball_eventually⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, h_eta_bound_2⟩ := hB
  filter_upwards [lam_tendsto_zero π hε, lam_norm_eventually_small hT hA hε, negative_power_tendsto_zero hT hη hε, h_eta_bound_2]
    with m h1 h2 h3 h4 x hx
  have hw : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    show ‖(π.lam m, π.nonunit_iff_valuation_lt_one m x.2, x.1)‖ < ε
    simp only [Prod.norm_mk]
    exact max_lt h1 (max_lt (h2 x hx) ((h4 x hx).trans_lt h3))
  exact ((continuous_arg_map π m).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hw)).mono
    fun y hy => h_ball_eventually _ hy

theorem refinement_transitivity_property_analytic_extension_and_refinement_transfer : ideal_geometry_conjectures.F.refinement_transitivity_property_analytic_properties_cover_refinement := ideal_geometry_conjectures.F.refinement_transitivity

theorem refinement_meet_property_analytic_extension_and_refinement_transfer : ideal_geometry_conjectures.F.refinement_meet_property_analytic_properties_cover_refinement := by
  intro N ℓ T S π₁ π₂
  refine ⟨primrec_fst_of_tuple π₁ π₂, pair_leq_left π₁ π₂, pair_leq_right π₁ π₂, fun h₁ h₂ => pair_preserves_analytic_extension_and_refinement_transfer h₁ ?_⟩
  intro C
  filter_upwards [h₂ C] with m hm x hx j
  exact (norm_le_pi_norm _ j).trans (hm x hx)

theorem function_transfer_across_refinement_property_analytic_extension_and_refinement_transfer : ideal_geometry_conjectures.F.function_transfer_across_refinement_property_analytic_properties_cover_refinement := by
  intro N ℓ S π' π Φ f ⟨R, hR, r_nonneg, quadratic_fourier_bound⟩ ⟨hΦ, γ, hγ, h_main_implication_6⟩
  refine ⟨fun w => Φ (extend_map_with_extra_component R w), ?_, γ, hγ, ?_⟩
  · exact hΦ.comp_of_eq (extend_map_preserves_analyticity hR) (map_zero_gives_zero r_nonneg)
  · filter_upwards [h_main_implication_6, quadratic_fourier_bound] with m hm h_abs_m_eq x hx
    filter_upwards [hm x hx] with y hy
    rw [hy, arg_preserved_under_compatible_map h_abs_m_eq y]

theorem polynomial_transfer_across_refinement_property_analytic_extension_and_refinement_transfer : ideal_geometry_conjectures.F.polynomial_transfer_across_refinement_property_analytic_properties_cover_refinement := by
  intro N ℓ T hT S s π' π A P ⟨hsN, h_sieve_bound_4, hP⟩ ⟨R, hR, r_nonneg, quadratic_fourier_bound⟩ hA'
  have analytic_derivation : ∀ᶠ z in 𝓝 (0 : (Fin π'.r → ℂ) × (Fin π'.p → ℂ)), AnalyticAt ℂ R z :=
    hR.eventually_analyticAt
  obtain ⟨ε, hε, radius_bound⟩ := Metric.eventually_nhds_iff_ball.1 analytic_derivation
  have h_j_bound_2 : is_pull_family S (fun m x => AnalyticAt ℂ R (π'.lam m, π'.nonunit_iff_valuation_lt_one m x.2)) := by
    filter_upwards [lam_tendsto_zero π' hε, lam_norm_eventually_small hT hA' hε] with m h1 h2 x hx
    apply radius_bound
    rw [mem_ball_zero_iff]
    simp only [Prod.norm_mk]
    exact max_lt h1 (h2 x hx)
  have hgt : Tendsto (extend_map_with_extra_component (N := N) R) (𝓝 0) (𝓝 0) := by
    have := (extend_map_preserves_analyticity (N := N) (w := 0) hR).continuousAt.tendsto
    rwa [map_zero_gives_zero r_nonneg] at this
  refine ⟨fun j w => P j (extend_map_with_extra_component R w), ⟨hsN, hA', fun j => ?_⟩, ?_⟩
  · obtain ⟨hPa, h_intro_ctx, hnd, h_p_bound_2⟩ := hP j
    refine ⟨hPa.comp_of_eq (extend_map_preserves_analyticity hR) (map_zero_gives_zero r_nonneg),
      ?_, ?_, ?_⟩
    · exact (hgt.eventually h_intro_ctx).mono fun w hw => hw
    · have h_sum_elim_eq : (fun u : ℂ => P j (extend_map_with_extra_component R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (successor_index_selector N j)))) = fun u : ℂ => P j (0, 0, u • A.symm (successor_index_selector N j)) :=
        funext fun u => by rw [extend_map_preserves_zero r_nonneg]
      show ¬ ((fun u : ℂ => P j (extend_map_with_extra_component R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (successor_index_selector N j)))) =ᶠ[𝓝 0] fun _ => 0)
      rw [h_sum_elim_eq]; exact hnd
    · filter_upwards [h_p_bound_2, quadratic_fourier_bound, h_j_bound_2] with m hm h_abs_m_eq monomial_in_a x hx
      obtain ⟨hz, kernel_nonzero⟩ := hm x hx
      have pair_fst_arg := arg_preserved_under_compatible_map (N := N) h_abs_m_eq x
      refine ⟨by show P j (extend_map_with_extra_component R (π'.arg m x)) = 0; rw [pair_fst_arg]; exact hz, ?_⟩
      have h_divides_2 : DifferentiableAt ℂ (P j) (extend_map_with_extra_component R (π'.arg m x)) := by
        rw [pair_fst_arg]
        by_contra hd
        exact kernel_nonzero (by rw [fderiv_zero_of_not_differentiableAt hd]; rfl)
      have hgd : DifferentiableAt ℂ (extend_map_with_extra_component (N := N) R) (π'.arg m x) :=
        (extend_map_preserves_analyticity (monomial_in_a x hx)).differentiableAt
      have hd : DifferentiableAt ℂ (fun w => P j (extend_map_with_extra_component R w)) (π'.arg m x) := h_divides_2.comp _ hgd
      rw [fderiv_as_directional_derivative hd]
      have hl : (fun u : ℂ => P j (extend_map_with_extra_component R (π'.arg m x + u •
          ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ), A.symm (successor_index_selector N j))))) =
          fun u : ℂ => P j (π.arg m x + u • ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ),
            A.symm (successor_index_selector N j))) :=
        funext fun u => by rw [map_adds_scaled_third_component, pair_fst_arg]
      rw [hl, ← fderiv_as_directional_derivative (by rw [← pair_fst_arg]; exact h_divides_2)]
      exact kernel_nonzero
  · filter_upwards [quadratic_fourier_bound] with m h_abs_m_eq
    ext y
    simp only [definable_by_bounded_degree_polynomials, Set.mem_ofPred_eq]
    exact forall_congr' fun j => by rw [arg_preserved_under_compatible_map h_abs_m_eq y]

theorem vanishing_coefficient_extension_property_holds : ideal_geometry_conjectures.F.vanishing_coefficient_extension_property := by
  intro N ℓ T S π k μ hμ
  let π₂ : valid_params_probabilistic_independence_bounds ℓ := ⟨k, 0, μ, fun _ => Fin.elim0, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, hμ⟩
  refine ⟨primrec_fst_of_tuple π π₂, pair_leq_left π π₂, ⟨fun i => Fin.natAdd π.r i, fun m i => pair_lam_right_component π π₂ m i⟩,
    fun h => pair_preserves_analytic_extension_and_refinement_transfer h fun C => Eventually.of_forall fun m x _ j => Fin.elim0 j⟩

theorem nonvanishing_coefficient_extension_property_holds : ideal_geometry_conjectures.F.nonvanishing_coefficient_extension_property := by
  intro N ℓ T hT S π k c' κ' hc'
  let π₂ : valid_params_probabilistic_independence_bounds ℓ := ⟨0, k, fun _ => 0, c', κ', hc', tendsto_const_nhds⟩
  refine ⟨primrec_fst_of_tuple π π₂, pair_leq_left π π₂,
    ⟨fun i => Fin.natAdd π.p i, fun i => ⟨pair_kappa_right_component π π₂ i, fun m => pair_c_right_component π π₂ m i⟩⟩,
    fun h hnew => pair_preserves_analytic_extension_and_refinement_transfer h fun C => ?_⟩
  filter_upwards [hnew C] with m hm x hx j
  exact hm x hx j

theorem single_coefficient_division_property_holds : ideal_geometry_conjectures.F.single_coefficient_division_property := by
  intro ℓ π j b hb hbt
  let π₂ : valid_params_probabilistic_independence_bounds ℓ := ⟨1, 1, fun m _ => b m, fun m _ => π.c m j / b m, fun _ => π.κ j,
    fun m _ => div_ne_zero (π.c_is_nonzero m j) (hb m), tendsto_pi_nhds.2 fun _ => hbt⟩
  exact ⟨primrec_fst_of_tuple π π₂, pair_leq_left π π₂, ⟨Fin.natAdd π.r 0, fun m => pair_lam_right_component π π₂ m 0⟩,
    Fin.natAdd π.p 0, pair_kappa_right_component π π₂ 0, fun m => pair_c_right_component π π₂ m 0⟩


theorem lam_component_of_extension (π : valid_params_probabilistic_independence_bounds ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (is_homogeneous_2 : Tendsto (fun m => Fin.append (π.lam m) (b m)) good_element_structure_graded_factorization_step (𝓝 0)) (m : ℕ) :
    (π.append_vanishing_coefficients b hb is_homogeneous_2).lam m = Fin.append (π.lam m) (b m) := rfl

theorem component_of_extension (π : valid_params_probabilistic_independence_bounds ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (is_homogeneous_2 : Tendsto (fun m => Fin.append (π.lam m) (b m)) good_element_structure_graded_factorization_step (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : (π.append_vanishing_coefficients b hb is_homogeneous_2).nonunit_iff_valuation_lt_one m E j = π.nonunit_iff_valuation_lt_one m E j / b m j := by
  show π.c m j / b m j * exp_decay_factor (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) =
    π.c m j * exp_decay_factor (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) / b m j
  ring

theorem tendsto_append_of_tendsto_b (π : valid_params_probabilistic_independence_bounds ℓ) (b : ℕ → Fin π.p → ℂ) (hbt : Tendsto b good_element_structure_graded_factorization_step (𝓝 0)) :
    Tendsto (fun m => Fin.append (π.lam m) (b m)) good_element_structure_graded_factorization_step (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  refine Fin.addCases
    (motive := fun j => Tendsto (fun m => Fin.append (π.lam m) (b m) j) good_element_structure_graded_factorization_step (𝓝 0))
    (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π.tendsto_lambda_real_valued i
  · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 hbt i

def split_pair_analytic_extension_and_refinement_transfer (r p : ℕ) (w : (Fin (r + p) → ℂ) × (Fin p → ℂ)) : (Fin r → ℂ) × (Fin p → ℂ) :=
  (fun i => w.1 (Fin.castAdd p i), fun j => w.1 (Fin.natAdd r j) * w.2 j)

theorem split_pair_analytic (r p : ℕ) : AnalyticAt ℂ (split_pair_analytic_extension_and_refinement_transfer r p) 0 := by
  have h1 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun i : Fin r => w.1 (Fin.castAdd p i)) 0 :=
    additive_complex_linear_implies_analytic _ (fun _ _ => rfl) (fun _ _ => rfl) 0
  have h2 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun j : Fin p => w.1 (Fin.natAdd r j) * w.2 j) 0 := by
    refine analyticAt_pi_iff.2 fun j => ?_
    have ha : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.1 (Fin.natAdd r j)) 0 :=
      additive_complex_linear_implies_analytic _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    have hc : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.2 j) 0 :=
      additive_complex_linear_implies_analytic _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    exact ha.mul hc
  exact h1.prod h2

theorem split_pair_zero_is_zero (r p : ℕ) : split_pair_analytic_extension_and_refinement_transfer r p 0 = 0 := by
  ext i <;> simp [split_pair_analytic_extension_and_refinement_transfer]

theorem bounded_inverse_append_property_holds : ideal_geometry_conjectures.F.bounded_inverse_append_property := by
  intro N ℓ T hT S π b hb hbt h_ball_bound_3
  have is_homogeneous_2 := tendsto_append_of_tendsto_b π b hbt
  refine ⟨is_homogeneous_2, ⟨split_pair_analytic_extension_and_refinement_transfer π.r π.p, split_pair_analytic π.r π.p, split_pair_zero_is_zero π.r π.p,
    Eventually.of_forall fun m E => ?_⟩, fun hA C => ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show π.lam m i = (π.append_vanishing_coefficients b hb is_homogeneous_2).lam m (Fin.castAdd π.p i)
      rw [lam_component_of_extension, Fin.append_left]
    · show π.nonunit_iff_valuation_lt_one m E j = (π.append_vanishing_coefficients b hb is_homogeneous_2).lam m (Fin.natAdd π.r j) * (π.append_vanishing_coefficients b hb is_homogeneous_2).nonunit_iff_valuation_lt_one m E j
      rw [lam_component_of_extension, Fin.append_right, component_of_extension, mul_div_assoc']
      exact (mul_div_cancel_left₀ _ (hb m j)).symm
  · filter_upwards [hA (C + 1), h_ball_bound_3, hT.eventually_gt_atTop 0] with m hm hmb hTm x hx
    have h0 : 0 ≤ T m ^ (-C) := (Real.rpow_pos_of_pos hTm _).le
    have hsplit : T m ^ (-C) = T m ^ (-(C + 1)) * T m := by
      rw [← Real.rpow_add_one hTm.ne']; ring_nf
    refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    rw [show (π.append_vanishing_coefficients b hb is_homogeneous_2).nonunit_iff_valuation_lt_one m x.2 j = π.nonunit_iff_valuation_lt_one m x.2 j / b m j from component_of_extension π b hb is_homogeneous_2 m x.2 j,
      div_eq_mul_inv, norm_mul, hsplit]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans (hm x hx)) (hmb j) (norm_nonneg _)
      (Real.rpow_pos_of_pos hTm _).le

end

open Filter Topology

namespace finset_cover_power_bounds

theorem exists_subinterval_with_nonempty {α : Type} [DecidableEq α] (s : Finset α) (c : Finset (Finset α))
    (hc : ∀ x ∈ s, ∃ B ∈ c, x ∈ B) (hs : s.Nonempty) :
    ∃ B ∈ c, s.card ≤ c.card * (s ∩ B).card := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨e_base_sequence, hB0, -⟩ := hc x hx
  obtain ⟨B, hB, hmax⟩ := c.exists_max_image (fun B => (s ∩ B).card) ⟨e_base_sequence, hB0⟩
  refine ⟨B, hB, ?_⟩
  have h1 : s ⊆ c.biUnion (fun B => s ∩ B) := by
    intro y hy
    obtain ⟨B', hB', h_y_in_b⟩ := hc y hy
    exact Finset.mem_biUnion.2 ⟨B', hB', Finset.mem_inter.2 ⟨hy, h_y_in_b⟩⟩
  calc s.card ≤ (c.biUnion (fun B => s ∩ B)).card := Finset.card_le_card h1
    _ ≤ ∑ B' ∈ c, (s ∩ B').card := Finset.card_biUnion_le
    _ ≤ ∑ _B' ∈ c, (s ∩ B).card := Finset.sum_le_sum fun B' hB' => hmax B' hB'
    _ = c.card * (s ∩ B).card := by rw [Finset.sum_const, smul_eq_mul]

theorem power_inequality_eta {t η a n : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hn : n ≤ t ^ (η / 2))
    (h : t ^ η ≤ n * a) : t ^ (η / 2) ≤ a := by
  have hp : 0 < t ^ (η / 2) := Real.rpow_pos_of_pos ht _
  have he : t ^ η = t ^ (η / 2) * t ^ (η / 2) := by rw [← Real.rpow_add ht, add_halves]
  have h2 : t ^ (η / 2) * t ^ (η / 2) ≤ t ^ (η / 2) * a :=
    calc t ^ (η / 2) * t ^ (η / 2) = t ^ η := he.symm
      _ ≤ n * a := h
      _ ≤ t ^ (η / 2) * a := mul_le_mul_of_nonneg_right hn ha
  exact le_of_mul_le_mul_left h2 hp

theorem nonempty_of_power_bound {α : Type} {s : Finset α} {t η : ℝ} (ht : 0 < t)
    (h : t ^ η ≤ (s.card : ℝ)) : s.Nonempty := by
  rw [← Finset.card_pos]
  exact_mod_cast (Real.rpow_pos_of_pos ht η).trans_le h

end finset_cover_power_bounds

theorem finite_cover_decomposition_property_holds : ideal_geometry_conjectures.F.finite_cover_decomposition_property := by
  classical
  intro α T hT S ι hι F hS hcov
  obtain ⟨η, hη, h_eta_8⟩ := hS
  have house_pow_le_pow_house : Tendsto (fun m => T m ^ (η / 2)) good_element_structure_graded_factorization_step atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp hT
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ i, T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, house_pow_le_pow_house.eventually_ge_atTop (Fintype.card ι : ℝ),
      h_eta_8, hcov] with m hm hn local_smoothness preservation
    have kernel_nonzero : (S m).Nonempty := finset_cover_power_bounds.nonempty_of_power_bound hm local_smoothness
    obtain ⟨B, hB, hc⟩ := finset_cover_power_bounds.exists_subinterval_with_nonempty (S m) (Finset.univ.image fun i => F i m)
      (fun x hx => by
        obtain ⟨i, hi⟩ := preservation x hx
        exact ⟨F i m, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩) kernel_nonzero
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨i, finset_cover_power_bounds.power_inequality_eta hm (Nat.cast_nonneg _) hn ?_⟩
    have hcard : (Finset.univ.image fun i => F i m).card ≤ Fintype.card ι :=
      Finset.card_image_le.trans_eq Finset.card_univ
    calc T m ^ η ≤ ((S m).card : ℝ) := local_smoothness
      _ ≤ ((Fintype.card ι * (S m ∩ F i m).card : ℕ) : ℝ) := by
          exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hcard)
      _ = (Fintype.card ι : ℝ) * ((S m ∩ F i m).card : ℝ) := by push_cast; ring
  have h1 : (⋃ i ∈ (Set.univ : Set ι), {m | T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ)}) ∈
      (Filter.hyperfilter ℕ : Filter ℕ) := by
    refine Filter.mem_of_superset homogeneous_form_eval_diophantine_approximation_main_2 ?_
    intro m hm
    obtain ⟨i, hi⟩ := hm
    exact Set.mem_biUnion (Set.mem_univ i) hi
  obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 h1
  exact ⟨i, fun m => S m ∩ F i m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, hi⟩, fun m => Finset.inter_subset_right⟩

theorem f_holds : ideal_geometry_conjectures.F.small_cover_decomposition_property := by
  classical
  intro α T hT S η hη hS block_to_move_alt hcov
  have hex : ∀ m, ∃ B : Finset α, (∀ x ∈ S m, ∃ B' ∈ block_to_move_alt m, x ∈ B') → (S m).Nonempty →
      B ∈ block_to_move_alt m ∧ (S m).card ≤ (block_to_move_alt m).card * (S m ∩ B).card := by
    intro m
    by_cases h1 : ∀ x ∈ S m, ∃ B' ∈ block_to_move_alt m, x ∈ B'
    · by_cases h2 : (S m).Nonempty
      · obtain ⟨B, hB, hc⟩ := finset_cover_power_bounds.exists_subinterval_with_nonempty (S m) (block_to_move_alt m) h1 h2
        exact ⟨B, fun _ _ => ⟨hB, hc⟩⟩
      · exact ⟨∅, fun _ h => absurd h h2⟩
    · exact ⟨∅, fun h => absurd h h1⟩
  choose class_preserves_equivalence hBf using hex
  have key : ∀ᶠ m in good_element_structure_graded_factorization_step, class_preserves_equivalence m ∈ block_to_move_alt m ∧ T m ^ (η / 2) ≤ ((S m ∩ class_preserves_equivalence m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hS, hcov] with m hm local_smoothness preservation
    obtain ⟨hB, hc⟩ := hBf m preservation.2 (finset_cover_power_bounds.nonempty_of_power_bound hm local_smoothness)
    refine ⟨hB, finset_cover_power_bounds.power_inequality_eta hm (Nat.cast_nonneg _) preservation.1 ?_⟩
    calc T m ^ η ≤ ((S m).card : ℝ) := local_smoothness
      _ ≤ (((block_to_move_alt m).card * (S m ∩ class_preserves_equivalence m).card : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((block_to_move_alt m).card : ℝ) * ((S m ∩ class_preserves_equivalence m).card : ℝ) := by push_cast; ring
  exact ⟨fun m => S m ∩ class_preserves_equivalence m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, key.mono fun m hm => hm.2⟩,
    key.mono fun m hm => ⟨class_preserves_equivalence m, hm.1, Finset.inter_subset_right⟩⟩

end ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer
