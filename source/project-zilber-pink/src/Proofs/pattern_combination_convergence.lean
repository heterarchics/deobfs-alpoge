import Proofs.analytic_cover_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.F.pattern_combinatorics_and_projections

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

theorem existence_of_phi_good_function_structure (ρ : ℕ → ℂ) (h : ∀ᶠ m in good_element_structure_graded_factorization_step, ‖ρ m‖ ≤ 1) : ∃ st : ℂ, Tendsto ρ good_element_structure_graded_factorization_step (𝓝 st) := by
  obtain ⟨st, -, hst⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [h] with m hm
      simpa [Metric.mem_closedBall, dist_zero_right] using hm)
  refine ⟨st, ?_⟩
  rw [Ultrafilter.coe_map] at hst
  exact hst

def zeta_eval_pair (ℓ : ℕ) : valid_params_probabilistic_independence_bounds ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ => Fin.elim0
  κ := Fin.elim0
  c_is_nonzero := fun _ j => j.elim0
  tendsto_lambda_real_valued := tendsto_const_nhds

theorem trivial_pattern_satisfies_property {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair N ℓ) :
    good_sequence_properties T (zeta_eval_pair ℓ) S := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m hm x _
  exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hm _)).2 fun j => j.elim0

def pattern_component_projection {ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (N : ℕ) (i : Fin N) : π.W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.2.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def vec_concat {ℓ : ℕ} (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ good_element_structure_graded_factorization_step (𝓝 0)) : valid_params_probabilistic_independence_bounds ℓ where
  r := π₁.r + π₂.r + 1
  p := π₁.p + π₂.p
  lam m := Fin.append (Fin.append (π₁.lam m) (π₂.lam m)) (fun _ => μ m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  c_is_nonzero m j := by
    induction j using Fin.addCases with
    | left i => simpa [Fin.append_left] using π₁.c_is_nonzero m i
    | right i => simpa [Fin.append_right] using π₂.c_is_nonzero m i
  tendsto_lambda_real_valued := by
    rw [tendsto_pi_nhds]
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simpa [Fin.append_left] using tendsto_pi_nhds.1 π₁.tendsto_lambda_real_valued i
      | right i => simpa [Fin.append_left, Fin.append_right] using tendsto_pi_nhds.1 π₂.tendsto_lambda_real_valued i
    | right i => simpa [Fin.append_right] using hμ

section join

variable {N ℓ : ℕ} (π₁ π₂ : valid_params_probabilistic_independence_bounds ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ good_element_structure_graded_factorization_step (𝓝 0))

theorem combined_pattern_left (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (vec_concat π₁ π₂ μ hμ).nonunit_iff_valuation_lt_one m E (Fin.castAdd π₂.p j) = π₁.nonunit_iff_valuation_lt_one m E j := by
  simp [valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, vec_concat, Fin.append_left]

theorem combined_pattern_right (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (vec_concat π₁ π₂ μ hμ).nonunit_iff_valuation_lt_one m E (Fin.natAdd π₁.p j) = π₂.nonunit_iff_valuation_lt_one m E j := by
  simp [valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, vec_concat, Fin.append_right]

theorem combined_pattern_preserves_property (T : ℕ → ℝ) (S : finite_set_sequence_pair N ℓ) (h₁ : good_sequence_properties T π₁ S) (h₂ : good_sequence_properties T π₂ S) :
    good_sequence_properties T (vec_concat π₁ π₂ μ hμ) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have a := hm₁ x hx
  have b := hm₂ x hx
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left j => rw [combined_pattern_left]; exact (norm_le_pi_norm _ j).trans a
  | right j => rw [combined_pattern_right]; exact (norm_le_pi_norm _ j).trans b

def combined_to_left_projection : (vec_concat π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.castAdd π₂.r i)),
        fun j => w.2.1 (Fin.castAdd π₂.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def prod_to_second_projection : (vec_concat π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.natAdd π₁.r i)),
        fun j => w.2.1 (Fin.natAdd π₁.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def prod_to_first_component_eval : (vec_concat π₁ π₂ μ hμ).W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.1 (Fin.natAdd (π₁.r + π₂.r) (0 : Fin 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem arg_fst_composition (m : ℕ) (y : X N ℓ) :
    combined_to_left_projection π₁ π₂ μ hμ ((vec_concat π₁ π₂ μ hμ).arg m y) = π₁.arg m y := by
  simp only [combined_to_left_projection, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, valid_params_probabilistic_independence_bounds.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [vec_concat, Fin.append_left]
  · funext j
    exact combined_pattern_left π₁ π₂ μ hμ m y.2 j

theorem arg_snd_composition (m : ℕ) (y : X N ℓ) :
    prod_to_second_projection π₁ π₂ μ hμ ((vec_concat π₁ π₂ μ hμ).arg m y) = π₂.arg m y := by
  simp only [prod_to_second_projection, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, valid_params_probabilistic_independence_bounds.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [vec_concat, Fin.append_left, Fin.append_right]
  · funext j
    exact combined_pattern_right π₁ π₂ μ hμ m y.2 j

theorem arg_scalar_composition (m : ℕ) (y : X N ℓ) :
    prod_to_first_component_eval π₁ π₂ μ hμ ((vec_concat π₁ π₂ μ hμ).arg m y) = μ m := by
  simp only [prod_to_first_component_eval, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, valid_params_probabilistic_independence_bounds.arg]
  simp [vec_concat, Fin.append_right]

theorem analytic_comp_fst_projection {Φ : π₁.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (vec_concat π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

theorem analytic_comp_snd_projection {Φ : π₂.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (vec_concat π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

end join

theorem constants_and_coordinates_in_class_pattern_combinatorics_and_projections : ideal_geometry_conjectures.F.constants_and_coordinates_in_class_analytic_properties_cover_refinement := by
  intro N ℓ T hT S
  refine ⟨⟨zeta_eval_pair ℓ, fun _ => 1, trivial_pattern_satisfies_property T hT S, analyticAt_const, fun _ => 1, fun _ => one_ne_zero,
    ?_⟩, fun i => ⟨zeta_eval_pair ℓ, pattern_component_projection (zeta_eval_pair ℓ) N i, trivial_pattern_satisfies_property T hT S, (pattern_component_projection (zeta_eval_pair ℓ) N i).analyticAt 0,
    fun _ => 1, fun _ => one_ne_zero, ?_⟩⟩
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by
      simp [pattern_component_projection, valid_params_probabilistic_independence_bounds.arg]

theorem closure_under_scalar_mult_pattern_combinatorics_and_projections : ideal_geometry_conjectures.F.closure_under_scalar_mult_analytic_properties_cover_refinement := by
  intro N ℓ T _ S a f ⟨π, Φ, hA, hΦ, γ, hγ, h_main_implication_6⟩
  by_cases h0 : ∀ᶠ m in good_element_structure_graded_factorization_step, a m = 0
  · refine ⟨π, fun _ => 0, hA, analyticAt_const, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    filter_upwards [h0] with m hm x _
    exact Eventually.of_forall fun y => by simp [hm]
  · have kernel_nonzero : ∀ᶠ m in good_element_structure_graded_factorization_step, a m ≠ 0 := (Filter.hyperfilter ℕ).eventually_not.2 h0
    refine ⟨π, Φ, hA, hΦ, fun m => if a m = 0 then 1 else a m * γ m, fun m => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact one_ne_zero
      · exact mul_ne_zero h (hγ m)
    · filter_upwards [kernel_nonzero, h_main_implication_6] with m ham hm x hx
      refine (hm x hx).mono fun y hy => ?_
      simp only [if_neg ham] at hy ⊢
      rw [hy, mul_assoc]

theorem product_closure_property_elliptic_curve_torsion_height_bounds : ideal_geometry_conjectures.F.main_theorem_chain_1_elliptic_curve_torsion_height_bounds := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, h_symplectic_5, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, h_gamma_bound_11, hg⟩
  have hμ : Tendsto (fun _ : ℕ => (0 : ℂ)) good_element_structure_graded_factorization_step (𝓝 0) := tendsto_const_nhds
  refine ⟨vec_concat π₁ π₂ _ hμ, fun w => Φ₁ (combined_to_left_projection π₁ π₂ _ hμ w) * Φ₂ (prod_to_second_projection π₁ π₂ _ hμ w),
    combined_pattern_preserves_property π₁ π₂ _ hμ T S hA₁ hA₂,
    (analytic_comp_fst_projection π₁ π₂ _ hμ hΦ₁ _).mul (analytic_comp_snd_projection π₁ π₂ _ hμ hΦ₂ _),
    fun m => γ₁ m * γ₂ m, fun m => mul_ne_zero (h_symplectic_5 m) (h_gamma_bound_11 m), ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [arg_fst_composition, arg_snd_composition] at h1 h2 ⊢
  rw [h1, h2]
  ring

theorem sum_of_two_analytic_approximations {N ℓ : ℕ} (T : ℕ → ℝ) (S : finite_set_sequence_pair N ℓ) (f g : ℕ → X N ℓ → ℂ)
    (π₁ : valid_params_probabilistic_independence_bounds ℓ) (Φ₁ : π₁.W N → ℂ) (γ₁ : ℕ → ℂ) (π₂ : valid_params_probabilistic_independence_bounds ℓ) (Φ₂ : π₂.W N → ℂ) (γ₂ : ℕ → ℂ)
    (hA₁ : good_sequence_properties T π₁ S) (hA₂ : good_sequence_properties T π₂ S) (hΦ₁ : AnalyticAt ℂ Φ₁ 0) (hΦ₂ : AnalyticAt ℂ Φ₂ 0)
    (h_symplectic_5 : ∀ m, γ₁ m ≠ 0)
    (hf : is_pull_family S (fun m x => f m =ᶠ[𝓝 x] fun y => γ₁ m * Φ₁ (π₁.arg m y)))
    (hg : is_pull_family S (fun m x => g m =ᶠ[𝓝 x] fun y => γ₂ m * Φ₂ (π₂.arg m y)))
    (hle : ∀ᶠ m in good_element_structure_graded_factorization_step, ‖γ₂ m / γ₁ m‖ ≤ 1) :
    has_analytic_factorization T S (fun m x => f m x + g m x) := by
  obtain ⟨st, hst⟩ := existence_of_phi_good_function_structure _ hle
  have hμ : Tendsto (fun m => γ₂ m / γ₁ m - st) good_element_structure_graded_factorization_step (𝓝 0) := by
    simpa using hst.sub_const st
  refine ⟨vec_concat π₁ π₂ _ hμ, fun w => Φ₁ (combined_to_left_projection π₁ π₂ _ hμ w) +
      (st + prod_to_first_component_eval π₁ π₂ _ hμ w) * Φ₂ (prod_to_second_projection π₁ π₂ _ hμ w),
    combined_pattern_preserves_property π₁ π₂ _ hμ T S hA₁ hA₂,
    (analytic_comp_fst_projection π₁ π₂ _ hμ hΦ₁ _).add ((analyticAt_const.add ((prod_to_first_component_eval π₁ π₂ _ hμ).analyticAt 0)).mul
      (analytic_comp_snd_projection π₁ π₂ _ hμ hΦ₂ _)),
    γ₁, h_symplectic_5, ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [arg_fst_composition, arg_snd_composition, arg_scalar_composition] at h1 h2 ⊢
  rw [h1, h2]
  have e : γ₁ m * (γ₂ m / γ₁ m) = γ₂ m := by field_simp [h_symplectic_5 m]
  linear_combination (-Φ₂ (π₂.arg m y)) * e

theorem sum_closure_property_pattern_combinatorics_and_projections : ideal_geometry_conjectures.F.sum_closure_property_analytic_properties_cover_refinement := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, h_symplectic_5, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, h_gamma_bound_11, hg⟩
  by_cases hle : ∀ᶠ m in good_element_structure_graded_factorization_step, ‖γ₂ m / γ₁ m‖ ≤ 1
  · exact sum_of_two_analytic_approximations T S f g π₁ Φ₁ γ₁ π₂ Φ₂ γ₂ hA₁ hA₂ hΦ₁ hΦ₂ h_symplectic_5 hf hg hle
  · have hgt : ∀ᶠ m in good_element_structure_graded_factorization_step, ¬ ‖γ₂ m / γ₁ m‖ ≤ 1 := (Filter.hyperfilter ℕ).eventually_not.2 hle
    have hle' : ∀ᶠ m in good_element_structure_graded_factorization_step, ‖γ₁ m / γ₂ m‖ ≤ 1 := by
      filter_upwards [hgt] with m hm
      rw [not_le] at hm
      rw [← inv_div, norm_inv]
      exact inv_le_one_of_one_le₀ hm.le
    have e : (fun m x => f m x + g m x) = fun m x => g m x + f m x := by
      funext m x
      ring
    rw [e]
    exact sum_of_two_analytic_approximations T S g f π₂ Φ₂ γ₂ π₁ Φ₁ γ₁ hA₂ hA₁ hΦ₂ hΦ₁ h_gamma_bound_11 hg hf hle'

def indicator_vec {ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (v₂ : Fin ℓ → ℂ) (j : Fin π.p) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ∑ i, ((π.κ j i : ℚ) : ℂ) * v₂ i

def multiplication_operator {ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (N : ℕ) (v₂ : Fin ℓ → ℂ) : π.W N →L[ℂ] π.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (0, fun j => w.2.1 j * indicator_vec π v₂ j, 0)
      map_add' := fun a b => by ext <;> simp [add_mul]
      map_smul' := fun c w => by ext <;> simp [mul_assoc] }

theorem has_fderiv_exp_sum {ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π.p) :
    HasFDerivAt (fun E : Fin ℓ → ℂ => π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ i, ((π.κ j i : ℚ) : ℂ) * E i))
      (π.c m j • (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i, ((π.κ j i : ℚ) : ℂ) * E i) •
        ((2 * (Real.pi : ℂ) * Complex.I) • ∑ i, ((π.κ j i : ℚ) : ℂ) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i))) E := by
  have h1 : HasFDerivAt (fun E : Fin ℓ → ℂ => ∑ i, ((π.κ j i : ℚ) : ℂ) * E i)
      (∑ i, ((π.κ j i : ℚ) : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i) E :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℂ) i E).const_mul ((π.κ j i : ℚ) : ℂ)
  exact ((h1.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp).const_mul (π.c m j)

theorem arg_has_fderiv {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (y v : X N ℓ) :
    ∃ L : X N ℓ →L[ℂ] π.W N, HasFDerivAt (π.arg m) L y ∧
      L v = (0, fun j => π.nonunit_iff_valuation_lt_one m y.2 j * indicator_vec π v.2 j, v.1) := by
  have norm_sq_eq_4 := hasFDerivAt_pi.2 (has_fderiv_exp_sum π m y.2)
  have h_has_fderiv_2 : HasFDerivAt (π.nonunit_iff_valuation_lt_one m) _ y.2 :=
    norm_sq_eq_4.congr_of_eventuallyEq (Eventually.of_forall fun E => by funext j; rfl)
  have hL := (hasFDerivAt_const (π.lam m) y).prodMk
    ((h_has_fderiv_2.comp y hasFDerivAt_snd).prodMk hasFDerivAt_fst)
  have hL' : HasFDerivAt (π.arg m) _ y :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  refine ⟨_, hL', ?_⟩
  refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) (by simp))
  simp [valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, exp_decay_factor, indicator_vec]
  ring

theorem continuous_arg_map {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨L, hL, -⟩ := arg_has_fderiv π m y 0
    exact hL.continuousAt

theorem arg_small_eventually {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair N ℓ) (π : valid_params_probabilistic_independence_bounds ℓ)
    (hB : Base T S) (hA : good_sequence_properties T π S) (ε : ℝ) (hε : 0 < ε) :
    is_pull_family S (fun m x => ‖π.arg m x‖ < ε) := by
  obtain ⟨η, hη, hB⟩ := hB
  have h1 : ∀ᶠ m in good_element_structure_graded_factorization_step, T m ^ (-η) < ε :=
    ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ m in good_element_structure_graded_factorization_step, T m ^ (-(1 : ℝ)) < ε :=
    ((tendsto_rpow_neg_atTop one_pos).comp hT).eventually (gt_mem_nhds hε)
  have h3 : ∀ᶠ m in good_element_structure_graded_factorization_step, ‖π.lam m‖ < ε := by
    have := (Metric.tendsto_nhds.1 π.tendsto_lambda_real_valued) ε hε
    simpa [dist_zero_right] using this
  filter_upwards [h1, h2, h3, hB, hA 1] with m a b c d e x hx
  simp only [valid_params_probabilistic_independence_bounds.arg, Prod.norm_mk]
  exact max_lt c (max_lt (lt_of_le_of_lt (e x hx) b) (lt_of_le_of_lt (d x hx) a))

theorem arg_add_decomposition {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (y v : X N ℓ) :
    ((0, 0, v.1) : π.W N) + multiplication_operator π N v.2 (π.arg m y) =
      (0, fun j => π.nonunit_iff_valuation_lt_one m y.2 j * indicator_vec π v.2 j, v.1) := by
  ext <;> simp [multiplication_operator, valid_params_probabilistic_independence_bounds.arg]

theorem arg_shift_analytic {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (Φ : π.W N → ℂ) (hΦ : AnalyticAt ℂ Φ 0) (v : X N ℓ) :
    AnalyticAt ℂ (fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + multiplication_operator π N v.2 w)) 0 :=
  (ContinuousLinearMap.analyticAt_bilinear (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)) _).comp
    (hΦ.fderiv.prod (analyticAt_const.add ((multiplication_operator π N v.2).analyticAt 0)))

theorem f_main_structural : ideal_geometry_conjectures.F.closure_under_fderiv := by
  intro N ℓ T hT S f hB ⟨π, Φ, hA, hΦ, γ, hγ, h_main_implication_6⟩ v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℂ Φ) 0 hΦ
  refine ⟨π, fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + multiplication_operator π N v.2 w), hA,
    arg_shift_analytic π Φ hΦ v, γ, hγ, ?_⟩
  filter_upwards [h_main_implication_6, arg_small_eventually T hT S π hB hA ε hε] with m hm hs x hx
  have hxV : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ Φ (π.arg m y) :=
    (continuous_arg_map π m).continuousAt.preimage_mem_nhds
      ((isOpen_analyticAt ℂ Φ).mem_nhds (hball (by simpa using hs x hx)))
  filter_upwards [(hm x hx).fderiv (𝕜 := ℂ), hxV] with y h1 h2
  obtain ⟨L, hL, h_fderiv_dot⟩ := arg_has_fderiv π m y v
  have hg : HasFDerivAt (fun y => γ m * Φ (π.arg m y))
      (γ m • (fderiv ℂ Φ (π.arg m y)).comp L) y :=
    (h2.differentiableAt.hasFDerivAt.comp y hL).const_mul (γ m)
  rw [h1, hg.fderiv, arg_add_decomposition, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    h_fderiv_dot, smul_eq_mul]

end

end ideal_geometry_conjectures.F.pattern_combinatorics_and_projections
