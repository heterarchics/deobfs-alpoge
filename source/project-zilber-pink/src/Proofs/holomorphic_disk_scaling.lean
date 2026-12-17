import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem norm_scaled_complex_lt {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    ‖(r : ℂ) * t‖ < r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have : ‖t‖ < 1 := by simpa using ht
  nlinarith [norm_nonneg t]

private theorem scaled_complex_in_unit_ball {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (norm_scaled_complex_lt hr ht).trans_le hr1

private theorem holomorphic_preserved_under_disk_scaling {κ : Type} {f : ℂ → κ → ℂ} (hf : smooth_decay_condition f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    smooth_decay_condition fun t => f ((r : ℂ) * t) := by
  intro i
  exact (hf i).comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn)
    (fun t ht => scaled_complex_in_unit_ball hr hr1 ht)

private theorem property_n_preserved_under_disk_scaling {κ : Type} {n : ℕ} {f : ℂ → κ → ℂ} (hf : is_algebraically_dependent n f) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : is_algebraically_dependent n fun t => f ((r : ℂ) * t) := by
  intro j
  obtain ⟨P, hP, h⟩ := hf j
  exact ⟨P, hP, fun t ht => h _ (scaled_complex_in_unit_ball hr hr1 ht)⟩

private theorem tau_property_preserved_under_disk_scaling {τ : ℂ → triplet_structure g} (hτ : is_good_embedding_p_adic_galois_framework τ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    is_good_embedding_p_adic_galois_framework fun t => τ ((r : ℂ) * t) := by
  obtain ⟨non_splitting_chain, hs, t₁, ht₁, kernel_nonzero⟩ := hτ
  refine ⟨holomorphic_preserved_under_disk_scaling (f := matrix_eq_entrywise τ) non_splitting_chain hr hr1, fun t ht => hs _ (scaled_complex_in_unit_ball hr hr1 ht), ?_⟩
  by_contra hc
  push Not at hc
  apply kernel_nonzero
  ext a b
  have han : AnalyticOnNhd ℂ (fun t => τ t a b) (Metric.ball 0 1) :=
    (non_splitting_chain (a, b)).analyticOnNhd Metric.isOpen_ball
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun t => τ t a b) =ᶠ[nhds 0] fun _ => τ 0 a b := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
    have hmem : (r : ℂ)⁻¹ * t ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [mem_ball_zero_iff] at ht
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact ht
    have := hc _ hmem
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul, mul_zero] at this
    rw [this]
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) homogeneous_form_eval_diophantine_approximation_main_2 ht₁

private theorem component_differentiable_on_ball {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → triplet_structure g} (hτ : smooth_decay_condition (matrix_eq_entrywise τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ symm_implies g) (i : separating_model_data g M) :
    DifferentiableOn ℂ (fun t => rational_theta_series M (τ t) i) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun t => (fun a b => τ t a b : Fin g → Fin g → ℂ)) (Metric.ball 0 1) :=
    differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => hτ (a, b)
  exact (hb.jet_implies i).comp h1 (fun t ht => hs t ht)

private theorem composition_differentiable_on_ball {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → triplet_structure g} (hτ : smooth_decay_condition (matrix_eq_entrywise τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ symm_implies g) {f : triplet_structure g → ℂ} (hf : f ∈ F.theta_specialization (rational_theta_series M)) :
    DifferentiableOn ℂ (fun t => f (τ t)) (Metric.ball 0 1) := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  have hφ := component_differentiable_on_ball hb hτ hs
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hφ i)

private theorem identity_theorem_on_ball {f₁ f₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1)) (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t * f₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, f₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₁, ht₁, hf₁⟩, t₂, ht₂, hf₂⟩ := hc
  have ha₁ := h₁.analyticOnNhd Metric.isOpen_ball
  have ha₂ := h₂.analyticOnNhd Metric.isOpen_ball
  have homogeneous_form_eval_diophantine_approximation_main_2 : f₂ =ᶠ[nhds t₁] 0 := by
    filter_upwards [(ha₁ t₁ ht₁).continuousAt.eventually_ne hf₁, Metric.isOpen_ball.mem_nhds ht₁]
      with t ht ht'
    exact (mul_eq_zero.1 (h t ht')).resolve_left ht
  exact hf₂ (ha₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    ht₁ homogeneous_form_eval_diophantine_approximation_main_2 ht₂)

private theorem subgroup_coset_countable (Γ : Subgroup (multiplicative_submultiplicative g)) (p : triplet_structure g) : (jet_universe_contains_special_set Γ {p}).Countable := by
  have : Countable (matrix_over g ℤ) := inferInstanceAs (Countable (fin_g_coproduct g → fin_g_coproduct g → ℤ))
  refine (Set.countable_range fun γ : multiplicative_submultiplicative g => multiplicative_action_instance γ.1 p).mono ?_
  rintro _ ⟨γ, -, _, rfl, rfl⟩
  exact ⟨γ, rfl⟩

private theorem image_of_unit_ball_under_tau_uncountable {τ : ℂ → triplet_structure g} (hτ : is_good_embedding_p_adic_galois_framework τ) :
    ¬ (τ '' Metric.ball 0 1).Countable := by
  obtain ⟨non_splitting_chain, -, t₁, ht₁, kernel_nonzero⟩ := hτ
  obtain ⟨a, b, hab⟩ : ∃ a b, τ t₁ a b ≠ τ 0 a b := by
    by_contra h
    push Not at h
    exact kernel_nonzero (Matrix.ext h)
  intro h_factorization_13
  set φ : ℂ → ℝ := fun t => ‖τ t a b - τ 0 a b‖ with hφ
  have hcont : ContinuousOn φ (Metric.ball 0 1) :=
    (((non_splitting_chain (a, b)).continuousOn).sub continuousOn_const).norm
  have hconn : IsPreconnected (φ '' Metric.ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ hcont
  have hc' : (φ '' Metric.ball 0 1).Countable := by
    have : φ '' Metric.ball 0 1 = (fun x : triplet_structure g => ‖x a b - τ 0 a b‖) '' (τ '' Metric.ball 0 1) := by
      rw [Set.image_image]
    rw [this]
    exact h_factorization_13.image _
  have hpos : 0 < φ t₁ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have h_card_icc : Set.Icc 0 (φ t₁) ⊆ φ '' Metric.ball 0 1 :=
    hconn.Icc_subset ⟨0, Metric.mem_ball_self one_pos, by simp [hφ]⟩ ⟨t₁, ht₁, rfl⟩
  have h0 := MeasureTheory.measure_mono_null h_card_icc (hc'.measure_zero MeasureTheory.volume)
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

private theorem vanishing_set_contained_in_ambient {M : ℕ} {Y Z : Set (triplet_structure g)} (one_point_weighted_sum_probabilistic_independence_bounds : F.ring_like_structure_on_relation (symm_implies g) (F.theta_specialization (rational_theta_series M)) Z)
    (map_eq_target : Y ⊆ Z) :
    {x ∈ symm_implies g | ∀ f ∈ F.theta_specialization (rational_theta_series M), (∀ y ∈ Y, f y = 0) → f x = 0} ⊆ Z := by
  obtain ⟨T, hT, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  intro x hx
  exact ⟨hx.1, fun f hf => hx.2 f (hT hf) fun y hy => (map_eq_target hy).2 f hf⟩

end matrix_quadratic_form_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_composition_chain_theorem : matrix_quadratic_form_bounds.symplectic_action_axiom → matrix_quadratic_form_bounds.galois_gl_finite_fiber → matrix_quadratic_form_bounds.axiom_dimension_formula → matrix_quadratic_form_bounds.differential_order → matrix_quadratic_form_bounds.m_property → matrix_quadratic_form_bounds.primality_on_support → matrix_quadratic_form_bounds.F.adjoin_range_T → matrix_quadratic_form_bounds.F.subharmonic_constancy → matrix_quadratic_form_bounds.F.domain_regular_axiom → matrix_quadratic_form_bounds.F.height_bound_implications → matrix_quadratic_form_bounds.spec_condition_b → matrix_quadratic_form_bounds.analytic_diophantine_approximation → matrix_quadratic_form_bounds.iterated_tower_bounds := by
  intro hL2 _ lie_decomp hA2 exists_reduction_family_2 h_bound_93 hK1 hK2 k_div_r_nonneg hN1 f_3 analytic_approx_3 g M 𝒯 h_covering_param analytic_bound V 𝔥 N v τ w hV h_intro_b hw hw1 hw0
    h_vf_bound hadm h_half_dim hτ
  have h_zero_in_ball_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hps : τ 0 ∈ matrix_quadratic_form_bounds.symm_implies g := h_intro_b.2.1 0 h_zero_in_ball_2
  obtain ⟨c, c', η, -, -, -, -, -, hbase⟩ := h_covering_param.2.2
  have hA := hA2 g M 𝒯 h_covering_param
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (hA.2.2.2.1 (τ 0) hps)
  have hcont : ContinuousAt (fun t => matrix_quadratic_form_bounds.rational_theta_series M (τ t) c₀) 0 :=
    ((matrix_quadratic_form_bounds.component_differentiable_on_ball hbase h_intro_b.1 h_intro_b.2.1 c₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds h_zero_in_ball_2)).continuousAt
  obtain ⟨ε, hε, h_eventually_ne_2⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne hc₀)
  set r : ℝ := min ε 1 with h_r_def
  have hr : 0 < r := lt_min hε one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set τ₁ : ℂ → matrix_quadratic_form_bounds.triplet_structure g := fun t => τ ((r : ℂ) * t) with hτ₁
  set w₁ : ℂ → matrix_quadratic_form_bounds.indexed_function g ℂ := fun t => w ((r : ℂ) * t) with hw₁
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht => matrix_quadratic_form_bounds.scaled_complex_in_unit_ball hr hr1 ht
  have h0 : τ₁ 0 = τ 0 := by simp [hτ₁]
  have h_good_embedding : matrix_quadratic_form_bounds.is_good_embedding_p_adic_galois_framework τ₁ := matrix_quadratic_form_bounds.tau_property_preserved_under_disk_scaling h_intro_b hr hr1
  have h_left_ne_zero : ∀ t ∈ Metric.ball (0 : ℂ) 1, matrix_quadratic_form_bounds.rational_theta_series M (τ₁ t) c₀ ≠ 0 := by
    intro t ht
    refine h_eventually_ne_2 ?_
    rw [dist_zero_right]
    exact (matrix_quadratic_form_bounds.norm_scaled_complex_lt hr ht).trans_le (min_le_left _ _)
  obtain ⟨𝔩, h_dom, hws, obtained_val⟩ := analytic_bound τ₁ c₀ h_good_embedding h_left_ne_zero
  rw [h0] at h_dom hws obtained_val
  have h_preserved := analytic_approx_3 g 𝔥 𝔩 N v τ₁ w₁ h_good_embedding.1 (matrix_quadratic_form_bounds.holomorphic_preserved_under_disk_scaling hw hr hr1) (matrix_quadratic_form_bounds.property_n_preserved_under_disk_scaling hw1 hr hr1)
    (by simpa [hw₁] using hw0) h_vf_bound (by rwa [h0]) (by rwa [h0])
    (fun t ht => by rw [h0]; exact ⟨hws t ht, (hτ _ (hmem t ht)).2⟩)
  rw [h0] at h_preserved
  set Y : Set (matrix_quadratic_form_bounds.triplet_structure g) := τ₁ '' Metric.ball 0 1 with hY
  set W : Set (matrix_quadratic_form_bounds.triplet_structure g) :=
    {x ∈ matrix_quadratic_form_bounds.symm_implies g | ∀ f ∈ matrix_quadratic_form_bounds.F.theta_specialization (matrix_quadratic_form_bounds.rational_theta_series M), (∀ y ∈ Y, f y = 0) → f x = 0} with hW
  have infimum_related_value := exists_reduction_family_2 g M 𝒯 h_covering_param
  have hYX : Y ⊆ matrix_quadratic_form_bounds.symm_implies g := by
    rintro _ ⟨t, ht, rfl⟩
    exact h_good_embedding.2.1 t ht
  have hYW : Y ⊆ W := fun y hy => ⟨hYX hy, fun f _ hf => hf y hy⟩
  have h_zero_in_y : τ 0 ∈ Y := ⟨0, h_zero_in_ball_2, h0⟩
  have hpW : τ 0 ∈ W := hYW h_zero_in_y
  have h_irreducible_dim3 : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (matrix_quadratic_form_bounds.symm_implies g) (matrix_quadratic_form_bounds.F.theta_specialization (matrix_quadratic_form_bounds.rational_theta_series M)) W := by
    refine (hK2 _ _ _ _ _ infimum_related_value).1 Y hYX ⟨_, h_zero_in_y⟩ ?_
    intro f hf f' hf' hff'
    have hd := matrix_quadratic_form_bounds.composition_differentiable_on_ball hbase h_good_embedding.1 h_good_embedding.2.1 hf
    have hd' := matrix_quadratic_form_bounds.composition_differentiable_on_ball hbase h_good_embedding.1 h_good_embedding.2.1 hf'
    rcases matrix_quadratic_form_bounds.identity_theorem_on_ball hd hd' (fun t ht => hff' _ ⟨t, ht, rfl⟩) with h | h
    · left
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    · right
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
  have hWV : W ⊆ V := matrix_quadratic_form_bounds.vanishing_set_contained_in_ambient hV (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hτ _ (hmem t ht)).1)
  obtain ⟨infimum_bound, teich_dim_eq⟩ := k_div_r_nonneg _ _ _ _ _ infimum_related_value
  have hprime := ((hK2 _ _ _ _ _ infimum_related_value).2 c₀).1 W h_irreducible_dim3 ⟨_, hpW, hc₀⟩
  have h_applied_21 := teich_dim_eq W c₀ h_irreducible_dim3 ⟨_, hpW, hc₀⟩
  set a := matrix_quadratic_form_bounds.F.dim (matrix_quadratic_form_bounds.symm_implies g) (matrix_quadratic_form_bounds.F.theta_specialization (matrix_quadratic_form_bounds.rational_theta_series M)) W with ha
  have log_height_rational_bound : matrix_quadratic_form_bounds.is_algebraically_dependent a fun t => matrix_quadratic_form_bounds.growth_factor_growth_sequence_moments M c₀ (τ₁ t) := by
    intro j
    have hnot : ¬ matrix_quadratic_form_bounds.F.faithful_variable_substitution (matrix_quadratic_form_bounds.F.affine_substitution (matrix_quadratic_form_bounds.rational_theta_series M) c₀ W) j := by
      intro hind
      have := ((hK1 _ _ hprime.1).1 (a + 1)).2 ⟨j, hind⟩
      omega
    simp only [matrix_quadratic_form_bounds.F.faithful_variable_substitution, not_forall] at hnot
    obtain ⟨R, h_aux_result_3, hR⟩ := hnot
    refine ⟨R, hR, fun t ht => ?_⟩
    have hx : matrix_quadratic_form_bounds.F.proportional_entries_from (matrix_quadratic_form_bounds.rational_theta_series M) c₀ (τ₁ t) ∈
        matrix_quadratic_form_bounds.F.proportional_entries_from (matrix_quadratic_form_bounds.rational_theta_series M) c₀ '' {x ∈ W | matrix_quadratic_form_bounds.rational_theta_series M x c₀ ≠ 0} :=
      ⟨τ₁ t, ⟨hYW ⟨t, ht, rfl⟩, h_left_ne_zero t ht⟩, rfl⟩
    have := (MvPolynomial.mem_vanishingIdeal_iff.1 h_aux_result_3) _ hx
    simpa [MvPolynomial.aeval_rename, matrix_quadratic_form_bounds.F.proportional_entries_from, matrix_quadratic_form_bounds.growth_factor_growth_sequence_moments, Function.comp_def] using this
  have h_log_height_bound_13 := obtained_val _ a h_preserved log_height_rational_bound
  obtain ⟨witness_action, hadm₂, h_sub_result, -, lattice_bound⟩ := (lie_decomp g (τ 0)).2.2.1 𝔩 h_dom
  have h_diff_on := ((lie_decomp g (τ 0)).2.1 𝔥 hadm).2.2.2.2.2 h_half_dim.le
  rw [← h_diff_on] at lattice_bound
  have hle : matrix_quadratic_form_bounds.product_height witness_action (τ 0) ≤ matrix_quadratic_form_bounds.sd (τ 0) + a := by omega
  obtain ⟨h_obtain_witness, term_exestw, -⟩ := (lie_decomp g (τ 0)).2.1 witness_action hadm₂
  obtain ⟨hS₂, h_exists_29⟩ := (h_bound_93 g M 𝒯 h_covering_param).1 witness_action (τ 0) h_obtain_witness
  have m0_last_cond : ∀ x : matrix_quadratic_form_bounds.triplet_structure g, matrix_quadratic_form_bounds.multiplicative_action_instance (1 : matrix_quadratic_form_bounds.multiplicative_submultiplicative g).1 x = x := by
    intro x
    rw [(hL2 g).1]
    simpa [matrix_quadratic_form_bounds.omega_is_good] using ((hL2 g).2.2.1 x).1
  have w_in_orbit : W ⊆ matrix_quadratic_form_bounds.jet_universe_contains_special_set (matrix_quadratic_form_bounds.lift_matrix_invariance g M) (matrix_quadratic_form_bounds.shifted_set witness_action (τ 0)) := matrix_quadratic_form_bounds.vanishing_set_contained_in_ambient hS₂.1 (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨1, (matrix_quadratic_form_bounds.lift_matrix_invariance g M).one_mem, τ₁ t, ?_, (m0_last_cond _).symm⟩
    rw [← term_exestw]
    exact h_sub_result (hws t ht))
  have third_component_3 : matrix_quadratic_form_bounds.schneider_transcendence_height (matrix_quadratic_form_bounds.lift_matrix_invariance g M) (matrix_quadratic_form_bounds.jet_universe_contains_special_set (matrix_quadratic_form_bounds.lift_matrix_invariance g M) (matrix_quadratic_form_bounds.shifted_set witness_action (τ 0))) :=
    ((f_3 g M 𝒯 h_covering_param).1 _).2 ⟨witness_action, τ 0, hadm₂, rfl⟩
  have hmono := (hN1 _ _ _ infimum_bound).2.2.2.1
  obtain ⟨h_obtained_4, h_remainder, -⟩ := (lie_decomp g (τ 0)).2.2.2 hps
  obtain ⟨hO, -⟩ := (h_bound_93 g M 𝒯 h_covering_param).1 ⊥ (τ 0) h_obtained_4
  rw [h_remainder] at hO
  have h_intro_var_13 : matrix_quadratic_form_bounds.jet_universe_contains_special_set (matrix_quadratic_form_bounds.lift_matrix_invariance g M) {τ 0} ⊆ W := by
    rintro x ⟨γ, hγ, y, rfl, rfl⟩
    rw [← hA.2.2.2.2.2.1 W h_irreducible_dim3.1]
    exact ⟨γ, hγ, τ 0, hpW, rfl⟩
  have h_identity_fixes_period : matrix_quadratic_form_bounds.jet_universe_contains_special_set (matrix_quadratic_form_bounds.lift_matrix_invariance g M) {τ 0} ≠ W := by
    intro h_intro_4
    exact matrix_quadratic_form_bounds.image_of_unit_ball_under_tau_uncountable h_good_embedding
      (((matrix_quadratic_form_bounds.subgroup_coset_countable _ _).mono (h_intro_4 ▸ hYW)))
  have a_ge_one : 1 ≤ a := by
    have := ((hN1 _ _ _ infimum_bound).2.2.2.2 _ hO).2 W h_irreducible_dim3 (ssubset_of_subset_of_ne h_intro_var_13 h_identity_fixes_period)
    omega
  refine ⟨W, h_irreducible_dim3, hpW, hWV, a_ge_one, fun x hx => ?_⟩
  obtain ⟨h_cover_4, -, -⟩ := (f_3 g M 𝒯 h_covering_param).2.2 x hx.1
  obtain ⟨-, h_tau_bound_4, -⟩ := (f_3 g M 𝒯 h_covering_param).2.2 (τ 0) hps
  have h1 := hmono _ _ (h_cover_4.2 ⟨third_component_3, w_in_orbit hx⟩)
  have h2 : matrix_quadratic_form_bounds.F.dim (matrix_quadratic_form_bounds.symm_implies g) (matrix_quadratic_form_bounds.F.theta_specialization (matrix_quadratic_form_bounds.rational_theta_series M)) (matrix_quadratic_form_bounds.neighborhood_set_construction M (τ 0)) = matrix_quadratic_form_bounds.sd (τ 0) := h_tau_bound_4
  have h3 : matrix_quadratic_form_bounds.F.dim (matrix_quadratic_form_bounds.symm_implies g) (matrix_quadratic_form_bounds.F.theta_specialization (matrix_quadratic_form_bounds.rational_theta_series M)) (matrix_quadratic_form_bounds.jet_universe_contains_special_set (matrix_quadratic_form_bounds.lift_matrix_invariance g M) (matrix_quadratic_form_bounds.shifted_set witness_action (τ 0))) =
      matrix_quadratic_form_bounds.product_height witness_action (τ 0) := h_exists_29
  omega
