import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace linear_form_residual_and_density

variable {n : ℕ}

def linear_map_preserves_reduction (a ξ : complex_vector_main_multivariable_approximation (n + 1)) : ℂ := ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)

def origin_point : complex_vector_main_multivariable_approximation (n + 1) := Pi.single 0 1

lemma eval_finsupp_additive (a ξ : complex_vector_main_multivariable_approximation (n + 1)) (t : ℂ) : linear_map_preserves_reduction a (ξ + t • origin_point) = linear_map_preserves_reduction a ξ + t := by
  simp [linear_map_preserves_reduction, origin_point, Fin.succ_ne_zero]
  ring

lemma norm_of_first_basis_vector (t : ℂ) : ‖t • (origin_point : complex_vector_main_multivariable_approximation (n + 1))‖ = ‖t‖ := by
  rw [norm_smul, origin_point, Pi.norm_single, norm_one, mul_one]

lemma linear_form_differentiable_linear_form_residual_and_density (a : complex_vector_main_multivariable_approximation (n + 1)) : Differentiable ℂ (linear_map_preserves_reduction a) := by
  unfold linear_map_preserves_reduction
  fun_prop

lemma linear_form_continuous_linear_form_residual_and_density (a : complex_vector_main_multivariable_approximation (n + 1)) : Continuous (linear_map_preserves_reduction a) := (linear_form_differentiable_linear_form_residual_and_density a).continuous

lemma zero_set_dense_in_open (a : complex_vector_main_multivariable_approximation (n + 1)) {O : Set (complex_vector_main_multivariable_approximation (n + 1))} (hO : IsOpen O) {ξ : complex_vector_main_multivariable_approximation (n + 1)}
    (hξ : ξ ∈ O) : ξ ∈ closure {η ∈ O | linear_map_preserves_reduction a η ≠ 0} := by
  have ht : Tendsto (fun t : ℂ => ξ + t • (origin_point : complex_vector_main_multivariable_approximation (n + 1))) (𝓝[≠] 0) (𝓝 ξ) := by
    have hc : Continuous (fun t : ℂ => ξ + t • (origin_point : complex_vector_main_multivariable_approximation (n + 1))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ξ + t • origin_point ∈ O := ht.eventually (hO.mem_nhds hξ)
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ -linear_map_preserves_reduction a ξ := by
    by_cases h : linear_map_preserves_reduction a ξ = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [h] using ht
    · exact (eventually_ne_nhds (by intro h'; apply h; linear_combination h')).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [h1, h2] with t h1 h2
  refine ⟨h1, ?_⟩
  rw [eval_finsupp_additive]
  intro h
  exact h2 (by linear_combination h)

lemma continuous_vanishing_on_dense_zero_set (a : complex_vector_main_multivariable_approximation (n + 1)) {O : Set (complex_vector_main_multivariable_approximation (n + 1))} (hO : IsOpen O)
    {G : complex_vector_main_multivariable_approximation (n + 1) → ℂ} (hG : ContinuousOn G O) (h0 : ∀ η ∈ O, linear_map_preserves_reduction a η ≠ 0 → G η = 0)
    {ξ : complex_vector_main_multivariable_approximation (n + 1)} (hξ : ξ ∈ O) : G ξ = 0 := by
  have hc : ContinuousWithinAt G {η ∈ O | linear_map_preserves_reduction a η ≠ 0} ξ := (hG ξ hξ).mono (sep_subset _ _)
  have hm := hc.mem_closure_image (zero_set_dense_in_open a hO hξ)
  have hsub : G '' {η ∈ O | linear_map_preserves_reduction a η ≠ 0} ⊆ {0} := by
    rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
    exact h0 η h1 h2
  simpa using closure_mono hsub hm

lemma exp_log_asymptotic_bound (a : complex_vector_main_multivariable_approximation (n + 1)) {ξ : complex_vector_main_multivariable_approximation (n + 1)} (hl : linear_map_preserves_reduction a ξ = 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ z in 𝓝 ξ, ‖linear_map_preserves_reduction a z‖ < ρ / 4 ∧ dist z ξ < ρ / 4 := by
  have ht := (linear_form_continuous_linear_form_residual_and_density a).tendsto ξ
  rw [hl] at ht
  have h1 : ∀ᶠ z in 𝓝 ξ, ‖linear_map_preserves_reduction a z‖ < ρ / 4 := by
    have := ht.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  exact h1.and (Metric.ball_mem_nhds ξ (by positivity))

lemma perturbation_in_ball (a z ξ : complex_vector_main_multivariable_approximation (n + 1)) {ρ : ℝ} (h_l_zero : ‖linear_map_preserves_reduction a z‖ < ρ / 4) (det_nonzero_2 : dist z ξ < ρ / 4)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (ρ / 2)) : z + (t - linear_map_preserves_reduction a z) • origin_point ∈ ball ξ ρ := by
  rw [mem_ball, dist_eq_norm] at *
  rw [sub_zero] at ht
  calc ‖z + (t - linear_map_preserves_reduction a z) • origin_point - ξ‖ = ‖(z - ξ) + (t - linear_map_preserves_reduction a z) • origin_point‖ := by congr 1; abel
    _ ≤ ‖z - ξ‖ + ‖t - linear_map_preserves_reduction a z‖ := by rw [← norm_of_first_basis_vector (n := n)]; exact norm_add_le          _ _
    _ ≤ ‖z - ξ‖ + (‖t‖ + ‖linear_map_preserves_reduction a z‖) := by gcongr; exact norm_sub_le _ _
    _ < ρ / 4 + (ρ / 2 + ρ / 4) := by gcongr
    _ = ρ := by ring

lemma linear_form_surjection (a z : complex_vector_main_multivariable_approximation (n + 1)) (t : ℂ) : linear_map_preserves_reduction a (z + (t - linear_map_preserves_reduction a z) • origin_point) = t := by
  rw [eval_finsupp_additive]; ring

lemma perturbation_map_differentiable (a z : complex_vector_main_multivariable_approximation (n + 1)) :
    Differentiable ℂ (fun t : ℂ => z + (t - linear_map_preserves_reduction a z) • (origin_point : complex_vector_main_multivariable_approximation (n + 1))) := by
  fun_prop

lemma log_sup_main_estimate (a : complex_vector_main_multivariable_approximation (n + 1)) {O : Set (complex_vector_main_multivariable_approximation (n + 1))} (hO : IsOpen O)
    {h : complex_vector_main_multivariable_approximation (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, linear_map_preserves_reduction a η = 0 → h η = 0)
    {ξ : complex_vector_main_multivariable_approximation (n + 1)} (hξ : ξ ∈ O) :
    ∃ r > 0, ∃ M : ℝ, ∀ z ∈ ball ξ r ∩ {η ∈ O | linear_map_preserves_reduction a η ≠ 0}, ‖h z / linear_map_preserves_reduction a z‖ ≤ M := by
  have hc : ContinuousAt h ξ := hd.continuousOn.continuousAt (hO.mem_nhds hξ)
  by_cases hl : linear_map_preserves_reduction a ξ = 0
  · obtain ⟨R, hR, h_o_exists⟩ := Metric.isOpen_iff.mp hO ξ hξ
    obtain ⟨R', hR', h_continuous_ball⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    set ρ := min R R' with h_rho_def_3
    have hρ : 0 < ρ := lt_min hR hR'
    have hball : ∀ w ∈ ball ξ ρ, w ∈ O ∧ ‖h w‖ ≤ 1 := by
      intro w hw
      refine ⟨h_o_exists (ball_subset_ball (min_le_left _ _) hw), ?_⟩
      have := h_continuous_ball (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _))
      rw [dist_eq_norm, hz ξ hξ hl, sub_zero] at this
      exact this.le
    obtain ⟨r, hr, computable_bound_existence_established⟩ := Metric.eventually_nhds_iff_ball.mp (exp_log_asymptotic_bound a hl hρ)
    refine ⟨r, hr, 1 / (ρ / 2), fun z hz' => ?_⟩
    obtain ⟨h_l_zero, det_nonzero_2⟩ := computable_bound_existence_established z hz'.1
    set φ : ℂ → ℂ := fun t => h (z + (t - linear_map_preserves_reduction a z) • origin_point) with hφ
    have hmem := fun t (ht : t ∈ ball (0 : ℂ) (ρ / 2)) => perturbation_in_ball a z ξ h_l_zero det_nonzero_2 ht
    have h_phi_6 : DifferentiableOn ℂ φ (ball 0 (ρ / 2)) :=
      (hd.mono (fun w hw => (hball w hw).1)).comp (perturbation_map_differentiable a z).differentiableOn hmem
    have phi_bound : φ 0 = 0 := by
      apply hz _ (hball _ (hmem 0 (mem_ball_self (by positivity)))).1
      exact linear_form_surjection a z 0
    have hmaps : MapsTo φ (ball 0 (ρ / 2)) (closedBall (φ 0) 1) := by
      intro t ht
      rw [mem_closedBall, phi_bound, dist_zero_right]
      exact (hball _ (hmem t ht)).2
    have opaque_X_property_from_group_data : linear_map_preserves_reduction a z ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.norm_dslope_le_div_of_mapsTo_ball h_phi_6 hmaps opaque_X_property_from_group_data
    rw [dslope_of_ne _ hz'.2.2, slope_def_module, phi_bound, sub_zero, sub_zero] at key
    have h_phi_prop_3 : φ (linear_map_preserves_reduction a z) = h z := by simp [hφ]
    rw [h_phi_prop_3, smul_eq_mul, inv_mul_eq_div] at key
    exact key
  · have hq : ContinuousAt (fun η => h η / linear_map_preserves_reduction a η) ξ := hc.div (linear_form_continuous_linear_form_residual_and_density a).continuousAt hl
    have aeval_height_bound_height_valuation_bounds : ∀ᶠ z in 𝓝 ξ, ‖h z / linear_map_preserves_reduction a z‖ < ‖h ξ / linear_map_preserves_reduction a ξ‖ + 1 :=
      hq.norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨r, hr, computable_bound_existence_established⟩ := Metric.eventually_nhds_iff_ball.mp aeval_height_bound_height_valuation_bounds
    exact ⟨r, hr, _, fun z hz' => (computable_bound_existence_established z hz'.1).le⟩

lemma factor_through_linear_form (lin_diff_eq : covering_analytic_extension) (a : complex_vector_main_multivariable_approximation (n + 1)) {O : Set (complex_vector_main_multivariable_approximation (n + 1))} (hO : IsOpen O)
    {h : complex_vector_main_multivariable_approximation (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, linear_map_preserves_reduction a η = 0 → h η = 0) :
    ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = linear_map_preserves_reduction a η * G η := by
  have h_q_in_omega_set : DifferentiableOn ℂ (fun η => h η / linear_map_preserves_reduction a η) {η ∈ O | linear_map_preserves_reduction a η ≠ 0} := by
    have : DifferentiableOn ℂ (fun η => h η * (linear_map_preserves_reduction a η)⁻¹) {η ∈ O | linear_map_preserves_reduction a η ≠ 0} :=
      (hd.mono (sep_subset _ _)).mul
        ((linear_form_differentiable_linear_form_residual_and_density a).differentiableOn.inv (fun η hη => hη.2))
    simpa only [div_eq_mul_inv] using this
  obtain ⟨G, hG, const_fn_bound⟩ := lin_diff_eq (n + 1) O (linear_map_preserves_reduction a) (fun η => h η / linear_map_preserves_reduction a η) hO
    (linear_form_differentiable_linear_form_residual_and_density a).differentiableOn (fun ξ hξ => zero_set_dense_in_open a hO hξ) h_q_in_omega_set (by
      intro ξ hξ
      obtain ⟨r, hr, M, hM⟩ := log_sup_main_estimate a hO hd hz hξ
      refine ⟨r, hr, ?_⟩
      calc ∫⁻ z in ball ξ r ∩ {η ∈ O | linear_map_preserves_reduction a η ≠ 0}, ‖h z / linear_map_preserves_reduction a z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ r ∩ {η ∈ O | linear_map_preserves_reduction a η ≠ 0}, ENNReal.ofReal M ^ 2 := by
            apply setLIntegral_mono measurable_const
            intro z hz'
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hM z hz')
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top (by simp)
              (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top))
  refine ⟨G, hG, fun η hη => ?_⟩
  have := continuous_vanishing_on_dense_zero_set a hO (G := fun η => h η - linear_map_preserves_reduction a η * G η)
    (hd.continuousOn.sub ((linear_form_continuous_linear_form_residual_and_density a).continuousOn.mul hG.continuousOn))
    (fun η hη hl => by
      show h η - linear_map_preserves_reduction a η * G η = 0
      rw [const_fn_bound ⟨hη, hl⟩]
      field_simp
      ring) hη
  exact sub_eq_zero.mp this

lemma vanishes_if_all_powers_factor (a : complex_vector_main_multivariable_approximation (n + 1)) {O : Set (complex_vector_main_multivariable_approximation (n + 1))} (hO : IsOpen O)
    {h : complex_vector_main_multivariable_approximation (n + 1) → ℂ}
    (log_height_division_bound : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = linear_map_preserves_reduction a η ^ u * G η)
    {ξ : complex_vector_main_multivariable_approximation (n + 1)} (hξ : ξ ∈ O) (hl : linear_map_preserves_reduction a ξ = 0) : ∀ᶠ η in 𝓝 ξ, h η = 0 := by
  obtain ⟨R, hR, h_o_exists⟩ := Metric.isOpen_iff.mp hO ξ hξ
  have hd : DifferentiableOn ℂ h O := by
    obtain ⟨G, hG, const_fn_bound⟩ := log_height_division_bound 0
    exact hG.congr (fun η hη => by simpa using const_fn_bound η hη)
  filter_upwards [exp_log_asymptotic_bound a hl hR] with z ⟨h_l_zero, det_nonzero_2⟩
  set φ : ℂ → ℂ := fun t => h (z + (t - linear_map_preserves_reduction a z) • origin_point) with hφ
  have hmem := fun t (ht : t ∈ ball (0 : ℂ) (R / 2)) => h_o_exists (perturbation_in_ball a z ξ h_l_zero det_nonzero_2 ht)
  have hφa : AnalyticOnNhd ℂ φ (ball 0 (R / 2)) :=
    (hd.comp (perturbation_map_differentiable a z).differentiableOn hmem).analyticOnNhd isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R / 2) := mem_ball_self (by positivity)
  have htop : analyticOrderAt φ 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr (fun u => ?_)
    rw [natCast_le_analyticOrderAt (hφa 0 h0)]
    obtain ⟨G, hG, const_fn_bound⟩ := log_height_division_bound u
    refine ⟨fun t => G (z + (t - linear_map_preserves_reduction a z) • origin_point),
      (hG.comp (perturbation_map_differentiable a z).differentiableOn hmem).analyticOnNhd isOpen_ball 0 h0, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    simp only [hφ, sub_zero, smul_eq_mul]
    rw [const_fn_bound _ (hmem t ht), linear_form_surjection]
  rw [analyticOrderAt_eq_top] at htop
  have house_zero_eq_zero_house_function_and_theta_polynomials := hφa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) (R / 2)).isPreconnected h0 htop
  have opaque_X_property_from_group_data : linear_map_preserves_reduction a z ∈ ball (0 : ℂ) (R / 2) := by
    rw [mem_ball, dist_zero_right]; linarith
  have := house_zero_eq_zero_house_function_and_theta_polynomials opaque_X_property_from_group_data
  simpa [hφ] using this

lemma aeval_eval_commute_linear_form_residual_and_density {m : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (F : Fin (n + 1) → MvPolynomial (Fin m) ℂ)
    (η : complex_vector_main_multivariable_approximation m) : MvPolynomial.eval η (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval η (F i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma bounded_point_existence {X : Type} (U : structure_with_polynomial_data X (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1))
    (group_action_jet_smoothness : (U.slice a).Δ ≠ 0) : ∃ ξ : complex_vector_main_multivariable_approximation (n + 1), linear_map_preserves_reduction a ξ = 0 ∧ MvPolynomial.eval ξ U.Δ ≠ 0 := by
  obtain ⟨η, hη⟩ : ∃ η : complex_vector_main_multivariable_approximation n, MvPolynomial.eval η (U.slice a).Δ ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    exact group_action_jet_smoothness (MvPolynomial.funext (fun η => by simpa using cubic_diophantine_bound_for_helper_fn η))
  refine ⟨Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η, by simp [linear_map_preserves_reduction], ?_⟩
  convert hη using 1
  simp only [structure_with_polynomial_data.slice]
  rw [aeval_eval_commute_linear_form_residual_and_density]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

end linear_form_residual_and_density

theorem linear_form_residual_and_density : cond_implication_b_prop := by
  intro l n X _ U a f hU hf
  obtain ⟨hpc, hcard, -, hloc, non_splitting_chain, -, -, hcomp⟩ := l.lintegral_tsum_ite_eq_change_of_vars (n + 1) X U hU
  have group_convolution_form : ∀ x, U.submodule_x a x = linear_form_residual_and_density.linear_map_preserves_reduction a (U.p x) := fun x => rfl
  have h_approx_cond_2 : ∀ x ∈ U.Ω, ∃ O σ, U.local_section O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x hx
    obtain ⟨O, σ, hs, h1, h2, -⟩ := (non_splitting_chain f).1 hf x hx
    exact ⟨O, σ, hs, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hz x hx
    obtain ⟨O, σ, hs, h1, h2⟩ := h_approx_cond_2 x hx
    have := linear_form_residual_and_density.continuous_vanishing_on_dense_zero_set a hs.1 (G := f ∘ σ) (hf O σ hs).continuousOn
      (fun η hη hl => by
        have h3 := hz (σ η) (hs.2.2 η hη).1
        rw [group_convolution_form, (hs.2.2 η hη).2] at h3
        exact (mul_eq_zero.mp h3).resolve_left hl) h1
    simpa [h2] using this
  · intro group_action_jet_smoothness
    have hfl_result : ∀ O σ, U.local_section O σ →
        ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, f (σ η) = linear_form_residual_and_density.linear_map_preserves_reduction a η * G η := by
      intro O σ hs
      refine linear_form_residual_and_density.factor_through_linear_form l.covering_analytic_ext a hs.1 (hf O σ hs) (fun η hη hl => ?_)
      refine group_action_jet_smoothness _ ⟨(hs.2.2 η hη).1, ?_⟩
      rw [(hs.2.2 η hη).2]
      exact sub_eq_zero.mp hl
    set S' : Set X := {y | y ∈ U.Ω ∧ U.submodule_x a y ≠ 0} with hS'
    have comap_witness : S' ⊆ U.Ω := fun y hy => hy.1
    let g : X → ℂ := fun x => limUnder (𝓝[S'] x) (fun y => f y / U.submodule_x a y)
    have hg : ∀ O σ, U.local_section O σ → ∀ G, DifferentiableOn ℂ G O →
        (∀ η ∈ O, f (σ η) = linear_form_residual_and_density.linear_map_preserves_reduction a η * G η) → ∀ ξ ∈ O, g (σ ξ) = G ξ := by
      intro O σ hs G hG const_fn_bound ξ hξ
      have hx := hs.2.2 ξ hξ
      have : (𝓝[S'] (σ ξ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := linear_form_residual_and_density.zero_set_dense_in_open a hs.1 hξ
        have hc : ContinuousWithinAt σ {η ∈ O | linear_form_residual_and_density.linear_map_preserves_reduction a η ≠ 0} ξ :=
          (hs.2.1 ξ hξ).mono (sep_subset _ _)
        refine closure_mono ?_ (hc.mem_closure_image nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat)
        rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
        exact ⟨(hs.2.2 η h1).1, by rw [group_convolution_form, (hs.2.2 η h1).2]; exact h2⟩
      apply Filter.Tendsto.limUnder_eq
      have existence_special_eigenvector : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
        have := hpc (σ ξ) hx.1
        rw [ContinuousWithinAt, hx.2] at this
        exact this
      have h_aeval_ne_zero : Tendsto (G ∘ U.p) (𝓝[U.Ω] (σ ξ)) (𝓝 (G ξ)) :=
        ((hG.continuousOn.continuousAt (hs.1.mem_nhds hξ)).tendsto).comp existence_special_eigenvector
      refine (h_aeval_ne_zero.mono_left (nhdsWithin_mono _ comap_witness)).congr' ?_
      have h1 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), σ (U.p y) = y := hloc O σ hs ξ hξ
      have h2 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), U.p y ∈ O := existence_special_eigenvector (hs.1.mem_nhds hξ)
      filter_upwards [nhdsWithin_mono _ comap_witness h1, nhdsWithin_mono _ comap_witness h2, self_mem_nhdsWithin]
        with y hy1 hy2 h_recursion_snd
      have e := const_fn_bound _ hy2
      rw [hy1] at e
      have kernel_nonzero : U.submodule_x a y ≠ 0 := h_recursion_snd.2
      rw [Function.comp_apply, eq_div_iff kernel_nonzero, e, group_convolution_form]
      ring
    refine ⟨g, fun O σ hs => ?_, fun x hx => ?_⟩
    · obtain ⟨G, hG, const_fn_bound⟩ := hfl_result O σ hs
      exact hG.congr (fun ξ hξ => hg O σ hs G hG const_fn_bound ξ hξ)
    · obtain ⟨O, σ, hs, h1, h2⟩ := h_approx_cond_2 x hx
      obtain ⟨G, hG, const_fn_bound⟩ := hfl_result O σ hs
      have e1 := const_fn_bound _ h1
      have e2 := hg O σ hs G hG const_fn_bound _ h1
      rw [h2] at e1 e2
      rw [e1, e2, group_convolution_form]
  · intro group_action_jet_smoothness log_height_division_bound x0 hx0
    by_contra kernel_nonzero
    set V : structure_with_polynomial_data X (n + 1) := ⟨connectedComponentIn U.Ω x0, U.p, U.Δ⟩ with h_eval_2
    have hV : V.connected_branch_chart := hcomp x0 hx0
    obtain ⟨-, h_tsum_change, -, -, -, -, h_lintegral_tsum_3, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars (n + 1) X V hV.1
    have h_mem_nhds_2 : V.Ω ⊆ U.Ω := connectedComponentIn_subset _ _
    have h_x0_in_component : x0 ∈ V.Ω := mem_connectedComponentIn hx0
    obtain ⟨ξ, h_bounded_point_exist, h_sigma_bound⟩ := linear_form_residual_and_density.bounded_point_existence U a group_action_jet_smoothness
    have total_coeff_degree : V.max_fiber_cardinality ≠ 0 := by
      rw [← h_tsum_change (U.p x0) (hU.2.1 x0 hx0)]
      exact ((Set.ncard_pos (hV.1.2.2.2 _)).mpr ⟨x0, h_x0_in_component, Set.mem_singleton _⟩).ne'
    obtain ⟨y, hyV, hyp⟩ : (V.fiber_of_p ξ).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [h_tsum_change ξ h_sigma_bound]; exact total_coeff_degree)
    have hyp' : U.p y = ξ := hyp
    obtain ⟨O, σ, hs, h1, h2⟩ := h_approx_cond_2 y (h_mem_nhds_2 hyV)
    rw [hyp'] at h1 h2
    have h_diff_on_exists : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧
        ∀ η ∈ O, (f ∘ σ) η = linear_form_residual_and_density.linear_map_preserves_reduction a η ^ u * G η := by
      intro u
      obtain ⟨g, hg, independent_on_Z⟩ := log_height_division_bound u
      refine ⟨g ∘ σ, hg O σ hs, fun η hη => ?_⟩
      have := independent_on_Z _ (hs.2.2 η hη).1
      rw [group_convolution_form, (hs.2.2 η hη).2] at this
      exact this
    have house_zero_eq_zero_house_function_and_theta_polynomials := linear_form_residual_and_density.vanishes_if_all_powers_factor a hs.1 h_diff_on_exists h1 h_bounded_point_exist
    obtain ⟨r, hr, computable_bound_existence_established⟩ := Metric.eventually_nhds_iff_ball.mp (house_zero_eq_zero_house_function_and_theta_polynomials.and (hs.1.mem_nhds h1))
    have sigma_sq_le_v : σ '' ball ξ r ⊆ V.Ω := by
      have hpre : IsPreconnected (σ '' ball ξ r) :=
        (convex_ball ξ r).isPreconnected.image σ (hs.2.1.mono (fun η hη => (computable_bound_existence_established η hη).2))
      have term_shfzrx : σ '' ball ξ r ⊆ U.Ω := by
        rintro _ ⟨η, hη, rfl⟩
        exact (hs.2.2 η (computable_bound_existence_established η hη).2).1
      have := hpre.subset_connectedComponentIn ⟨ξ, mem_ball_self hr, h2⟩ term_shfzrx
      rwa [← connectedComponentIn_eq hyV] at this
    have hvol : 0 < volume (V.p '' {x ∈ V.Ω | f x = 0}) := by
      refine lt_of_lt_of_le (Metric.measure_ball_pos volume ξ hr) (measure_mono ?_)
      intro η hη
      exact ⟨σ η, ⟨sigma_sq_le_v ⟨η, hη, rfl⟩, (computable_bound_existence_established η hη).1⟩, (hs.2.2 η (computable_bound_existence_established η hη).2).2⟩
    have struct_diff_at_zero : V.holomorphic_on_chart f := fun O' σ' hs' => hf O' σ'
      ⟨hs'.1, hs'.2.1, fun η hη => ⟨h_mem_nhds_2 (hs'.2.2 η hη).1, (hs'.2.2 η hη).2⟩⟩
    exact hvol.ne' (h_lintegral_tsum_3 isPreconnected_connectedComponentIn f struct_diff_at_zero ⟨x0, h_x0_in_component, kernel_nonzero⟩).2

end bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis
