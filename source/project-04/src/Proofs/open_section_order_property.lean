import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

private theorem open_subset_preserves {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}
    {O O' : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X} (h : U.local_section O σ) (h_comap_bound : IsOpen O') (hsub : O' ⊆ O) :
    U.local_section O' σ :=
  ⟨h_comap_bound, h.2.1.mono hsub, fun ξ hξ => h.2.2 ξ (hsub hξ)⟩

theorem main_theorem_order_prop_6 : order_prop_6_order_weight_and_properties_3 := by
  classical
  intro hL hF n X Z G _ _ _ _ U π s hU hπ hs hz
  obtain ⟨z₀, h_z_zero, hz₀⟩ := hz
  obtain ⟨S1, -, -, root_counting_bound, -⟩ := hL.lintegral_tsum_ite_eq_change_of_vars n X U hU.1
  obtain ⟨weighted_summable_submodule, zmod_two, parameter_bundle_sections, coordinate_projection_convergence⟩ := hF n X Z G U π hU.1 hπ
  have ident : ∀ (B : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → Z) (g : G), IsPreconnected B → (U.pull π).local_section B σ →
      ∀ ξ ∈ B, (∀ᶠ ζ in 𝓝 ξ, s (g • σ ζ) = 0) → ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B σ g hB hσ ξ hξ aeval_height_bound_height_valuation_bounds ζ hζ
    have hd : DifferentiableOn ℂ (s ∘ fun ξ => g • σ ξ) B := hs B _ ((zmod_two B σ hσ).2.1 g)
    have han := ((hL.pole_instance.complex_analytic_subalgebra_discriminant_fiber_algebra n B hσ.1).1 _ hd).1
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hB hξ aeval_height_bound_height_valuation_bounds hζ
  have transfer : ∀ (B B' : Set (complex_vector_main_multivariable_approximation n)) (σ σ' : complex_vector_main_multivariable_approximation n → Z) (ξ : complex_vector_main_multivariable_approximation n), IsPreconnected B →
      (U.pull π).local_section B σ → (U.pull π).local_section B' σ' → ξ ∈ B → ξ ∈ B' → π (σ' ξ) = π (σ ξ) →
      (∀ g : G, ∀ ζ ∈ B', s (g • σ' ζ) = 0) → ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0 := by
    intro B B' σ σ' ξ hB hσ hσ' hξ neg_varpi_le_xi heq house_zero_eq_zero_house_function_and_theta_polynomials g
    obtain ⟨h, hh⟩ := coordinate_projection_convergence B σ B' σ' ξ hσ hσ' hξ neg_varpi_le_xi heq
    refine ident B σ g hB hσ ξ hξ ?_
    filter_upwards [hh, hσ'.1.mem_nhds neg_varpi_le_xi] with ζ hζ h_theta_eq_2
    have h0 := house_zero_eq_zero_house_function_and_theta_polynomials (g * h⁻¹) ζ h_theta_eq_2
    rwa [hζ, smul_smul, inv_mul_cancel_right] at h0
  have invert_coordinate : ∀ x ∈ U.Ω, ∃ (B : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → Z), Convex ℝ B ∧ (U.pull π).local_section B σ ∧
      U.p x ∈ B ∧ π (σ (U.p x)) = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := hπ.surj x hx
    obtain ⟨O, τ, hτ, hO, h_nonvanish⟩ := parameter_bundle_sections z hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hτ.1 _ hO
    exact ⟨Metric.ball (U.p (π z)) r, τ, convex_ball _ _, open_subset_preserves hτ Metric.isOpen_ball hball,
      Metric.mem_ball_self hr, by rw [h_nonvanish]⟩
  have of_target : ∀ (B : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → Z) (x : X), x ∈ U.Ω → (U.pull π).local_section B σ → U.p x ∈ B →
      π (σ (U.p x)) = x → ∀ᶠ x' in 𝓝[U.Ω] x, U.p x' ∈ B ∧ π (σ (U.p x')) = x' := by
    intro B σ x hx hσ hB h_val_ge_one
    have h1 := root_counting_bound B (π ∘ σ) (zmod_two B σ hσ).1 (U.p x) hB
    simp only [Function.comp_apply, h_val_ge_one] at h1
    filter_upwards [(S1 x hx).tendsto.eventually_mem (hσ.1.mem_nhds hB), h1] with x' h2 h3
    exact ⟨h2, h3⟩
  let no_preimage_in_centers : X → Prop := fun x => ∃ (B : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → Z), Convex ℝ B ∧
    (U.pull π).local_section B σ ∧ U.p x ∈ B ∧ π (σ (U.p x)) = x ∧ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0
  have convex_branch_prop : ∀ (x : X) (B : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → Z), Convex ℝ B → (U.pull π).local_section B σ →
      U.p x ∈ B → π (σ (U.p x)) = x → (no_preimage_in_centers x ↔ ∀ g : G, ∀ ζ ∈ B, s (g • σ ζ) = 0) := by
    intro x B σ hBc hσ hB h_val_ge_one
    constructor
    · rintro ⟨B', σ', -, hσ', hB', h_house_zero, house_zero_eq_zero_house_function_and_theta_polynomials⟩
      exact transfer B B' σ σ' (U.p x) hBc.isPreconnected hσ hσ' hB hB' (h_house_zero.trans h_val_ge_one.symm) house_zero_eq_zero_house_function_and_theta_polynomials
    · exact fun h => ⟨B, σ, hBc, hσ, hB, h_val_ge_one, h⟩
  have locally : ∀ x ∈ U.Ω, ∀ᶠ x' in 𝓝[U.Ω] x, (no_preimage_in_centers x' ↔ no_preimage_in_centers x) := by
    intro x hx
    obtain ⟨B, σ, hBc, hσ, hB, h_val_ge_one⟩ := invert_coordinate x hx
    filter_upwards [of_target B σ x hx hσ hB h_val_ge_one] with x' hx'
    rw [convex_branch_prop x' B σ hBc hσ hx'.1 hx'.2, convex_branch_prop x B σ hBc hσ hB h_val_ge_one]
  have alive : ∀ x ∈ U.Ω, ¬no_preimage_in_centers x := by
    have hcont : ContinuousOn (fun x => decide (no_preimage_in_centers x)) U.Ω := by
      intro x hx
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      filter_upwards [locally x hx] with x' hx'
      simp only [hx']
    have support_not_vanishing : ¬no_preimage_in_centers (π z₀) := by
      rintro ⟨B, σ, -, hσ, hB, h_val_ge_one, house_zero_eq_zero_house_function_and_theta_polynomials⟩
      obtain ⟨g, hg⟩ := (hπ.trans (σ (U.p (π z₀))) z₀ (hσ.2.2 _ hB).1 h_val_ge_one.symm).exists
      have h0 := house_zero_eq_zero_house_function_and_theta_polynomials g _ hB
      rw [hg] at h0
      exact hz₀ h0
    intro x hx hd
    have h := hU.2.isPreconnected.constant hcont hx h_z_zero
    simp [hd, support_not_vanishing] at h
  obtain ⟨poly_family, h_aeval_eq_4⟩ : ∃ poly_family : complex_vector_main_multivariable_approximation n, MvPolynomial.eval poly_family U.Δ ≠ 0 := by
    by_contra h
    push Not at h
    exact hU.1.1 (MvPolynomial.funext fun ξ => by simp [h ξ])
  obtain ⟨B, h_ball_open, hBc, open_convex_set, h_divides_all⟩ : ∃ B : Set (complex_vector_main_multivariable_approximation n), IsOpen B ∧ Convex ℝ B ∧ poly_family ∈ B ∧
      ∀ ξ ∈ B, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) poly_family h_aeval_eq_4
    exact ⟨Metric.ball poly_family r, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hr, fun ξ hξ => hball hξ⟩
  obtain ⟨τ, hτ, hbij⟩ := weighted_summable_submodule B h_ball_open hBc h_divides_all
  have h_forall_j_2 : ∀ i, ∃ g : G, ∃ ζ ∈ B, s (g • τ i ζ) ≠ 0 := by
    intro i
    have hmem := (hτ i).2.2 poly_family open_convex_set
    have hp : U.p (π (τ i poly_family)) = poly_family := hmem.2
    by_contra h
    push Not at h
    exact alive _ hmem.1 ⟨B, τ i, hBc, hτ i, by rw [hp]; exact open_convex_set, by rw [hp], h⟩
  choose g hg using h_forall_j_2
  have hcont : ∀ i, ContinuousOn (fun ξ => s (g i • τ i ξ)) B := fun i =>
    (hs B _ ((zmod_two B (τ i) (hτ i)).2.1 (g i))).continuousOn
  have step : ∀ i (V : Set (complex_vector_main_multivariable_approximation n)), IsOpen V → V ⊆ B → V.Nonempty → ∃ ξ ∈ V, s (g i • τ i ξ) ≠ 0 := by
    intro i V hV bounded_analytic ⟨ξ, hξ⟩
    by_contra h
    push Not at h
    obtain ⟨ζ, hζ, kernel_nonzero⟩ := hg i
    exact kernel_nonzero (ident B (τ i) (g i) hBc.isPreconnected (hτ i) ξ (bounded_analytic hξ)
      (Filter.eventually_of_mem (hV.mem_nhds hξ) h) ζ hζ)
  have dense : ∀ (S : Finset (Fin U.max_fiber_cardinality)) (V : Set (complex_vector_main_multivariable_approximation n)), IsOpen V → V ⊆ B → V.Nonempty →
      ∃ ξ ∈ V, ∀ i ∈ S, s (g i • τ i ξ) ≠ 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact fun V _ _ ⟨ξ, hξ⟩ => ⟨ξ, hξ, by simp⟩
    · intro a S _ ih V hV bounded_analytic h_cover_12
      have hV' : IsOpen (V ∩ (fun ξ => s (g a • τ a ξ)) ⁻¹' {0}ᶜ) :=
        ((hcont a).mono bounded_analytic).isOpen_inter_preimage hV isOpen_compl_singleton
      obtain ⟨ξ₁, h_step_result_3, h_sober_point_2⟩ := step a V hV bounded_analytic h_cover_12
      obtain ⟨ξ, ⟨h_intro_var_27, adic_abv_le_one⟩, h_xi_in_s⟩ := ih _ hV' (inter_subset_left.trans bounded_analytic) ⟨ξ₁, h_step_result_3, h_sober_point_2⟩
      refine ⟨ξ, h_intro_var_27, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact adic_abv_le_one
      · exact h_xi_in_s i hi
  refine ⟨{ξ ∈ B | ∀ i, s (g i • τ i ξ) ≠ 0}, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro ξ ⟨xi_witness, hξ⟩
    have hB := h_ball_open.mem_nhds xi_witness
    have aeval_height_bound_height_valuation_bounds : ∀ i, ∀ᶠ ζ in 𝓝 ξ, s (g i • τ i ζ) ≠ 0 := fun i =>
      ((hcont i).continuousAt hB).eventually_ne (hξ i)
    filter_upwards [hB, Filter.eventually_all.2 aeval_height_bound_height_valuation_bounds] with ζ h1 h2 using ⟨h1, h2⟩
  · obtain ⟨ξ, hξ, h⟩ := dense Finset.univ B h_ball_open subset_rfl ⟨poly_family, open_convex_set⟩
    exact ⟨ξ, hξ, fun i => h i (Finset.mem_univ i)⟩
  · rintro ξ ⟨xi_witness, hξ⟩
    refine ⟨h_divides_all ξ xi_witness, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := (hbij ξ xi_witness).surjOn hx
    exact ⟨g i • τ i ξ, hπ.inv _ _, hξ i⟩

end bounded_height_framework.height_bound_conjectures_2.Order
