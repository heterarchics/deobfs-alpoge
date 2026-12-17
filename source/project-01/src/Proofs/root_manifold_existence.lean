import Proofs.covering_structure_spectral
import Proofs.covering_space_roots

set_option autoImplicit false

open Filter Topology Set

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace tau_le_W
variable {n a : ℕ} {Z : compact_riemannian_manifold_data n} {Γ : Z.M → ℂ}

theorem nz (hP : local_root_existence_and_uniqueness_spectral_sl2_analytic) (h : nonvanishing_det_condition a Z Γ) {c : refined_local_solution_data n Z.M} (hc : complex_differentiable_chart c) {x : Z.M} (hx : x ∈ c.source) :
    (to_matrix (toP c (c x))).det ≠ 0 := fun h0 =>
  ((hP n a Z Γ h).1 c x hc hx).2.1 (by rw [det_power_times_gamma, h0, zero_pow h.1.ne', zero_mul])

theorem implies_loc (hP : local_root_existence_and_uniqueness_spectral_sl2_analytic) (h : nonvanishing_det_condition a Z Γ) {c : refined_local_solution_data n Z.M} (hc : complex_differentiable_chart c) {x : Z.M} (hx : x ∈ c.source) {ζ : ℂ}
    (hζ : ζ ^ a = Γ x) : ∃ (V : Set Z.M) (s : Z.M → ℂ), IsOpen V ∧ x ∈ V ∧ s x = ζ ∧ (∀ x', s x' ^ a = Γ x') ∧
      (∀ x' ∈ V, ContinuousAt (fun x'' => (to_matrix (toP (chartAt (E n) x') (chartAt (E n) x' x''))).det * s x'') x') ∧
      eventually_differentiable (pullback_scalar_scaled s c) (c x) := by
  classical
  have L := (hP n a Z Γ h).1
  obtain ⟨r, poly_f, residue_ring_hom_residue_ring_homomorphism, germ_rep⟩ := (L c x hc hx).2.2.2 ((to_matrix (toP c (c x))).det * ζ)
    (by rw [mul_pow, hζ, det_power_times_gamma, c.left_inv hx])
  have rh' : ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ r z := residue_ring_hom_residue_ring_homomorphism
  have hsrc : ∀ᶠ x' in 𝓝 x, x' ∈ c.source := c.open_source.mem_nhds hx
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ x' in 𝓝 x, x' ∈ c.source ∧ DifferentiableAt ℂ r (c x') ∧ r (c x') ^ a = det_power_times_gamma a Γ c (c x') :=
    hsrc.and ((c.continuousAt hx).eventually (rh'.and germ_rep))
  obtain ⟨V, hV, hVo, hVx⟩ := eventually_nhds_iff.1 aeval_homogeneous_scaling_independence_valuation
  choose ρ hρ using fun x' => IsAlgClosed.exists_pow_nat_eq (Γ x') h.1
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ : ∃ s : Z.M → ℂ, (∀ x' ∈ V, s x' = r (c x') / (to_matrix (toP c (c x'))).det) ∧
      ∀ x', x' ∉ V → s x' = ρ x' :=
    ⟨fun x' => if x' ∈ V then r (c x') / (to_matrix (toP c (c x'))).det else ρ x', fun x' h' => if_pos h',
      fun x' h' => if_neg h'⟩
  have hs : ∀ x' ∈ V, (to_matrix (toP c (c x'))).det * s x' = r (c x') := fun x' h' => by
    rw [hs1 x' h', mul_comm]; exact div_mul_cancel₀ _ (nz hP h hc (hV x' h').1)
  refine ⟨V, s, hVo, hVx, mul_left_cancel₀ (nz hP h hc hx) ((hs x hVx).trans poly_f), fun x' => ?_, fun x' h' => ?_, ?_⟩
  · by_cases h' : x' ∈ V
    · refine mul_left_cancel₀ (pow_ne_zero a (nz hP h hc (hV x' h').1)) ?_
      rw [← mul_pow, hs x' h', (hV x' h').2.2, det_power_times_gamma, c.left_inv (hV x' h').1]
    · rw [pfaffian_as_determinant_of_submatrix x' h', hρ]
  · obtain ⟨c', hc', hx', e⟩ : ∃ c' : refined_local_solution_data n Z.M, complex_differentiable_chart c' ∧ x' ∈ c'.source ∧ chartAt (E n) x' = c' :=
      ⟨_, Z.c_prime_is_valid x', mem_chart_source _ x', rfl⟩
    rw [e]
    have h0 : ∀ᶠ z in 𝓝 (c' x'), DifferentiableAt ℂ (fun y => (to_matrix (sqrt_eight_lambda_eta c' c y)).det) z :=
      ((L c' x' hc' hx').2.2.1 c hc (hV x' h').1).2
    have h1 : ContinuousAt (fun x'' => r (c x'')) x' :=
      ContinuousAt.comp (g := r) (hV x' h').2.1.continuousAt (c.continuousAt (hV x' h').1)
    have h2 : ContinuousAt (fun x'' => (to_matrix (sqrt_eight_lambda_eta c' c (c' x''))).det) x' :=
      ContinuousAt.comp (g := fun y => (to_matrix (sqrt_eight_lambda_eta c' c y)).det) h0.self_of_nhds.continuousAt (c'.continuousAt hx')
    have h3 : ContinuousAt (fun x'' => r (c x'') * (to_matrix (sqrt_eight_lambda_eta c' c (c' x''))).det) x' := h1.mul h2
    refine h3.congr ?_
    filter_upwards [hVo.mem_nhds h', c'.open_source.mem_nhds hx'] with x'' h4 h5
    rw [((L c' x'' hc' h5).2.2.1 c hc (hV x'' h4).1).1, ← hs x'' h4]; ring
  · have h1 : ∀ᶠ z in 𝓝 (c x), pullback_scalar_scaled s c z = r z := by
      have h0 : V ∈ 𝓝 (c.symm (c x)) := by rw [c.left_inv hx]; exact hVo.mem_nhds hVx
      have h2 : ∀ᶠ z in 𝓝 (c x), c.symm z ∈ V := (c.continuousAt_symm (c.map_source hx)).preimage_mem_nhds h0
      filter_upwards [h2, c.open_target.mem_nhds (c.map_source hx)] with z h3 h4
      have h5 := hs _ h3
      rw [c.right_inv h4] at h5
      exact h5
    show ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ (pullback_scalar_scaled s c) z
    filter_upwards [rh', h1.eventually_nhds] with z h2 h3
    exact h2.congr_of_eventuallyEq h3

theorem root_manifold_existence {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (E n) Y] (π : Y → Z.M)
    (Ω : Y → ℂ) (e : Y → OpenPartialHomeomorph Y Z.M) (e1 : ∀ y, ⇑(e y) = π) (e2 : ∀ y, y ∈ (e y).source)
    (phi_preserves_sum_condition : ∀ y x, π ((e y).symm x) = x)
    (bounded_rational_projection_from_linear_map : ∀ y, eventually_differentiable (pullback_scalar_scaled (Ω ∘ (e y).symm) (chartAt (E n) (π y))) (chartAt (E n) (π y) (π y)))
    (hch : ∀ y : Y, chartAt (E n) y = (e y).trans (chartAt (E n) (π y))) (h : nonvanishing_det_condition a Z Γ)
    (house_pow_le_pow_house : ∀ y, Ω y ^ a = Γ (π y)) (hbij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ) :
    ∃ (Y : compact_riemannian_manifold_data n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), covering_structure a Z Γ Y π Ω := by
  have hap : ∀ y (c : refined_local_solution_data n Z.M) y', (e y).trans c y' = c (π y') := fun y c y' => by
    show c (e y y') = c (π y')
    rw [e1]
  have hsrc : ∀ y (c : refined_local_solution_data n Z.M) y', y' ∈ ((e y).trans c).source ↔ y' ∈ (e y).source ∧ π y' ∈ c.source :=
    fun y c y' => by rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
  have hsy : ∀ y (c : refined_local_solution_data n Z.M) z, π (((e y).trans c).symm z) = c.symm z := fun y c z => phi_preserves_sum_condition y (c.symm z)
  have hcomp : ∀ y y' (c c' : refined_local_solution_data n Z.M), ⇑((e y').trans c') ∘ ⇑((e y).trans c).symm = ⇑c' ∘ ⇑c.symm :=
    fun y y' c c' => funext fun z => by rw [Function.comp_apply, hap, hsy, Function.comp_apply]
  have h_to_p_eq : ∀ y (c : refined_local_solution_data n Z.M) z, toP ((e y).trans c : refined_local_solution_data n Y) z = toP c z := fun y c z => by
    unfold toP sqrt_eight_lambda_eta
    rw [hch, hcomp, hsy]
  have non_splitting_chain_2 : ∀ y (c : refined_local_solution_data n Z.M), complex_differentiable_chart c → complex_differentiable_chart ((e y).trans c : refined_local_solution_data n Y) := fun y c hc residual_vector y' hy' => by
    rw [hch] at hy' ⊢
    rw [hcomp, hcomp, hap, hap]
    exact hc (π residual_vector) (π y') ⟨((hsrc _ _ _).1 hy'.1).2, ((hsrc _ _ _).1 hy'.2).2⟩
  have c_prime_is_valid : ∀ y : Y, complex_differentiable_chart (chartAt (E n) y) := fun y => by rw [hch]; exact non_splitting_chain_2 y _ (Z.c_prime_is_valid (π y))
  have energy_functional : ∀ y : Y, ∃ (c : refined_local_solution_data n Y) (θ : E n → Fin n → ℂ), complex_differentiable_chart c ∧ y ∈ c.source ∧
      local_smooth_frame_condition (pull_map (fun y => Z.g (π y)) c) θ (c y) := fun y => by
    obtain ⟨c, θ, h1, h2, h3⟩ := Z.energy_functional (π y)
    refine ⟨(e y).trans c, θ, non_splitting_chain_2 y c h1, (hsrc _ _ _).2 ⟨e2 y, h2⟩, ?_⟩
    have h4 : pull_map (fun y => Z.g (π y)) ((e y).trans c : refined_local_solution_data n Y) = pull_map Z.g c := funext fun z => by
      unfold pull_map
      rw [h_to_p_eq]
      exact congrArg (fun x => pull (toP c z) (Z.g x)) (hsy y c z)
    rw [h4, hap]; exact h3
  have top : good_configuration_coupling_entropy_bounds (n := n) Ω := fun y => by
    refine ⟨(e y).trans (chartAt (E n) (π y)), non_splitting_chain_2 y _ (Z.c_prime_is_valid (π y)), (hsrc _ _ _).2 ⟨e2 y, mem_chart_source _ _⟩, ?_⟩
    have h4 : pullback_scalar_scaled Ω ((e y).trans (chartAt (E n) (π y)) : refined_local_solution_data n Y) =
        pullback_scalar_scaled (Ω ∘ (e y).symm) (chartAt (E n) (π y)) := funext fun z => by
      unfold pullback_scalar_scaled
      rw [h_to_p_eq]
      rfl
    rw [h4, hap]; exact bounded_rational_projection_from_linear_map y
  have up : ∀ y y' : Y, y' ∈ (chartAt (E n) y).source →
      π y' ∈ (chartAt (E n) (π y)).source ∧ chartAt (E n) y y' = chartAt (E n) (π y) (π y') := fun y y' hy' => by
    rw [hch] at hy' ⊢
    exact ⟨((hsrc _ _ _).1 hy').2, hap _ _ _⟩
  exact ⟨{ M := Y, c_prime_is_valid := c_prime_is_valid, g := fun y => Z.g (π y), pos := fun y => Z.pos _, energy_functional := energy_functional }, π, Ω,
    ⟨h, up, fun _ => rfl, top, house_pow_le_pow_house, hbij⟩⟩

end tau_le_W

theorem main_implication_chain_spectral_sl2_analytic_15 : extended_hypotheses_spectral_sl2_analytic_3 → local_root_existence_and_uniqueness_spectral_sl2_analytic → covering_space_lift_exists := by
  intro _ hP n a Z Γ h
  obtain ⟨Y, t, π, Ω, h2, hc, house_pow_le_pow_house, hbij, he⟩ := tau_le_W.cons_zero_extend h.1 Γ (fun x => (h.2 x).1)
    (fun x x' => (to_matrix (toP (chartAt (E n) x) (chartAt (E n) x x'))).det)
    (fun x => Eventually.mono (chart_source_mem_nhds (E n) x) fun x' hx' => tau_le_W.nz hP h (Z.c_prime_is_valid x) hx')
    (fun x s => eventually_differentiable (pullback_scalar_scaled s (chartAt (E n) x)) (chartAt (E n) x x))
    (fun x ζ hζ => tau_le_W.implies_loc hP h (Z.c_prime_is_valid x) (mem_chart_source _ x) hζ)
  choose e e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map using he
  letI ch : ChartedSpace (E n) Y :=
    { atlas := range fun y => (e y).trans (chartAt (E n) (π y))
      chartAt := fun y => (e y).trans (chartAt (E n) (π y))
      mem_chart_source := fun y => by
        rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
        exact ⟨e2 y, mem_chart_source _ _⟩
      chart_mem_atlas := fun y => mem_range_self y }
  exact tau_le_W.root_manifold_existence π Ω e e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map (fun _ => rfl) h house_pow_le_pow_house hbij

end ideal_saturation_main_theorems.spectral_sl2_analytic
