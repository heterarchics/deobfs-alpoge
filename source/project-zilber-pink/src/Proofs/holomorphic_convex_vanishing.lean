import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds

set_option autoImplicit false
namespace matrix_quadratic_form_bounds

open Filter Topology

private lemma vanishing_on_convex_set {m : ℕ} {D : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    (hD : IsOpen D) (hc : Convex ℝ D) (hf : DifferentiableOn ℂ f D) {w : Fin m → ℂ} (hw : w ∈ D)
    (h0 : ∀ᶠ x in 𝓝 w, f x = 0) {w' : Fin m → ℂ} (hw' : w' ∈ D) : f w' = 0 := by
  set v := w' - w
  set γ : ℂ → (Fin m → ℂ) := fun t => w + t • v with hγ
  have h_continuous_2 : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  set S := γ ⁻¹' D with hS
  have hSo : IsOpen S := hD.preimage h_continuous_2
  have h_linear_map : IsLinearMap ℝ (fun t : ℂ => t • v) :=
    ⟨fun a b => add_smul a b v, fun c t => smul_assoc c t v⟩
  have hSc : Convex ℝ S := (hc.translate_preimage_right w).is_linear_preimage h_linear_map
  have zero_in_s : (0 : ℂ) ∈ S := by simpa [hS, hγ] using hw
  have h_one_mem_2 : (1 : ℂ) ∈ S := by simpa [hS, hγ, v] using hw'
  have hgd : DifferentiableOn ℂ (f ∘ γ) S :=
    hf.comp ((differentiable_const _).add (differentiable_id.smul_const v)).differentiableOn
      (fun t ht => ht)
  have homogeneous_form_eval_diophantine_approximation_main_2 : (f ∘ γ) =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto γ (𝓝 0) (𝓝 w) := by simpa [hγ] using h_continuous_2.tendsto 0
    exact ht.eventually h0
  have := (hgd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hSc.isPreconnected zero_in_s homogeneous_form_eval_diophantine_approximation_main_2 h_one_mem_2
  simpa [hγ, v] using this

theorem main_module_assembly : prime_coprime_property := by
  intro m D f hD hc hf
  refine ⟨fun w hw h0 w' hw' => vanishing_on_convex_set hD hc hf hw h0 hw', ?_⟩
  intro f' hf' H_product_rule
  by_cases h : ∀ w ∈ D, f w = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨w₀, hw₀, kernel_nonzero⟩ := h
  have hcont : ContinuousAt f w₀ := (hf.differentiableAt (hD.mem_nhds hw₀)).continuousAt
  have h0 : ∀ᶠ x in 𝓝 w₀, f' x = 0 := by
    filter_upwards [hcont.eventually_ne kernel_nonzero, hD.mem_nhds hw₀] with x hx hxD
    exact (mul_eq_zero.mp (H_product_rule x hxD)).resolve_left hx
  exact Or.inr fun w' hw' => vanishing_on_convex_set hD hc hf' hw₀ h0 hw'

end matrix_quadratic_form_bounds
