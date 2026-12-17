import Proofs.punctured_disk_poly_roots
import Proofs.weighted_log_sum_bound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.nevanlinna_degree_and_log_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} {C : structure_with_polynomial_data X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

theorem nevanlinna_characterization (hΔ : C.Δ ≠ 0) : C.log_asymptotic_bound φ δ ↔ ∃ (a : ℂ →₀ ℝ) (c : ℝ) (T : Set ℂ), T.Finite ∧ ∀ z ∉ T,
    |∑ᶠ x ∈ C.fiber_of_p (fun _ => z), φ x - (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) -
      δ * Real.log (1 + ‖z‖ ^ 2)| ≤ c := by
  constructor
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, _, (image_validity_condition.nonzero_univariate_poly_finite_roots hΔ).union a.support.finite_toSet, fun z hz => ?_⟩
    have h' := h (fun _ => z) (fun h₀ => hz (Or.inl h₀)) fun h₀ => hz (Or.inr h₀)
    rwa [image_validity_condition.squared_norm_of_single_element] at h'
  · rintro ⟨a, c, T, hT, h⟩
    obtain ⟨c', hc'⟩ := (hT.image fun z => |∑ᶠ x ∈ C.fiber_of_p (fun _ => z), φ x -
      (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) - δ * Real.log (1 + ‖z‖ ^ 2)|).bddAbove
    refine ⟨a, max c c', fun s _ _ => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, s = fun _ => z := ⟨s 0, (image_validity_condition.singleton_funext s).symm⟩
    rw [image_validity_condition.squared_norm_of_single_element]
    by_cases hz : z ∈ T
    · exact le_max_of_le_right (hc' (mem_image_of_mem _ hz))
    · exact le_max_of_le_left (h z hz)

theorem nevanlinna_delta_monotone (hΔ : C.Δ ≠ 0) (hφ : C.log_asymptotic_bound φ δ) (hψ : C.log_asymptotic_bound ψ δ') {T : Set ℂ} (hT : T.Finite)
    {c : ℝ} (h : ∀ z ∉ T, ∑ᶠ x ∈ C.fiber_of_p (fun _ => z), φ x ≤ ∑ᶠ x ∈ C.fiber_of_p (fun _ => z), ψ x + c) : δ ≤ δ' := by
  obtain ⟨a, c₁, T₁, hT₁, h₁⟩ := (nevanlinna_characterization hΔ).1 hφ
  obtain ⟨a', c₂, T₂, hT₂, h₂⟩ := (nevanlinna_characterization hΔ).1 hψ
  refine sub_nonpos.1 (weighted_log_sum_delta_nonpositive (a - a') (δ - δ') (c₁ + c₂ + c) ((hT.union hT₁).union hT₂) fun z hz => ?_)
  simp only [mem_union, not_or] at hz
  rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _]
  linarith [h z hz.1.1, (abs_le.1 (h₁ z hz.1.2)).1, (abs_le.1 (h₂ z hz.2)).2]

theorem frame_degree_eq_nm (hΔ : C.Δ ≠ 0) (h : C.log_asymptotic_bound φ δ) : C.frame_degree φ = δ := by
  have h_set_eq_singleton : {δ' | C.log_asymptotic_bound φ δ'} = {δ} := eq_singleton_iff_unique_mem.2 ⟨h, fun δ' h' => le_antisymm
    (nevanlinna_delta_monotone hΔ h' h finite_empty (c := 0) fun _ _ => (add_zero _).ge)
    (nevanlinna_delta_monotone hΔ h h' finite_empty (c := 0) fun _ _ => (add_zero _).ge)⟩
  rw [structure_with_polynomial_data.frame_degree, h_set_eq_singleton, csSup_singleton]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.nevanlinna_degree_and_log_bounds
