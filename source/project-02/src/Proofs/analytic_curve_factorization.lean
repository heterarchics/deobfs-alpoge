import Proofs.hahn_series_algebra
import Proofs.analytic_subalgebra_discriminant

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

private theorem surj_ring_lift (cl : conjecture_bundle_reduced_basis_valuation) {g : ℕ} {R : Type} [CommRing R] {C₀ : step_function_structure_matrix_step_filtration_foundations R g}
    (ρ : R →+* ℂ) (hρ : Function.Surjective ρ) (frame_derivative_formula : (C₀.map ρ).good_hypotheses) {y : ℂ⸨X⸩} (hy : y ∈ (C₀.map ρ).ring) :
    ∃ y₀ ∈ C₀.ring, map_data ρ y₀ = y := by
  rw [(cl g ℂ _ frame_derivative_formula).1] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨C₀.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨z₀, hz, rfl⟩ := hz
    exact ⟨y₀ + z₀, add_mem hy hz, map_add _ _ _⟩
  | smul c y _ hy =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨c₀, rfl⟩ := hρ c
    exact ⟨c₀ • y₀, scalar_closure_of_R c₀ hy, hahn_series_map_ring_hom_smul ρ c₀ y₀⟩

private theorem shift_commutes_with_map_discriminant_fiber_algebra {g k : ℕ} {R : Type} [CommRing R] (C₀ : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* ℂ) (a : Fin k → R) :
    (shift C₀ k a).map ρ = shift (C₀.map ρ) k (fun j => ρ (a j)) := by
  rw [← hahn_series_map_ring_hom_apply_hahn_series_integralize, shift, map_add, map_sum]
  simp only [hahn_series_map_ring_hom_smul]
  rfl

theorem local_ring_lift (cl : conjecture_bundle_reduced_basis_valuation) (fa : derivation_interpolation_data) {g k : ℕ} {C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g} {r : ℝ} (hr : (0 : ℂ) ∈ ball 0 r)
    (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (frame_derivative_formula : ∀ s ∈ ball (0 : ℂ) r, (C s).cardinality_delta_norm_bounds = (C 0).cardinality_delta_norm_bounds ∧ (C s).good_hypotheses) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (C₀ : step_function_structure_matrix_step_filtration_foundations (complex_analytic_subalgebra_discriminant_fiber_algebra r) g) (φ₀ f₀ : (complex_analytic_subalgebra_discriminant_fiber_algebra r)⸨X⸩)
      (h₀ : Fin k → (complex_analytic_subalgebra_discriminant_fiber_algebra r)⸨X⸩), C₀.good_hypotheses ∧ φ₀ ∈ C₀.ring ∧ f₀ ∈ C₀.ring ∧ leading_term_at_k k φ₀ ∧ leading_term_at_k (k + 1) f₀ ∧
      (∀ i, h₀ i ∈ C₀.ring) ∧ (∀ p : ball (0 : ℂ) r, C₀.map (eval_poly_at_point_lift_preservation_main_theorems p) = C p ∧ φ₀.map (eval_poly_at_point_lift_preservation_main_theorems p) = shift (C p) k a ∧
        f₀.map (eval_poly_at_point_lift_preservation_main_theorems p) = (C p).f (k + 1)) ∧ ∀ i, (h₀ i).map (eval_poly_at_point_lift_preservation_main_theorems ⟨0, hr⟩) = (h i).1 := by
  have : Nonempty (ball (0 : ℂ) r) := ⟨⟨0, hr⟩⟩
  obtain ⟨C₀, hC₀, is_unit_preserved_under_ring_map⟩ := fa g _ (complex_analytic_subalgebra_discriminant_fiber_algebra r) (C 0).cardinality_delta_norm_bounds (fun p : ball (0 : ℂ) r => C p)
    (fun p => (frame_derivative_formula p p.2).symm) fun j w => ⟨_, hd j w, fun _ => rfl⟩
  replace is_unit_preserved_under_ring_map : ∀ p : ball (0 : ℂ) r, C₀.map (eval_poly_at_point_lift_preservation_main_theorems p) = C p := is_unit_preserved_under_ring_map
  obtain ⟨-, -, -, hshift, -⟩ := cl g _ C₀ hC₀
  obtain ⟨hφ, hφ'⟩ := (hshift k hk _).2 ⟨fun j => algebraMap ℂ _ (a j), rfl⟩
  obtain ⟨hf, hf'⟩ := (hshift (k + 1) (by omega) (C₀.f (k + 1))).2 ⟨0, by simp [shift]⟩
  have hlift : ∀ i, ∃ y₀ ∈ C₀.ring, map_data (eval_poly_at_point_lift_preservation_main_theorems ⟨0, hr⟩) y₀ = (h i).1 := fun i =>
    surj_ring_lift cl _ (fun c => ⟨algebraMap ℂ _ c, rfl⟩) (is_unit_preserved_under_ring_map _ ▸ (frame_derivative_formula 0 hr).2) (is_unit_preserved_under_ring_map _ ▸ (h i).2)
  choose h₀ hmem hh₀ using hlift
  refine ⟨C₀, _, _, h₀, hC₀, hφ, hf, hφ', hf', hmem, fun p => ⟨is_unit_preserved_under_ring_map p, ?_, ?_⟩, hh₀⟩
  · rw [shift_commutes_with_map_discriminant_fiber_algebra, is_unit_preserved_under_ring_map]
    rfl
  · rw [← is_unit_preserved_under_ring_map]
    rfl

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
