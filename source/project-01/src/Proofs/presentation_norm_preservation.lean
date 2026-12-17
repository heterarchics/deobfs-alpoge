import Proofs.algebraic_patching_data

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems

def same_exterior_form {σ : monomial_kind} {A J' : Type} [CommRing A] (G' : J' → exponential_map_posdef σ.N' A) (P P₂ : algebraic_patch_data σ A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) x, is_pull_family (gen G') φ x → ∀ β β', eval₂ φ x (P.h β) ≠ 0 → eval₂ φ x (P₂.h β') ≠ 0 →
    ∀ w, (∀ a, w a ∈ base_to_add_hom (gen G') φ x) → P₂.eval_2 φ β' x w = P.eval_2 φ β x w

def norm_preservation_under_presentation_change {σ : monomial_kind} (J : Type) {J' : Type} (ϑ : multilinear_map_type σ J') : Prop := universal_patching_property J J' fun p U _ G' P =>
  ∀ (G₂ : (Fin p → ℂ) → J → hermitian_complex_structure σ.N) P₂, covering_structure U G₂ G' P₂ → (∀ y ∈ U, same_exterior_form (G' y) (P y) (P₂ y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), ‖iterate_system ϑ G' P₂ y v‖ = ‖iterate_system ϑ G' P y v‖

def global_presentation_existence_conjecture : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : monomial_kind) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : V_sum σ.N' J') (ϑ : multilinear_map_type σ J') (ν : (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ℝ),
    admissible_form_structure (σ.r * σ.n) σ.d' 0 0 c θ ∧ main_patching_theorem_hypotheses J u u' θ ϑ ν ∧ norm_preservation_under_presentation_change J ϑ

end ideal_saturation_main_theorems
