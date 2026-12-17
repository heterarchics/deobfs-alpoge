module
public import Proofs.separable_root_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_conjectures.Frame.measure_minkowski_constructions
open Polynomial NumberField Height Module bounded_height_framework_2.height_bound_conjectures.Frame

def reflected_taylor_normalized_value {F : Type} [Field F] [NumberField F] (M : ℕ) (f : F[X]) (t : F) : ℝ :=
  frame_height (C (f.eval t)⁻¹ * reflect M (taylor t f))

def sup_normalized_coefficient_mahler_type {F : Type} [Field F] (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ :=
  ⨆ i : Fin (g.natDegree - 1), w ((taylor_shifted_polynomial g).coeff (g.natDegree - (i + 2))) ^ ((1 : ℝ) / ((i : ℝ) + 2))

def separable_polynomial_transform_existence : Prop := ∀ N a : ℕ, 1 ≤ N → 1 ≤ a → ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Separable → (f.natDegree = a * N ∨ f.natDegree + 1 = a * N) → ∀ s₁ s₂ s₃ : F,
    s₁ ∈ frame_curve_base_domain N f → s₂ ∈ frame_curve_base_domain N f → s₃ ∈ frame_curve_base_domain N f →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        ∃ (g : F[X]) (γ : Matrix (Fin 2) (Fin 2) F) (c : F), γ.det ≠ 0 ∧ c ≠ 0 ∧
          frame_matrix_polynomial (a * N) γ f = C (c ^ N) * g ∧ g.Monic ∧ g.natDegree = a * N ∧ g.Separable ∧
            frame_height g = reflected_taylor_normalized_value (a * N) f s₁ ∧
            ∃ φ : F → F, Set.InjOn φ (frame_curve_base_domain N f \ {s₁}) ∧ φ s₂ = 0 ∧ φ s₃ = 1 ∧
              ∀ t ∈ frame_curve_base_domain N f, t ≠ s₁ →
                φ t ∈ frame_curve_base_domain N g ∧ frame_height_of_polynomial_at_point g (φ t) = reflected_taylor_normalized_value (a * N) f t

end bounded_height_framework_2.height_bound_conjectures.Frame.measure_minkowski_constructions
