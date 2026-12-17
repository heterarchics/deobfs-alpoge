module
public import Proofs.frame_curve_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_conjectures.Frame
open Polynomial NumberField Height Module

def height_bound_for_roots_of_separable_polynomials : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Monic → f.natDegree = M → f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, frame_height f ≤ η →
    frame_height_of_polynomial_at_point f 0 ≤ η → frame_height_of_polynomial_at_point f 1 ≤ η →
      (∀ i, logHeight₁ (f.coeff i) ≤ A * (finrank ℚ F + η)) ∧
        ∀ t : F, f.eval t ≠ 0 → logHeight₁ t ≤ A * (finrank ℚ F + η + frame_height_of_polynomial_at_point f t)

def placewise_bound_for_nth_roots : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (f : F[X]), f.Monic → f.natDegree = a * N → f.Separable → ∀ t y : F, y ^ N = f.eval t → y ≠ 0 →
    (∀ i : Fin (a * N + 4), frame_sequence_values f t y i ≠ 0) → (∀ i : Fin (a * N + 4), frame_ratio_sequence N f t y i ≠ 0) →
      ∃ (p : InfinitePlace F → Fin (a * N + 4)) (q : FinitePlace F → Fin (a * N + 4)),
        (∀ w, good_point_structure_transcendence_degree_height_bounds N f w → w (frame_sequence_values f t y (q w)) = 1) ∧
        ratio_mod_p N (a * N) * frame_height_of_polynomial_at_point f t ≤
          ∑ v : InfinitePlace F, v.mult * Real.log (v (frame_ratio_sequence N f t y (p v))) +
            ∑ᶠ w : FinitePlace F, Real.log (w (frame_ratio_sequence N f t y (q w))) + C * finrank ℚ F

def bounded_root_count_property (𝒟 : Set ℕ) : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ k : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], f.Monic → f.natDegree = a * N →
    f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, frame_height f ≤ η → frame_height_of_polynomial_at_point f 0 ≤ η →
      frame_height_of_polynomial_at_point f 1 ≤ η → ∀ W : Finset F, (∀ t ∈ W, t ∈ frame_curve_base_domain N f ∧ η ≤ frame_height_of_polynomial_at_point f t ∧
        C * (1 + Real.log |(discr F : ℝ)|) < frame_height_of_polynomial_at_point f t) → W.card ≤ k

def frame_main_proposition : Prop := height_bound_for_roots_of_separable_polynomials → placewise_bound_for_nth_roots → ∀ 𝒟 : Set ℕ, computable_instance_satisfies_all_bounds 𝒟 → bounded_root_count_property 𝒟

end bounded_height_framework.height_bound_conjectures.Frame
