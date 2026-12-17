module
public import Proofs.height_scaling_laws

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_conjectures.Frame.measure_minkowski_constructions
open Polynomial NumberField Height Module bounded_height_framework_2.height_bound_conjectures.Frame

def product_reciprocal_identity : Prop := ∀ (K : Type) [Field K] {M : ℕ} (e : Fin M → K) (t : K), (∀ j, e j ≠ t) →
  inverse_taylor_reversed (∏ j, (X - C (e j))) t = ∏ j, (X - C (1 / (e j - t)))

def height_bound_conjecture_frame_height_scaling : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin M → L),
  Function.Injective e → (∀ j, e j ≠ 0) → (∀ j, e j ≠ 1) → ∀ η : ℝ,
    frame_height (∏ j, (X - C (e j))) ≤ η → frame_height_of_polynomial_at_point (∏ j, (X - C (e j))) 0 ≤ η →
      frame_height_of_polynomial_at_point (∏ j, (X - C (e j))) 1 ≤ η →
        (∀ j, logHeight₁ (e j) ≤ A * (finrank ℚ L + η)) ∧
          ∀ t : L, (∀ j, e j ≠ t) → logHeight₁ t ≤ A * (finrank ℚ L + η + frame_height_of_polynomial_at_point (∏ j, (X - C (e j))) t)

def frame_implies_height_bound : Prop := log_height_root_ratio_bound_frame_height_scaling → product_reciprocal_identity → height_bound_conjecture_frame_height_scaling

def coefficient_product_bounds : Prop := ∀ (L : Type) [Field L] [NumberField L] {M : ℕ} (e : Fin M → L) (i : ℕ),
  logHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ∑ j, logHeight₁ (e j) + M * finrank ℚ L * Real.log 2

def monic_linear_factorization : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), f.Monic → f.Separable →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e : Fin f.natDegree → L),
    Function.Injective e ∧ f.map (algebraMap F L) = ∏ j, (X - C (e j))

def frame_height_fundamental : Prop :=
  height_bound_conjecture_frame_height_scaling → coefficient_product_bounds → log_height_scaling_frame_height_scaling → height_and_height_function_scaling → monic_linear_factorization → height_bound_for_roots_of_separable_polynomials

end bounded_height_framework_2.height_bound_conjectures.Frame.measure_minkowski_constructions
