module
public import Proofs.separable_polynomial_transform

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_conjectures.Frame.measure_minkowski_constructions
open Polynomial NumberField Height Module bounded_height_framework_2.height_bound_conjectures.Frame

def polynomial_height_decomposition : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), frame_coefficient_vector g ≠ 0 →
  frame_height g = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (sup_normalized_coefficient_mahler_type v.1 g) +
    ∑ᶠ w : FinitePlace F, Real.log (sup_normalized_coefficient_mahler_type w.1 g)

def root_separation_absolute_value : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (g : K[X]) (r r' : K),
  g.Monic → 2 ≤ g.natDegree → g.eval r = 0 → g.eval r' = 0 →
    w (r - r') ≤ 4 * sup_normalized_coefficient_mahler_type w g ∧ (IsNonarchimedean w → w (r - r') ≤ sup_normalized_coefficient_mahler_type w g)

def log_height_root_ratio_bound_frame_height_scaling : Prop := ∀ (L : Type) [Field L] [NumberField L] (g : L[X]) (r₁ r₂ r₃ : L), g.Monic →
  2 ≤ g.natDegree → g.eval r₁ = 0 → g.eval r₂ = 0 → g.eval r₃ = 0 → r₃ ≠ r₂ →
    logHeight₁ ((r₁ - r₂) / (r₃ - r₂)) ≤ frame_height g + finrank ℚ L * Real.log 4

def root_separation_main_implication : Prop := polynomial_height_decomposition → root_separation_absolute_value → log_height_root_ratio_bound_frame_height_scaling

def infinite_place_embedding_counts : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (φ : InfinitePlace F → ℝ), ∑ w : InfinitePlace L, (w.mult : ℝ) * φ (w.comap (algebraMap F L)) =
    finrank F L * ∑ v : InfinitePlace F, (v.mult : ℝ) * φ v

def finite_place_sup_log_scaling : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), x ≠ 0 →
    ∑ᶠ w : FinitePlace L, Real.log (⨆ i, w (algebraMap F L (x i))) =
      finrank F L * ∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (x i))

def log_height_scaling_frame_height_scaling : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), logHeight (fun i => algebraMap F L (x i)) = finrank F L * logHeight x

def sup_absolute_value_height : Prop := infinite_place_embedding_counts → finite_place_sup_log_scaling → log_height_scaling_frame_height_scaling

def height_and_height_function_scaling : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  (∀ g : F[X], frame_height (g.map (algebraMap F L)) = finrank F L * frame_height g) ∧
    ∀ (f : F[X]) (t : F), frame_height_of_polynomial_at_point (f.map (algebraMap F L)) (algebraMap F L t) = finrank F L * frame_height_of_polynomial_at_point f t

def frame_condition_implies_height_scaling : Prop := log_height_scaling_frame_height_scaling → height_and_height_function_scaling

end bounded_height_framework_2.height_bound_conjectures.Frame.measure_minkowski_constructions
