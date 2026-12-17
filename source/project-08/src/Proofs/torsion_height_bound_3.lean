module
public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def torsion_point_height_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))) (ξ : L), W.Δ ≠ 0 → p.Prime → security_parameter_bound ≤ p →
    IsPrimitiveRoot ξ 12 → addOrderOf T = p → (∀ w ∈ S, specialization_data_valuation_height_bounds_5 W p T w) →
      ht (j_invariant_variant W) ≤ log p ^ 3 ∨
        (∑ w ∈ S, (local_deficiency w (algebraMap F L (j_invariant_variant W * (j_invariant_variant W - 1728))) : ℝ) *
          log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (j_invariant_variant W) / 5000 + log p ^ 3

def reduction_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    tower_exponent_bound_valuation_height_bounds_5_2 ≤ p → 120 * finrank ℚ F + 1 < p → ¬ galois_equivariant_torsion_embedding W p →
      j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + log p ^ 2

def main_assembly_valuation_height_bounds_5 : Prop :=
  p_torsion_product_number_field_valuation_height_bounds_5_3 → galois_group_eigenvalue_or_full → galois_image_classification → torsion_point_height_bound_valuation_height_bounds_5_3 → galois_conjugation_torsion →
    number_field_height_valuation_bounds → two_torsion_galois_height_bound → modular_representation_height_bound → height_bound_disjunction → reduction_height_bound →
      height_log_bound_statement

end valuation_height_bounds_4
