module
public import Proofs.local_to_global_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial valuation_height_bounds_3.heights_valuations_kahler

def fraction_ring_polynomial_maps : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (mv_poly_ring_valuation_transcendence_main n), ∀ [℘.IsPrime],
  (¬ ∃ (K : Type) (_ : Field K) (_ : Algebra (algebraic_closure_mv_frac ℘) K) (t y : K), entropy_axioms_full (generic_polynomial ℘) t y) →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
      entropy_axioms_full G t y → bounded_bivariate_polynomial G n → ¬ weak_nullstellensatz_condition ℘ f (coeff_pair_eval n G)

def adjoin_eval_coefficients : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (mv_poly_ring_valuation_transcendence_main n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (algebraic_closure_mv_frac ℘) K] (t y : K), entropy_axioms_full (generic_polynomial ℘) t y → ¬ transcendental_extension_with_trivial_residues_heights_valuations_kahler (algebraic_closure_mv_frac ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      transcendental_extension_with_trivial_residues_heights_valuations_kahler F K' → entropy_axioms_full G t' y' → bounded_bivariate_polynomial G n → ¬ weak_nullstellensatz_condition ℘ f (coeff_pair_eval n G)

def prime_ideal_split_field_condition : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (mv_poly_ring_valuation_transcendence_main n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (algebraic_closure_mv_frac ℘) K] (t y : K), entropy_axioms_full (generic_polynomial ℘) t y → transcendental_extension_with_trivial_residues_heights_valuations_kahler (algebraic_closure_mv_frac ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      transcendental_extension_with_trivial_residues_heights_valuations_kahler F K' → entropy_axioms_full G t' y' → bounded_bivariate_polynomial G n → weak_nullstellensatz_condition ℘ f (coeff_pair_eval n G) →
        genus_2 F K' = genus_2 (algebraic_closure_mv_frac ℘) K

def main_implication_2 : Prop := fraction_ring_polynomial_maps → adjoin_eval_coefficients → prime_ideal_split_field_condition → field_ideal_alternative

end bounded_height_framework.valuation_transcendence_main
