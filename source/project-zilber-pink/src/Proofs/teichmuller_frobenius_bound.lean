import Proofs.witt_vector_frobenius_4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def embedding_matrix (y : witt_vector_over_Zp p) : Matrix Unit Bool (witt_vector_over_Zp p) := Matrix.of fun _ b => if b then y else 1

def bool_indexed_family_zmod (Z X : saturation_set → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → saturation_set → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def teichmuller_shift_condition (ξ : encoding_function_type W n) (V : Bool → saturation_set → ZMod (p ^ n)) (L : ZMod (p ^ n) → filtration_pair W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (positive_valuation_set p)ˣ) (y : witt_vector_over_Zp p) (a : Unit × Fin n → ℝ≥0),
    cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub ((L z).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • ξ V (embedding_matrix y) a)
      (ξ V (embedding_matrix ((z.val : witt_vector_over_Zp p) + WittVector.teichmuller p ((t⁻¹ : (positive_valuation_set p)ˣ) : positive_valuation_set p) * (y - (z.val : witt_vector_over_Zp p)))) a)

def teichmuller_addition_condition (ξ : encoding_function_type W n) (V : Bool → saturation_set → ZMod (p ^ n)) (L : ZMod (p ^ n) → filtration_pair W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : positive_valuation_set p) (y : witt_vector_over_Zp p) (a : Unit × Fin n → ℝ≥0),
    cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub (witt_unitary_conjugation L D w (inverse_iterate_frobenius D t)) • ξ V (embedding_matrix y) a)
      (ξ V (embedding_matrix (y + WittVector.teichmuller p t * (w.val : witt_vector_over_Zp p))) a)

def asymptotic_frobenius_bound_witt_vector_fundamentals_2 {D : dense_data_structure W} (S : zeta_measure_structure D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : encoding_function_type W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)) (X : equivariant_zeta_structure o Ω (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)))
    (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : finite_strict_complete_distance.preserves_length φ), full_level_property S U lam o ξ →
    (∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι N) → ∀ z : witt_vector_over_Zp p, ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ x : witt_vector_over_Zp p, (WittVector.frobenius)^[D + o] x = z →
        witt_congruence_pair (units_to_order_iso_sub (witt_unitary_product (fun y => (X.lift_additivity_formula y).map hφ) D x) • ((X.lift_additivity_formula 0).map hφ).up)
          (ξ (bool_indexed_family_zmod (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p o)) 0) (embedding_matrix z) (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
