module

public import Proofs.cone_weight_admissible_seminorm
public import Proofs.coprime_polynomial_height

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.cone_sequence_polynomial_identities

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.coprime_polynomial_existence spectral_character_approximation.Filter spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds

def coprime_valuation_condition_cone_sequence_polynomial_identities (p : ℕ) [Fact p.Prime] (f g : (ZMod p)[X]) (e : Fin 3 → ℕ) (t : option_int_type) : Prop :=
  IsCoprime f g ∧ 1 ≤ max_nat_degree f g ∧
    (∀ v, e v ≠ 0 → lifted_one_point_eval f g (onepoint_embedding_zmodp_to_k p (option_int_type.mk_word p (Q_to_B v))) = onepoint_embedding_zmodp_to_k p (option_int_type.mk_word p (Q_to_B v)) ∧
      e v ≤ lifted_resultant_count f g (onepoint_embedding_zmodp_to_k p (option_int_type.mk_word p (Q_to_B v)))) ∧
    onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (t.mk_word p) = lifted_one_point_eval f g (onepoint_embedding_zmodp_to_k p (option_int_type.mk_word p (some 0)))

def indicator_min_truncation (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => min a ((k : ℝ) * μ).toNNReal

def indicator_complement_truncation (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => a - ((k : ℝ) * μ).toNNReal

end spectral_character_approximation.Filter.cone_sequence_polynomial_identities
