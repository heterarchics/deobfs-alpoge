module

public import Proofs.cell_distance_bound
public import Proofs.action_distance_zmod_shift
public import Proofs.weighted_integral_cone
public import Proofs.weighted_entropy_defs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def energy_difference (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  weighted_integral_sum_additive_combinatorics_sieve n a a + weighted_integral_sum_additive_combinatorics_sieve n b b - 2 * weighted_integral_sum_additive_combinatorics_sieve n a b

def zmod_add_from_other_mod (Q Q' : ℕ) (x : ZMod Q) (d : ZMod Q') : ZMod Q :=
  x + ((d.val : ℕ) : ZMod Q)

def sieve_condition (sc : sieve_parameter_context) : Prop :=
  (10 : ℝ) ^ 5000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) ∧ sc.e ≤ sc.T ^ (-20 : ℝ)

def sieve_decay_power (sc : sieve_parameter_context) (k : ℕ) : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ k))

def sieve_decay_level3 (sc : sieve_parameter_context) : ℝ := sieve_decay_power sc 3

structure approximation_structure_zmod_equidistribution_main {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ζ : structure_with_cell_distance_bound w sc q a) : Prop where
  sq_norm_eq_integral_sq : ∀ X : product_finite_type → ZMod q, uniform_random_variable X → |norm_from_origin (ζ.Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n a a| ≤ 1 / sc.T
  zmod_equidist_cond : ∀ X : product_finite_type → ZMod q, uniform_random_variable X →
    |inner_product_form (ζ.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) - single_weight_integral_sum sc.n a| ≤ 1 / sc.T
  approx : ∀ X : product_finite_type → ZMod q, uniform_random_variable X → w.approximation_sequence (ζ.Y X) sc.G sc.G (1 / sc.T)

def type_II_sum_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (a : ℕ → ℝ → ℝ≥0) (q' : ℕ) [NeZero q'] : Prop :=
  ∀ (Q : ℕ) [NeZero Q], (q' : ℝ) * sc.T ^ 4 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ J : w.field_sieve_data sc Q a,
    ∀ (B : product_finite_type → ZMod Q) (X : product_finite_type → ZMod q'), uniform_random_variable (fun o => (B o, X o)) →
      inner_product_form (J.Y (shift_label B (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ (sc.T ^ 3)⁻¹

end spectral_character_approximation.zmod_equidistribution_main
