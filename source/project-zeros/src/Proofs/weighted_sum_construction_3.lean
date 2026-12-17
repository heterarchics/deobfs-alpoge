module
public import Proofs.sieve_weighted_indicator
public import Proofs.sieve_equidistribution_estimate
public import Proofs.gauss_sum_moment_function
public import Proofs.residue_sieve_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

open Classical in
def weighted_sum_over_partition (g : Parameters) (f : ℕ → ℕ) : ℝ → ℕ := fun μ =>
  ∑ i ∈ Finset.range g.K, if μ ∈ g.pairing_map i then f i else 0

def optional_nnreal_val (k : ℕ) : option_int_type → ℝ≥0
  | none => k
  | some _ => 0

def construct_from_J {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} [NeZero q] (m k : ℕ)
    (J : w.field_sieve_data sc q a) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0) (R : ℕ) : approximation_data_field_sieve_construction w (Unit × Fin (m + 1) → ZMod q') :=
  scaled_combination_filter ϖ R fun v => sieve_equidistribution.indicator_map (fun _ : Unit × Fin (m + 1) => q') v (optional_nnreal_val k v)
    (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (m + 1) => q) (optional_nnreal_val k v) fun _ => J)

def build_W_prime_M_F_from_E {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : Parameters) (f : ℕ → ℕ) (P : Nat.Primes)
    (E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then truncation_cone_approximation.weighted_average_moment_function (w.sys P h) n ϖ m k (weighted_sum_over_partition g f) fun o i => E o ((), i) else 0

def make_tuple (r m k n : ℕ) (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) : mono_data m := fun i j μ =>
  (if j < n then ((5 * r - k : ℕ) : ℝ≥0) else 0) + (5 * m : ℝ≥0) * pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i) j μ

def build_cone_element_from {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (r m k n : ℕ) (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) (P : Nat.Primes)
    (E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h) n (make_tuple r m k n g i₀ kl uniform_zero_bound) fun o i => E o ((), i) else 0

def truncated_weighted_sum_by_index (g : Parameters) (f : ℕ → ℕ) (r k : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if (α.2 : ℕ) < k then 0 else weighted_indicator_sum_sieve_approximation_2 g f

def truncated_weighted_sum_above_index (g : Parameters) (f : ℕ → ℕ) (r m : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if m < (α.2 : ℕ) then 0 else weighted_indicator_sum_sieve_approximation_2 g f

def construct_from_J1_J2 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {f : ℕ → ℕ} {Q : ℕ} [NeZero Q] (r k m : ℕ)
    (J₁ : ∀ α, w.field_sieve_data sc Q (truncated_weighted_sum_by_index g f r k α)) (multiplicative_map_structure : ∀ α, w.field_sieve_data sc Q (truncated_weighted_sum_above_index g f r m α)) (q' : ℕ) [NeZero q']
    (ϖ : ℝ≥0) (R : ℕ) : approximation_data_field_sieve_construction w (Unit × Fin (r + 1) → ZMod q') :=
  scaled_combination_filter ϖ R fun v => match v with
    | none => sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') none 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 multiplicative_map_structure)
    | some u => sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') (some u) 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 J₁)

def build_cone_element_from_a {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {r : ℕ} (n : ℕ) (a : mono_data r) (P : Nat.Primes)
    (E : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h) n a fun o i => E o ((), i) else 0

def restrict_fin_range {P : Nat.Primes} {n r : ℕ} (k m : ℕ) (E : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) :=
  fun o α => truncation_cone_approximation.comp_2 r k m (fun l => E o ((), l)) α.2

end spectral_character_approximation.normalization_structure
