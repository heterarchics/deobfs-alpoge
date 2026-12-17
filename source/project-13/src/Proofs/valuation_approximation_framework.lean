import Proofs.sieve_data_framework
import Proofs.shifted_submodule_measure

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

def approximation_monotone_in_denominator_approximation_framework : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → bounded_by_m Q x w → w ≤ w' → bounded_by_m Q x w'
def valuation_mul_additive_approximation_framework : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [bounded_by_m Q x w] [bounded_by_m Q y w'],
    bounded_by_m Q (x * y) (w + w')
def valuation_add_subadditive : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [bounded_by_m Q x w] [bounded_by_m Q y w'],
    bounded_by_m Q (x + y) (max w w' + 1)
def pow_valuation_rule : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [bounded_by_m Q x w], bounded_by_m Q (x ^ k) (k * w)
def sqrt_valuation_rule : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [bounded_by_m Q x w], bounded_by_m Q (√x) ((w + 1) / 2)
def integer_valuation_approximation_framework : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], bounded_by_m Q (k : ℝ) k
def valuation_sum_bound_approximation_framework : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q →
    (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, bounded_by_m Q (f i) w) → bounded_by_m Q (∑ i ∈ s, f i) (k + w)

def sieve_monotone : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.almost_every_def m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.almost_every_def m' q'
def sieve_additive : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.almost_every_def m q → S.almost_every_def m' q' → S.almost_every_def (m + m') fun P => q P ∧ q' P
def sieve_scalar_mult : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {ι : Type}
    (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.almost_every_def m (r i)) → S.almost_every_def (s.card * m) fun P =>
      ∀ i ∈ s, r i P
def sieve_nonempty : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (m : ℝ)
    (q : Nat.Primes → Prop),
  S.almost_every_def m q → m < S.W.card → ∃ P ∈ S.W, q P
def sieve_trivial_zero : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n)
    (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.almost_every_def 0 q
def sieve_log_sum_bound : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (f : Nat.Primes → ℝ)
    (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.almost_every_def (2 * T / ε) fun P => f P ≤ ε
def sieve_unit_exp_bound : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (u : ℤ) (T : ℝ), u ≠ 0 →
    (|u| : ℝ) ≤ Real.exp T →
  S.almost_every_def (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

def threshold_max_approximation_framework (M n : ℕ) : ℕ := max (max n 10) M
def exponent_bound_approximation_framework (M n : ℕ) : ℕ := 17 * 1755 ^ n + threshold_max_approximation_framework M n + 5
def power_of_two_bound_approximation_framework (n : ℕ) : ℕ := 1729 * 2 ^ n
def threshold_bound_approximation_framework (M n : ℕ) : ℕ := max (exponent_bound_approximation_framework M n * power_of_two_bound_approximation_framework n) (10 * ((n + 4) * 10 + 21))
def extended_threshold (M n : ℕ) : ℕ := threshold_bound_approximation_framework M n + 10 * (exponent_bound_approximation_framework M n + 30) + exponent_bound_approximation_framework M n * power_of_two_bound_approximation_framework n

def sieve_separation_bound : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
    ∀ (a : σ × Fin n → ℝ≥0),
  interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
      ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) (l : ℝ),
  𝒥.variance_and_distance_property → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ probabilistic_independence_bounds.hi_embedding η x ≤ l) → 2 * k + 8 ≤ p →
  minkowski_lower_bound_condition (pairing_map 𝒥) (∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.eval_option_pl_u η) α γ a k
    (η * (n * ∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.eval_option_pl_u η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def power_inequality_prop_approximation_framework : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (prime_count_in_range J : ℝ)

def prime_interval_from_J (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
    Nat.Prime).subtype Nat.Prime

namespace sieve_data_bundle
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : sieve_data_bundle d n)
def floor_t_pow_b_plus_5 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def three_div_sqrt_t : ℝ := 3 / √W.t
def def_sieve_inequality_chain_bounds_2 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def def_sieve_inequality_chain_bounds_3 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def def_sieve_inequality_chain_bounds_4 : ℝ := √(2 * n) * inv_sq W.J * (nat_ceil_pow W.b W.J : ℝ)
def weighted_sum_bound_smooth_number_sieve_bounds (k : ℕ) (s : ℝ) : ℝ := inv_sq W.J * (n * sum_lo_sq_times W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (nat_ceil_pow W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end sieve_data_bundle

def prime_set_cardinality_bound_approximation_framework : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (prime_count_in_range J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((prime_interval_from_J J) \ B).card ∧
    ∀ P ∈ prime_interval_from_J J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧
        Real.log (P : ℕ) ≤ 11 * Real.log J
def prime_approx_conditional_approximation_framework : Prop := power_inequality_prop_approximation_framework → prime_set_cardinality_bound_approximation_framework

def sieving_bound_property : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ),
    large_params_struct S b J t →
  growth_param_conditions n b C S.c₀ J t → S.sieve_constant ≤ 5 * J ^ 5 ∧ S.sqrt_eight_lambda_eta ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.entropy_bound_expression p ≤ S.lam / t ^ 6

def main_hypotheses_conjunction_approximation_framework_3 : Prop :=
  approximation_monotone_in_denominator_approximation_framework ∧ valuation_mul_additive_approximation_framework ∧ valuation_add_subadditive ∧ pow_valuation_rule ∧ sqrt_valuation_rule ∧ integer_valuation_approximation_framework ∧ valuation_sum_bound_approximation_framework ∧
  sieve_monotone ∧ sieve_additive ∧ sieve_scalar_mult ∧ sieve_nonempty ∧ sieve_trivial_zero ∧ sieve_log_sum_bound ∧ sieve_unit_exp_bound ∧
  sieving_bound_property

end bounded_height_framework.E
