import Proofs.sieve_data_framework
import Proofs.energy_gap_measure_concentration

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

def approximation_monotone_in_denominator_approximation_framework : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → shift_le_out Q x w → w ≤ w' → shift_le_out Q x w'
def mul_valuation_rule : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [shift_le_out Q x w] [shift_le_out Q y w'], shift_le_out Q (x * y) (w + w')
def add_valuation_rule : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [shift_le_out Q x w] [shift_le_out Q y w'], shift_le_out Q (x + y) (max w w' + 1)
def pow_valuation_rule : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [shift_le_out Q x w], shift_le_out Q (x ^ k) (k * w)
def sqrt_valuation_rule : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [shift_le_out Q x w], shift_le_out Q (√x) ((w + 1) / 2)
def integer_valuation_approximation_framework : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], shift_le_out Q (k : ℝ) k
def sum_valuation_bound_approximation_framework : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q → (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, shift_le_out Q (f i) w) → shift_le_out Q (∑ i ∈ s, f i) (k + w)

def smooth_number_monotone_approximation_framework : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.weight_exception_sum_bound m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.weight_exception_sum_bound m' q'
def smooth_number_additive_approximation_framework : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.weight_exception_sum_bound m q → S.weight_exception_sum_bound m' q' → S.weight_exception_sum_bound (m + m') fun P => q P ∧ q' P
def smooth_number_scalar_approximation_framework : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {ι : Type} (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.weight_exception_sum_bound m (r i)) → S.weight_exception_sum_bound (s.card * m) fun P => ∀ i ∈ s, r i P
def smooth_number_nonempty_approximation_framework : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (m : ℝ) (q : Nat.Primes → Prop),
  S.weight_exception_sum_bound m q → m < S.W.card → ∃ P ∈ S.W, q P
def smooth_number_zero_approximation_framework : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.weight_exception_sum_bound 0 q
def smooth_number_log_bound : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (f : Nat.Primes → ℝ) (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.weight_exception_sum_bound (2 * T / ε) fun P => f P ≤ ε
def smooth_number_unit_coprime : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (u : ℤ) (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.weight_exception_sum_bound (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

open Classical in
def main_construction_property_approximation_framework {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → probabilistic_independence_bounds.hi_expand ((Real.log J)⁻¹ ^ 2) l ≤ probabilistic_independence_bounds.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').variance_bound_property ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : saturation_set → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → probabilistic_independence_bounds.equidistribution_bound_probabilistic_independence_bounds J z L →
        ∃ (y : A.M.F) (option_condition : Finset ℕ), A.finite_step_range_condition y ∧ y.step_mean = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * probabilistic_independence_bounds.lo ((Real.log J)⁻¹ ^ 2) l *
            probabilistic_independence_bounds.log_ratio_expr ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (option_condition.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ option_condition → ∀ (E : saturation_set → ZMod ((p : ℕ) ^ n)) (I : Finset pair_index_type_entropy_decomposition_determinant), proper_analytic_action_data E →
            tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker E) I → tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker L) I →
            probabilistic_independence_bounds.approx_probability I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.field_map p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

def construction_with_parameters : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (c₀ : ℝ), d.good_curve_structure c₀ → ∀ (n C₀ m b c : ℕ) (C₁ J : ℝ),
  10 ≤ C₀ → n ≤ m → C₀ ≤ m → C₁ ≤ m → c₀ ≤ m → 17 * 1755 ^ n + m + 5 ≤ b → 1729 * 2 ^ n ≤ c →
  10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J → Real.log J ^ (b * c) ≤ J →
  main_construction_property_approximation_framework d (fun p _ _ _ 𝒥 => module_map_teichmuller.good_combinatorial_property (p := p) 𝒥) n C₀ C₁ b (max (b * c) (10 * ((n + 4) * C₀ + 21))) J

def existence_of_smooth_structure : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ), d.good_curve_structure c₀ → growth_param_conditions n b C c₀ J (Real.log J) →
  main_construction_property_approximation_framework d (fun p _ _ _ 𝒥 => module_map_teichmuller.good_combinatorial_property (p := p) 𝒥) n 10 2 b C J →
  ∃ W : main_construction_data_additive_combinatorics_sieve d n, W.J = J ∧ W.b = b ∧ W.C = C ∧ W.c₀ = c₀

def mem_sup_iff_sub_mul (M n : ℕ) : ℕ := max (max n 10) M
def coefficient_sum_norm (M n : ℕ) : ℕ := 17 * 1755 ^ n + mem_sup_iff_sub_mul M n + 5
def W_divisibility_four (n : ℕ) : ℕ := 1729 * 2 ^ n
def composite_bound_approximation_framework (M n : ℕ) : ℕ := max (coefficient_sum_norm M n * W_divisibility_four n) (10 * ((n + 4) * 10 + 21))

def expanded_bound (M n : ℕ) : ℕ := composite_bound_approximation_framework M n + 10 * (coefficient_sum_norm M n + 30) + coefficient_sum_norm M n * W_divisibility_four n
def exists_group_bounded_array (M n : ℕ) : ℕ := expanded_bound M n ^ 2 + 10 ^ 6 * (mem_sup_iff_sub_mul M n + 1) ^ 3 + composite_bound_approximation_framework M n + 11 * n + 20 + 10 ^ 30
def SubmoduleExpression (M n : ℕ) : ℕ := 3 ^ exists_group_bounded_array M n

def main_log_inequality_prop : Prop := ∀ (M n : ℕ) (J : ℝ), (SubmoduleExpression M n : ℝ) ≤ J → spec_condition_a ≤ Real.log J ∧
  10 ^ 6 * ((mem_sup_iff_sub_mul M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧ Real.log J ^ (coefficient_sum_norm M n * W_divisibility_four n) ≤ J ∧
  ∀ c₀ : ℝ, c₀ ≤ M → growth_param_conditions n (coefficient_sum_norm M n) (composite_bound_approximation_framework M n) c₀ J (Real.log J)

def existence_of_witness_prop_approximation_framework_3 : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (c₀ : ℝ) (M : ℕ), d.good_curve_structure c₀ → c₀ ≤ M →
  ∀ (n : ℕ) (J : ℝ), (SubmoduleExpression M n : ℝ) ≤ J →
    ∃ W : main_construction_data_additive_combinatorics_sieve d n, W.J = J ∧ W.c₀ = c₀ ∧ W.b = coefficient_sum_norm M n ∧ W.C = composite_bound_approximation_framework M n ∧ W ∈ {W : main_construction_data_additive_combinatorics_sieve d n | spec_condition_a ≤ W.t}

def sieve_existence_proposition : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (option_condition : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊W.t ^ (W.b + 5)⌋₊) ∧ height_reduction_structure d W.c₀ W.b W.C W.J (entropy_bound_function W.J W.Λ) W.ζ j z (probabilistic_independence_bounds.shifted_index_map z 0) y option_condition err

def multilinear_sum_bound_prop : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ → ∀ (a : σ × Fin n → ℝ≥0),
  interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) → ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ) (l : ℝ),
  𝒥.variance_bound_property → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ probabilistic_independence_bounds.hi_expand η x ≤ l) → 2 * k + 8 ≤ p →
  minkowski_lower_bound_condition (scaled_indicator 𝒥) (∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.log_ratio_expr η) α γ a k
    (η * (n * ∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.log_ratio_expr η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def power_inequality_prop_approximation_framework : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (prime_count_in_range J : ℝ)

def witness_parameter_bounds_prop : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n),
  ((nat_ceil_pow W.b W.J : ℕ) : ℝ) ^ 2 / 3 ≤ entropy_bound_function W.J W.Λ ∧ entropy_bound_function W.J W.Λ ≤ module_map_teichmuller.energy_sum (inv_sq W.J) W.Λ ∧
  module_map_teichmuller.energy_sum (inv_sq W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * entropy_bound_function W.J W.Λ ∧
  module_map_teichmuller.energy_sum (inv_sq W.J) W.Λ ≤ 2 / 5 * ((nat_ceil_pow W.b W.J : ℕ) : ℝ) ^ 2

def prime_finset_from_J (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace main_construction_data_additive_combinatorics_sieve
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n)
def floor_t_pow_b_plus_5 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def three_div_sqrt_t : ℝ := 3 / √W.t
def def_sieve_inequality_chain_bounds_2 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def def_sieve_inequality_chain_bounds_3 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def def_sieve_inequality_chain_bounds_4 : ℝ := √(2 * n) * inv_sq W.J * (nat_ceil_pow W.b W.J : ℝ)
def weighted_sum_bound_smooth_number_sieve_bounds (k : ℕ) (s : ℝ) : ℝ := inv_sq W.J * (n * entropy_bound_function W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (nat_ceil_pow W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end main_construction_data_additive_combinatorics_sieve

def prime_set_approximation_property : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (prime_count_in_range J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((prime_finset_from_J J) \ B).card ∧
    ∀ P ∈ prime_finset_from_J J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J
def prime_approx_conditional_approximation_framework : Prop := power_inequality_prop_approximation_framework → prime_set_approximation_property

def main_approximation_existence_approximation_framework : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y W.floor_t_pow_b_plus_5 ∧ d.D y ≤ (1 + W.three_div_sqrt_t) * ((j : ℕ) + 1) * entropy_bound_function W.J W.Λ * z + W.def_sieve_inequality_chain_bounds_2 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * prime_count_in_range W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ prime_finset_from_J W.J, P ∉ B → ∃ E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (fun _ : Unit => probabilistic_independence_bounds.shifted_index_map z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.field_map P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.def_sieve_inequality_chain_bounds_3
def hypothesis_implies_approximation_diophantine_sieve_construction : Prop := sieve_existence_proposition → main_approximation_existence_approximation_framework

def moment_and_weight_bounds : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n),
  (∀ P ∈ prime_finset_from_J W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    minkowski_lower_bound_condition (W.ζ P) (entropy_bound_function W.J W.Λ) α γ a k (W.weighted_sum_bound_smooth_number_sieve_bounds k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.weighted_sum_bound_smooth_number_sieve_bounds k s ∧ W.weighted_sum_bound_smooth_number_sieve_bounds k s ≤ n * ((nat_ceil_pow W.b W.J : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def hypothesis_implies_zeta_bound_diophantine_sieve_construction_2 : Prop := multilinear_sum_bound_prop → moment_and_weight_bounds

def character_sum_properties : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n), ∀ P ∈ prime_finset_from_J W.J,
  minkowski_functional_axioms (W.ζ P) (entropy_bound_function W.J W.Λ) (sum_lo_times W.J W.Λ) (nat_ceil_pow W.b W.J) ∧
  module_map_teichmuller.global_zeta_properties (W.ζ' P) (module_map_teichmuller.energy_sum (inv_sq W.J) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    proper_analytic_action_data (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.def_sieve_inequality_chain_bounds_4 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    proper_analytic_action_data (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def set_extension_property : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : chain_threshold_structure d n, automorphic_data_axioms S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def main_conditional_chain : Prop := prime_set_approximation_property → main_approximation_existence_approximation_framework → moment_and_weight_bounds → character_sum_properties → witness_parameter_bounds_prop → set_extension_property

def sieve_error_bounds : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ), automorphic_data_axioms S b J t →
  growth_param_conditions n b C S.c₀ J t → S.sieve_constant ≤ 5 * J ^ 5 ∧ S.transpose_2 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.mutual_info_fano_fintype p ≤ S.lam / t ^ 6

def all_hypotheses_conjunction_approximation_framework : Prop :=
  approximation_monotone_in_denominator_approximation_framework ∧ mul_valuation_rule ∧ add_valuation_rule ∧ pow_valuation_rule ∧ sqrt_valuation_rule ∧ integer_valuation_approximation_framework ∧ sum_valuation_bound_approximation_framework ∧
  smooth_number_monotone_approximation_framework ∧ smooth_number_additive_approximation_framework ∧ smooth_number_scalar_approximation_framework ∧ smooth_number_nonempty_approximation_framework ∧ smooth_number_zero_approximation_framework ∧ smooth_number_log_bound ∧ smooth_number_unit_coprime ∧
  existence_of_witness_prop_approximation_framework_3 ∧ set_extension_property ∧ sieve_error_bounds

end bounded_height_framework.E
