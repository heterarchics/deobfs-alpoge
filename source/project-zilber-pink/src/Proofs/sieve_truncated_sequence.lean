module
public import Proofs.entropy_step_convolution
public import Proofs.probabilistic_independence_isometry
public import Proofs.dense_orbit_bracket_invariance
public import Proofs.convex_cone_partial_sums
public import Proofs.zmod_approximation_equidistribution
public import Proofs.admissible_density_projection
public import Proofs.interval_indicator_bounds
public import Proofs.zeta_measure_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def prime_interval_and_condition_prop : Prop :=
  (∀ p : ℕ, entropy_decomposition_determinant.module_map_teichmuller.support_interval p = Set.Ioo 1 (p : ℝ)) ∧
    ∀ (p : ℕ) (η l : ℝ), entropy_decomposition_determinant.probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l ↔
      7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 1 ≤ entropy_decomposition_determinant.probabilistic_independence_bounds.lo η l ∧ entropy_decomposition_determinant.probabilistic_independence_bounds.hi_expand η l ≤ p

def step_function_bound_prop (A : matroid_structure_entropy_decomposition_determinant_3) : Prop :=
  ∀ (P : Nat.Primes) (y z : A.M.F), (Set.range z.step).Finite → (∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) →
    (A.pl P).b y ((A.pl P).nonunit_iff_valuation_lt_one z) ≤ fin_sum_inclusion (A.field_map P y).is_rat_of (A.field_map P z).is_rat_of

def sup_preservation_prop (A : matroid_structure_entropy_decomposition_determinant_3) : Prop :=
  ∀ (ℓ : Nat.Primes), ∀ U ∈ A.step_family, ∀ U' ∈ A.step_family, A.conjugate_tau ℓ (U ⊔ U') = A.conjugate_tau ℓ U ⊔ A.conjugate_tau ℓ U'

def predicate_monotone_in_radius_v2 (p : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (entropy_decomposition_determinant.module_map_teichmuller.support_interval p).indicator γ

def decreasing_truncated_sequence_prop (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, Measurable (a m)) ∧ (∃ B : ℝ≥0, ∀ m μ, a m μ ≤ B) ∧ (∀ m μ, a (m + 1) μ ≤ a m μ) ∧
    ∀ m, n ≤ m → a m = 0

def extract_fin_option (j : ℕ) (I : Set ℝ) : ℕ → ℝ → ℝ≥0 := fun m => if m < j then I.indicator 1 else 0

def mollifier_function_construction {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (E : saturation_set → ZMod (p ^ n)) : W.M.F :=
  span_of_finset_pairwise (Finset.range n) fun m => S.G (predicate_monotone_in_radius_v2 p (a m - a (m + 1))) n (m + 1) E

def mod_p_real (Q : ℕ) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := ∑' i : ℤ, γ (μ * (Q : ℝ) ^ i)

def exceptional_set_density_prop {m : ℕ} [NeZero m] (τ : ℝ) (E : saturation_set → ZMod m) (V : saturation_set → ℤ) : Prop :=
  proper_analytic_action_data E ∧ probability_x (fun ω => E ω ≠ real_span_lie m V ω) ≤ τ

def primes_up_to_additive_combinatorics_sieve_2 (x : ℝ) : Finset Nat.Primes := (Finset.range (⌊x⌋₊ + 1)).subtype Nat.Prime

def primes_in_interval_additive_combinatorics_sieve (x y : ℝ) : Finset Nat.Primes := (primes_up_to_additive_combinatorics_sieve_2 y).filter fun P => x ≤ (P : ℝ)

open Classical in
def small_primes_log_sum_bound (x y ε : ℝ) (Q : Nat.Primes → Prop) : Prop :=
  ∑ P ∈ (primes_in_interval_additive_combinatorics_sieve x y).filter (fun P => ¬ Q P), Real.log P ≤ ε * ∑ P ∈ primes_in_interval_additive_combinatorics_sieve x y, Real.log P

def zero_or_gamma_selector (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m => if m = 0 then γ else 0

structure prime_weight_structure where
  S : Finset Nat.Primes
  w : Nat.Primes → ℝ
  Λ : ℝ
  h_lambda_positive : 0 < Λ
  prime_lower_bound_2 : ∀ P ∈ S, 7 ≤ (P : ℕ)
  nonneg : ∀ P, 0 ≤ w P
  supp : ∀ P ∉ S, w P = 0
  gaussian_sum_one_dim_bound : ∑ P ∈ S, w P = 1
  schwarz_lemma_with_log_term : ∀ P ∈ S, w P ≤ Real.log P / Λ

namespace prime_weight_structure

def bounded_support_step (ω : prime_weight_structure) (lo hi : ℝ) : Prop := ∀ P ∈ ω.S, lo ≤ (P : ℝ) ∧ (P : ℝ) ≤ hi

def frame_prop_condition (ω : prime_weight_structure) (Y : ℕ) (ζ : ℝ) : Prop := ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + ζ)

open Classical in
def weight_exception_sum_bound (ω : prime_weight_structure) (ε : ℝ) (Q : Nat.Primes → Prop) : Prop := ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε

end prime_weight_structure

structure main_construction_data_additive_combinatorics_sieve where
  A : matroid_structure_entropy_decomposition_determinant_3
  d : entropy_structure A
  f_prime_additive : d.good_curve_structure 2000
  exact : sup_preservation_prop A
  implies_cohomological_bound_hypotheses_3 : prime_interval_and_condition_prop
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, dense_data_structure (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure (digits P)

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve)

def span_membership_set (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : saturation_set → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  if h : 7 ≤ (P : ℕ) then (w.core P).core_morphism_map (mollifier_function_construction (w.sys P h) n a E) else 0

def convolution_decomposition_under_partition (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : saturation_set → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).core_morphism_map ((w.digits P).convolution_decomposition_under_partition (predicate_monotone_in_radius_v2 P γ) e)

def approximation_sequence (x : w.A.M.F) (R B e : ℝ) : Prop := ∃ y, IsRat w.d y R B ∧ dist y x ≤ e

def permutation_encoding_structure (ω : prime_weight_structure) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) {q : ℕ} (X : saturation_set → ZMod q) (x : w.A.M.F) (e τ ε : ℝ) :
    Prop :=
  ω.weight_exception_sum_bound ε fun P => ∀ E : saturation_set → ZMod ((P : ℕ) ^ n), exceptional_set_density_prop τ E (inv_apply_2 X) → dist (w.A.field_map P x) (w.span_membership_set P n a E) ≤ e

structure approximation_structure_field_sieve_construction (ω : prime_weight_structure) (q : ℕ) [NeZero q] (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (saturation_set → ZMod q) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, proper_analytic_action_data X → (Y X).step_mean = 0
  fix : ∀ X, proper_analytic_action_data X → stabilizer_of_coloring X (Y X)
  approx : ∀ X, proper_analytic_action_data X → w.approximation_sequence (Y X) R B e
  names : ∀ X, proper_analytic_action_data X → w.permutation_encoding_structure ω n a X (Y X) e τ ε

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve
