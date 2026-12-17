module

public import Proofs.additive_combinatorics_sieve_11
public import Proofs.surjective_isometry_units

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

structure approx_condition_D (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ) : Prop where
  beta_T_bounds : main_hypothesis_bundle_main_sieve_estimate c sc g
  h_z_lower_bound : 100 ≤ z
  kappa_z_bound : z ≤ S
  s_bound_t : S ^ c ≤ sc.T
  n_le_two_en : (sc.n : ℝ) ≤ z
  log_bound_34 : sc.n * Real.log sc.Y ≤ z
  lower_monotone_in_level : (g.K : ℝ) ≤ S
  exp_neg_keta_le_three_pow : Real.exp (g.K * g.η) ≤ 2
  eta_bound_7 : g.η ≤ (z ^ 3)⁻¹
  threshold_bound_5 : (g.β * sc.T) ^ c ≤ sc.G

def sum_of_integrals (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ)

def scaling_factor_spectral_character_approximation (sc : sieve_parameter_context) (g : Parameters) : ℝ := sc.n * g.β * Real.exp (g.K * g.η)

def _root_.additive_combinatorics_sieve.CoefficientData.weighted_sum_exp {g : Parameters} (s : CoefficientData g) : ℝ :=
  ∑ i ∈ Finset.range g.K, g.η * s.φ i * (s.f i * (g.β * Real.exp (i * g.η)))

structure Frame {σ : Type} [Fintype σ] (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ) (N : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) : Prop where
  card_le : (Fintype.card σ : ℝ) ≤ S
  n_at_least_eight : S ^ 20 ≤ N
  lattice_norm_exp_bound : (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ)
  tiles : ∀ α, g.consistent_weighting (a α)
  prime_power_norm_lower_bound : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α
  log_q_le_t : ∀ α, Real.log (q α) ≤ z
  h_dvd_q : ∀ α, Ω α ∣ q α
  frame_bound_2 : ∀ α, sc.T ^ c * Ω α ≤ q α
  omega_bound_5 : ∀ α, (q α : ℝ) ≤ 2 * sc.T ^ c * Ω α

def product_primes_containing {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (α : σ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => α ∈ A j), (Q j : ℕ)

variable (w : main_construction_data_additive_combinatorics_sieve)

def _root_.additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.apply_pl_b_to_v (P : Nat.Primes) (y z : w.A.M.F) : ℝ := (w.A.pl P).b y ((w.A.pl P).base_point z)

variable {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def _root_.additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α))
    (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) : w.A.M.F :=
  w.multi_sieve_apply (fun k : σ × Fin N => J k.1) X

def _root_.additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.build_mf_scaled_t (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) : w.A.M.F :=
  span_of_finset_pairwise (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))

def combine_zmod_values {σ : Type} [DecidableEq σ] {N : ℕ} {q q' ceiling_of_N : σ → ℕ} (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
    (X' : ∀ k : σ × Fin N, product_finite_type → ZMod (q' k.1)) : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1) :=
  fun k ω => if k.1 ∈ ch then X₁ k ω + ((E k ω).val : ZMod (q k.1)) + ((ceiling_of_N k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))
    else X₁ k ω

def _root_.additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.build_mf_from_x1_e {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q ceiling_of_N : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (ceiling_of_N α)] (ch : Finset σ) (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1)) : w.A.M.F :=
  span_of_finset_pairwise (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ ch) fun k =>
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k))

end spectral_character_approximation
