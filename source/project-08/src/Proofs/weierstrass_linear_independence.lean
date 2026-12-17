module
public import Proofs.mod_p_galois_torsion

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain

open diophantine_approximation_height_bounds Real Module Matrix Complex
open scoped Classical

def shifted_set_linear_independence_condition (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
    p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
    LinearIndependent ℂ fun i m => sum_weierstrass_p_squared Λ (S i m)

def sigma_four_converges_to_p_sq : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 / (z - ω) ^ 4) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def lattice_mod_shift_decay : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)), good_basis_structure_valuation_transcendence_main Λ → 0 ∉ s →
    ∑ a ∈ s, ‖6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2 - Λ.g₂ / 2‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4

def main_chain_weierstrass : Prop := lattice_norm_and_truncation_bounds → sigma_four_converges_to_p_sq → lattice_mod_shift_decay

def linear_independent_spanning_rank : Prop :=
  ∀ (ι X : Type) [Fintype ι] (F : ι → X → ℂ) (x : ι → X), ∃ s : Finset ι,
    LinearIndependent ℂ (fun i : s => F i) ∧
      ‖∑ i, F i (x i)‖ ^ 2 ≤ s.card * ∑ i, ∑ j, ‖F i (x j)‖ ^ 2

def main_chain_cauchy_schwarz : Prop := matrix_column_space → linear_independent_spanning_rank

def period_pair_torsion_bounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (ι : Type) [Fintype ι]
    (S : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (δ : ℂ),
    good_basis_structure_valuation_transcendence_main Λ → (∀ i m, 0 ∉ S i m) → (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
    (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) → (∀ i, sum_weierstrass_p_squared Λ (S i (x i)) = δ) →
    (p : ℝ) ^ 4 * (180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4) ^ 2 ≤ 10 ^ 4 * Fintype.card ι * A.ncard * ‖δ‖ ^ 2 →
      shifted_set_linear_independence_condition p Λ A

def main_chain_final : Prop := linear_independent_spanning_rank → lattice_mod_shift_decay → period_pair_torsion_bounds

def standard_basis_vector_weierstrass_norm_bound_main_chain (p : ℕ) : Fin 2 → ZMod p := Pi.single 0 1

def coset_finset {p : ℕ} [NeZero p] (u ν : Fin 2 → ZMod p) : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun a => ∃ t : ZMod p, a = u + t • ν

def zmodp_eigenspace_cardinality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ZMod p), 3 ≤ p → ν ≠ 0 → (∀ t : ZMod p, standard_basis_vector_weierstrass_norm_bound_main_chain p ≠ t • ν) →
    ∃ (S : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (eigenspace_of_vector ν).ncard = p ^ 3 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ eigenspace_of_vector ν, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ eigenspace_of_vector ν, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = coset_finset (standard_basis_vector_weierstrass_norm_bound_main_chain p) ν

def partition_existence_for_matrix_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 3 ≤ p → trace_zero_nonsingular_det J →
    ∃ (S : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p))
      (x : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (span_of_identity_and_J J).ncard = p ^ 2 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ span_of_identity_and_J J, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ span_of_identity_and_J J, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = {standard_basis_vector_weierstrass_norm_bound_main_chain p}

def lattice_lift_norm_lower_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → good_basis_structure_valuation_transcendence_main Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → eigenspace_of_vector ν = eigenspace_of_vector (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖sum_weierstrass_p_squared Λ (coset_finset (standard_basis_vector_weierstrass_norm_bound_main_chain p) ν)‖

def norm_bound_implication_chain_weierstrass_norm_bound_main_chain_2 : Prop := lattice_norm_and_truncation_bounds → sigma_four_converges_to_p_sq → lattice_lift_norm_lower_bound

def singleton_norm_lower_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair), 10 ^ 8 ≤ p → good_basis_structure_valuation_transcendence_main Λ →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖sum_weierstrass_p_squared Λ {standard_basis_vector_weierstrass_norm_bound_main_chain p}‖

def singleton_bound_implication_chain_weierstrass_norm_bound_main_chain_3 : Prop := lattice_norm_and_truncation_bounds → sigma_four_converges_to_p_sq → singleton_norm_lower_bound

def orbit_property_under_no_small_lift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → good_basis_structure_valuation_transcendence_main Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → eigenspace_of_vector ν = eigenspace_of_vector (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) → shifted_set_linear_independence_condition p Λ (eigenspace_of_vector ν)

def orbit_property_implication_chain_weierstrass_norm_bound_main_chain_2 : Prop := period_pair_torsion_bounds → zmodp_eigenspace_cardinality → lattice_lift_norm_lower_bound → orbit_property_under_no_small_lift

def matrix_orbit_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 10 ^ 8 ≤ p → good_basis_structure_valuation_transcendence_main Λ → trace_zero_nonsingular_det J →
    shifted_set_linear_independence_condition p Λ (span_of_identity_and_J J)

def matrix_orbit_property_implication_chain : Prop := period_pair_torsion_bounds → partition_existence_for_matrix_condition → singleton_norm_lower_bound → matrix_orbit_property

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain
