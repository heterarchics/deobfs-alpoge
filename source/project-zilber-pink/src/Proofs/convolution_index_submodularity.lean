import Proofs.modular_lattice_product
import Proofs.submodular_summability_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def index_join_meet_identities : Prop :=
  ∀ A : masking_structure, (∀ S : A.M.Sub Unit, A.sub_module_closure_inductive S → product_lattice_type.good_function_structure_probabilistic_independence_bounds (delta_object S)) ∧
    ∀ a b : product_lattice_type A, product_lattice_type.good_function_structure_probabilistic_independence_bounds a → product_lattice_type.good_function_structure_probabilistic_independence_bounds b → product_lattice_type.good_function_structure_probabilistic_independence_bounds (a ⊔ b) ∧ product_lattice_type.good_function_structure_probabilistic_independence_bounds (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (product_lattice_type.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (product_lattice_type.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (product_lattice_type.index a ℓ).toReal + ∑' ℓ, w ℓ * (product_lattice_type.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.prime_join_defect ℓ a.1 b.1

def telescoping_index_inequality : Prop :=
  ∀ (A : masking_structure) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, ideal_norm_height_bounds.antitone_bounded_sequence r Y → ideal_norm_height_bounds.antitone_bounded_sequence r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.sub_module_closure_inductive (Y j) ∧ A.sub_module_closure_inductive (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.prime_join_defect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (product_lattice_type.index (conv_sub_convolution r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (ideal_norm_height_bounds.conv r Y Z i)

def norm_convolution_properties : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → step_function_is_staircase y δ R → step_function_is_staircase z δ R →
    A.B.vec_single_of_vanishing ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal

def index_well_definedness : Prop :=
  ∀ (A : masking_structure) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z → step_function_is_staircase y δ R → step_function_is_staircase z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.prime_join_defect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.vec_single_of_vanishing ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ))

def prime_delta_bound : Prop :=
  ∀ (A : masking_structure) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.finite_step_range_condition y → A.finite_step_range_condition z → step_function_is_staircase y δ R → step_function_is_staircase z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.filter_add_step ℓ).atom_2 n = 0 →
      (A.filter_add_step ℓ).b y n + (A.filter_add_step ℓ).b z n - A.B.vec_single_of_vanishing ℓ y z ≤ (A.filter_add_step ℓ).b (y ⊞₂ z) n

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
