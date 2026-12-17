import Proofs.diophantine_lattice_approximation
import Proofs.rational_approximation_shadow
import Proofs.schanuel_growth_parameters
import Proofs.rational_approximation_lift_2
import Proofs.diophantine_sieve_bounds
import Proofs.sieve_approximation_bounds_2
import Proofs.degree_truncation_shift

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
structure _root_.bounded_height_framework.schanuel_constants_2.mirror_pair_structure (d : entropy_structure A) {s : Sc} (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : product_finite_type → ℤ
  Y : product_finite_type → ℤ
  h_loc : Loc X
  loc_y : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  is_rat_d_y1 : IsRat d y₁ ((bounded_height_framework.schanuel_constants_2.scale_param s) + 1) D₁
  rat_approximation : IsRat d y₂ ((bounded_height_framework.schanuel_constants_2.scale_param s) + 1) D₂
  lift_single_arg : bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.interpolation j α) X
  lift₂ : bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → equiv_relabeling_as_monodromy_matrix
  E₁ : ∀ p : divisibility_constraints_full C₀ s.J, product_finite_type → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : divisibility_constraints_full C₀ s.J, product_finite_type → ZMod ((p.1 : ℕ) ^ n)
  pair_AD_satisfies : ∀ p, uniform_random_variable (shifted_pair (E₁ p) (E₂ p))
  hat : ∀ p v, zmod_equidistribution_main s (span_scaled_element (E₁ p) (E₂ p) (pair_index_to_nat k v)) (loc_rename (g v) X) ∧ zmod_equidistribution_main s (E₂ p) (loc_rename (g v) Y)
abbrev _root_.bounded_height_framework.schanuel_constants_2.mirror_pair_structure.x {s : Sc} {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : bounded_height_framework.schanuel_constants_2.mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : divisibility_constraints_full C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := approximation_step_frobenius_approximation_convergence (𝒮 p).T j α (span_scaled_element (U.E₁ p) (U.E₂ p) (pair_index_to_nat k v)) (U.E₂ p)
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
