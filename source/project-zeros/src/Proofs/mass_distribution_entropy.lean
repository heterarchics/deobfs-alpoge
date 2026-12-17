module

public import Proofs.empty_module_11
public import Proofs.matroid_sublattice_closure
public import Proofs.empty_module_4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N]

structure mass_distribution_structure_entropy_decomposition_determinant_3 (N : Type) [class_with_size_at_least_two N] [DecidableEq N] where
  M : finite_strict_complete_distance.{0} ℚ
  mass : M.top_val = 1
  F : path_x N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → path_x N) (a : κ → ℝ)
    (g : Equiv.Perm (coordinate_function_space N)), (∀ i, (x i).filtration_data_field_galois_approximation) → is_renaming_perm g →
    finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (F ((x i).move g)).step (a i)) =
      finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (F (x i)).step (a i))
  normal : intersection_formula path_x.filtration_data_field_galois_approximation F
  add : ∀ (I I' : Finset N) (x x' : path_x N), x.filtration_data_field_galois_approximation → x'.filtration_data_field_galois_approximation → x.is_valid_path I → x'.is_valid_path I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : product_multiplicativity_entropy_decomposition_determinant path_x.filtration_data_field_galois_approximation F
  Δ : ℕ → functional_on_states_type N
  limit_of_primewise_limit : entropy_method_data path_x.filtration_data_field_galois_approximation (integrated_step_function F) Δ

def mass_distribution_structure_entropy_decomposition_determinant_2.mass_distribution_instance_construction (m : mass_distribution_structure_entropy_decomposition_determinant_2) : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.limit_of_primewise_limit⟩

structure homogeneous_eval_membership_relation (Q : path_x N → Prop) (J : functional_on_states_type N) (M : finite_strict_complete_distance.{0} ℚ) (F : path_x N → M.F) : Prop where
  mass : M.top_val = 1
  zero : F path_x.zero_2 = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure N ρ κ), s.is_basis_x Q → integrated_step_function F s = J s

def z_is_positive {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} (Q : path_x N → Prop) (F : path_x N → M.F) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
def step_of_pair {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} (Q : path_x N → Prop) (F : path_x N → M.F)
    (p : {x // Q x} × ℝ) : M.Sub Unit := (F p.1.1).step p.2

end entropy_decomposition_determinant
