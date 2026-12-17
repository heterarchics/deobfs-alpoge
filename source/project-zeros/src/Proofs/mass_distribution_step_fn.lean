module

public import Proofs.empty_module_placeholder_2
public import Proofs.size_index_type_instances

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

open Classical in
def matroid_structure_entropy_decomposition_determinant_4.Sub.equiv_prod {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : κ => S) ⊓
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : ι => T).preimage_2 fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {K : Type} [Field K]

def weighted_sup_of_submodules {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun j => (v j i : K)) (U i)

open Classical in
def integrated_step_function {M : finite_strict_complete_distance.{u} K} (F : path_x N → M.F) : functional_on_states_type N := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules s.v fun i => (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

def step_function_set {M : finite_strict_complete_distance.{u} K} (Q : path_x N → Prop) (F : path_x N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.is_valid_path I ∧ U = (F x).step a}

def product_multiplicativity_entropy_decomposition_determinant {M : finite_strict_complete_distance.{u} K} (Q : path_x N → Prop) (F : path_x N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set Q F I) ι S → matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set Q F I') κ T →
    finite_strict_complete_distance.is_pow_of_succ (M := M) (S.equiv_prod T) = finite_strict_complete_distance.is_pow_of_succ S * finite_strict_complete_distance.is_pow_of_succ T

def intersection_formula {M : finite_strict_complete_distance.{u} K} (Q : path_x N → Prop) (F : path_x N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : path_x N), Q x → Q x' → path_x.comparable_admissible_path_inner_product I x x' → ∀ p q r : ℝ,
    p ^ 2 = path_x.pairing_formula_via_coefficients I x x → p * q = path_x.pairing_formula_via_coefficients I x x' →
    q ^ 2 + r ^ 2 = path_x.pairing_formula_via_coefficients I x' x' →
    ∀ a b, finite_strict_complete_distance.is_pow_of_succ (M := M) ((F x).step a ⊓ (F x').step b) = bivariate_gaussian_probability p q r a b

open normed_smul_metric_space in
structure mass_distribution_structure_entropy_decomposition_determinant_2 where
  M : finite_strict_complete_distance.{0} ℚ
  mass : M.top_val = 1
  F : path_x Nat_index_type → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → path_x Nat_index_type) (a : κ → ℝ)
    (g : Equiv.Perm (coordinate_function_space Nat_index_type)), (∀ i, (x i).filtration_data_field_galois_approximation) → is_renaming_perm g →
    finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (F ((x i).move g)).step (a i)) =
      finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v fun i => (F (x i)).step (a i))
  normal : intersection_formula path_x.filtration_data_field_galois_approximation F
  add : ∀ (I I' : Finset Nat_index_type) (x x' : path_x Nat_index_type), x.filtration_data_field_galois_approximation → x'.filtration_data_field_galois_approximation → x.is_valid_path I → x'.is_valid_path I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : product_multiplicativity_entropy_decomposition_determinant path_x.filtration_data_field_galois_approximation F
  Δ : ℕ → functional_on_states_type Nat_index_type
  limit_of_primewise_limit : entropy_method_data path_x.filtration_data_field_galois_approximation (integrated_step_function F) Δ

def mass_distribution_exists : Prop := Nonempty mass_distribution_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
