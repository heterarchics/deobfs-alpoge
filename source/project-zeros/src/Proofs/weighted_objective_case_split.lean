module

public import Proofs.entropy_functional_bounds
public import Proofs.balanced_partition_entropy
public import Proofs.mass_distribution_step_fn

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open normed_smul_metric_space

abbrev bool_or_finset_sum (E : Finset ℝ) : Type := Bool ⊕ E

abbrev pair_type_definition (ρ κ : Type) (I : Finset Nat_index_type) (j : ℕ) : Type := (κ ⊕ ρ) × vanishing_on_fh I j

variable {ρ κ : Type}

def step_case_split_with_update (s : zeta_measure_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ) (r : ρ) (i : κ)
    (ω : evaluation_continuity_factorization I j) :
    bool_or_finset_sum E → pair_type_definition ρ κ I j
  | .inl false => (.inl i, ω.approximation_step_frobenius_approximation_convergence ⊥)
  | .inl true => (.inr r, ω.approximation_step_frobenius_approximation_convergence ⊥)
  | .inr e => (.inl i, ω.approximation_step_frobenius_approximation_convergence (s.x i e))

def pairing_map [Fintype ρ] [Fintype κ] (s : zeta_measure_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ)
    (z : bool_or_finset_sum E → pair_type_definition ρ κ I j) : ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω : evaluation_continuity_factorization I j, if z = step_case_split_with_update s I E j r i ω then (s.v r i : ℚ) else 0

def test_vector (E : Finset ℝ) (j : ℕ) (L : ℝ) : bool_or_finset_sum E → euclidean_plane
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e * log_ratio_expr j, 0]

def extract_beta_minus_correction (s : zeta_measure_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ) :
    bool_or_finset_sum E → pair_type_definition ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i - weighted_integral (s.x i) I j
  | _, _ => 0

def cardinality_weighted_objective [Fintype ρ] [Fintype κ] {E : Finset ℝ} (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_measure_structure Nat_index_type ρ κ)
    (I : Finset Nat_index_type) (j : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ρ *
    (φ.sup_valuation_ratio (pairing_map s I E j) (extract_beta_minus_correction s I E j) - L * (Real.log (Fintype.card ρ) + fiber_weighted_sum I j))

def curried_at_top_filter : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ : Filter ℕ)

def modular_action_structure (I : Finset Nat_index_type) (E : Finset ℝ) (x : path_x Nat_index_type) : Prop :=
  x.filtration_data_field_galois_approximation ∧ x.is_valid_path I ∧ eventually_constant_on_set x E

structure mass_1_flat_structure (weight_support_and_adic_conditions : Flat) where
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
  link : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure Nat_index_type ρ κ)
      (I : Finset Nat_index_type) (E : Finset ℝ),
    s.is_basis_x (modular_action_structure I E) →
    Tendsto (fun p : ℕ × ℕ => cardinality_weighted_objective (entropy_structure_instance weight_support_and_adic_conditions.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E p.2 p.1)) s I p.2 p.1) curried_at_top_filter
      (𝓝 (integrated_step_function F s))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
