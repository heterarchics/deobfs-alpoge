import Proofs.recursive_bound_submodule
import Proofs.height_data_and_rules
import Proofs.zmod_lattice_rank
import Proofs.expression_tree_distance_bounds
import Proofs.frobenius_lift_filtration

section

noncomputable section
namespace multivariate_polynomial_homogeneous.tower_double_exp_bound
open scoped NNReal BigOperators
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section bounds_on_k_function_and_log_inequality
def inv_twelve_k_sq (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)

def k_sq_plus_k_recursive_bound_estimates (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k

def geometric_term (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * k_sq_plus_k_recursive_bound_estimates k) *
    (inv_twelve_k_sq k / (k : ℝ) ^ 2) ^ (s - j)

def base_weight (k s : ℕ) : ℝ := geometric_term k s 1 * inv_twelve_k_sq k / (20 * (k : ℝ) ^ 2)

def scaled_weight_recursive_bound_estimates (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * base_weight k s

def partial_sum_bound_recursive_bound_estimates_2 (k s j : ℕ) : ℝ := base_weight k s + k_sq_plus_k_recursive_bound_estimates k * ∑ i ∈ Finset.Ioc j s, geometric_term k s i

def floor_scaled_geometric_coefficient (k s j : ℕ) (N : ℝ) : ℕ := ⌊geometric_term k s j * N⌋₊

def weighted_coefficient_difference (k s j G : ℕ) : ℝ := G *
    (geometric_term k s j - 2 * geometric_term k s (j - 1) - 4 * base_weight k s) - 4 * base_weight k s

def natural_log_evaluation (k s j G : ℕ) : ℝ := max 0 (weighted_coefficient_difference k s j G)

def affine_coefficient_sum (k s j : ℕ) (γ' : ℝ) : ℝ := geometric_term k s j * γ' + scaled_weight_recursive_bound_estimates k s j + base_weight k s

def ceiling_ratio_k_over_c (k s : ℕ) : ℕ := ⌈(k : ℝ) / base_weight k s⌉₊

def bound_d_n_M (d n k s : ℕ) : ℕ := bounded_height_framework.hilbert_nullstellensatz_core.scaled_recursive_bound d n (ceiling_ratio_k_over_c k s)

def exponential_growth_bound_recursive_bound_estimates (k s j : ℕ) : ℝ :=
    ((k : ℝ) ^ 2 / (3 * inv_twelve_k_sq k) + 2) ^ (j + 1) / (geometric_term k s 1 * inv_twelve_k_sq k)

end bounds_on_k_function_and_log_inequality
def bound_index (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := bound_d_n_M (Fintype.card ι) n k s

abbrev entropy_method_data (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit

noncomputable instance (priority := high) instance_name (ι κ φ : Type) (s : ℕ) :
    DecidableEq (entropy_method_data ι κ φ s) := Classical.decEq _

abbrev number_field_height (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section main_structure_instance_transcendence_size_parameter
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
def color_assignment : entropy_method_data ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
variable (κ)
open Classical in
def filtered_prefix_subset (i : Fin s) : Finset (entropy_method_data ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True

open Classical in
def special_elements_subset : Finset (entropy_method_data ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False

open Classical in
def base_precondition_recursive_bound_estimates (i : Fin s) : boolean_formula (bounded_height_framework.move_type (entropy_method_data ι κ φ s) (number_field_height ι s (bound_index ι n s k))) :=
  .supList (.atom (.t (.inr (.inr (i, fun _ => 0))) (filtered_prefix_subset κ i) (2 * base_weight k s)))
    ((Finset.univ : Finset (ι → Fin (bound_index ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (filtered_prefix_subset κ i) (2 * base_weight k s)))

def base_hyperedge : boolean_formula (bounded_height_framework.move_type (entropy_method_data ι κ φ s) (number_field_height ι s (bound_index ι n s k))) :=
    .atom (.t (.inl ()) (special_elements_subset κ) (base_weight k s))

end main_structure_instance_transcendence_size_parameter
section exponential_weight_set
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def eval_sum_type_case (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    number_field_height ι s (bound_index ι n s k) → entropy_method_data ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def embed_indexed_object (n : ℕ) (v : tree_node_tree_pullback_submodule (fun _ : ι => n)) : tree_node_tree_pullback_submodule (color_assignment ι κ φ n s) :=
    ⟨(.inl v.1.1, v.1.2), v.2⟩

def algebra_equiv_rename_constant_color (p : ℕ) [Fact p.Prime] (n : ℕ) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (color_assignment ι κ φ n s) :=
  rename (embed_indexed_object (κ := κ) (φ := φ) (s := s) n)

end exponential_weight_set
end multivariate_polynomial_homogeneous.tower_double_exp_bound
