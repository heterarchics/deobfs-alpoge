import Proofs.hilbert_nullstellensatz_core

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section sz_lower_bound_and_log_inequality
def inverse_twelve_k_sq (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
def k_sq_plus_k_hilbert_nullstellensatz_core (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
def geometric_decay_term_power_sum_bounds (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * k_sq_plus_k_hilbert_nullstellensatz_core k) * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) ^ (s - j)
def base_scale_factor (k s : ℕ) : ℝ := geometric_decay_term_power_sum_bounds k s 1 * inverse_twelve_k_sq k / (20 * (k : ℝ) ^ 2)
def linear_weighted_base (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * base_scale_factor k s
def accumulated_bound (k s j : ℕ) : ℝ := base_scale_factor k s + k_sq_plus_k_hilbert_nullstellensatz_core k * ∑ i ∈ Finset.Ioc j s, geometric_decay_term_power_sum_bounds k s i
def floor_scaled_decay (k s j : ℕ) (N : ℝ) : ℕ := ⌊geometric_decay_term_power_sum_bounds k s j * N⌋₊
def gap_expression (k s j G : ℕ) : ℝ := G * (geometric_decay_term_power_sum_bounds k s j - 2 * geometric_decay_term_power_sum_bounds k s (j - 1) - 4 * base_scale_factor k s) - 4 * base_scale_factor k s
def nonneg_gap (k s j G : ℕ) : ℝ := max 0 (gap_expression k s j G)
def affine_bound_expr (k s j : ℕ) (γ' : ℝ) : ℝ := geometric_decay_term_power_sum_bounds k s j * γ' + linear_weighted_base k s j + base_scale_factor k s
def ceil_ratio_k (k s : ℕ) : ℕ := ⌈(k : ℝ) / base_scale_factor k s⌉₊
def block_count_with_ceil (d n k s : ℕ) : ℕ := scaled_recursive_bound d n (ceil_ratio_k k s)
def growth_factor_expr (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * inverse_twelve_k_sq k) + 2) ^ (j + 1) / (geometric_decay_term_power_sum_bounds k s 1 * inverse_twelve_k_sq k)
end sz_lower_bound_and_log_inequality

def block_count_from_fintype (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := block_count_with_ceil (Fintype.card ι) n k s

abbrev diagram_energy_bounds (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) dec_value (ι κ φ : Type) (s : ℕ) : DecidableEq (diagram_energy_bounds ι κ φ s) :=
    Classical.decEq _

abbrev message_type (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section main_structure_instance_transcendence_size_parameter
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def node_weight_hilbert_nullstellensatz_core : diagram_energy_bounds ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}

variable (κ)
open Classical in
def prefix_filter_set (i : Fin s) : Finset (diagram_energy_bounds ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
def special_nodes_set : Finset (diagram_energy_bounds ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}

variable (κ)
def atom_construction_hilbert_nullstellensatz_core_3 (i : Fin s) : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) :=
  .atom (.t (.inr (.inl i)) (prefix_filter_set κ i) (base_scale_factor k s))
def base_atom_hilbert_nullstellensatz_core : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) := .atom (.t (.inl ()) (special_nodes_set κ) (base_scale_factor k s))

variable (ι φ s k)

end main_structure_instance_transcendence_size_parameter

section exponential_weight_set
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def evaluation_map_hilbert_nullstellensatz_core (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ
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

def embed_bounded_vector (n : ℕ) (v : tree_node_tree_pullback_submodule (fun _ : ι => n)) : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
def pair_shift (p : ℕ) [Fact p.Prime] (n : ℕ) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) :=
  rename (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n)
end exponential_weight_set

end bounded_height_framework.hilbert_nullstellensatz_core
