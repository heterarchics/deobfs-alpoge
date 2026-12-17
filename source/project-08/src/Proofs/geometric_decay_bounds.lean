import Proofs.tower_height_recursive_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section sz_and_ratio_bounds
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
end sz_and_ratio_bounds

def block_count_from_fintype (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := block_count_with_ceil (Fintype.card ι) n k s

abbrev diagram_energy_bounds (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) dec_value (ι κ φ : Type) (s : ℕ) : DecidableEq (diagram_energy_bounds ι κ φ s) := Classical.decEq _

abbrev message_type (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

abbrev configuration_type_transcendence_size_parameter_2 (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (tower_height k)) × (Fin s → Fin (k * k * tower_height k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)

section main_structure_instance_transcendence_size_parameter
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def node_weight_hilbert_nullstellensatz_core : diagram_energy_bounds ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
def normalized_index_value (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (tower_height k : ℝ≥0)
def node_scale_map (x : configuration_type_transcendence_size_parameter_2 ι φ s k) : diagram_energy_bounds ι κ φ s → ℝ≥0
  | .inl l => normalized_index_value x l
  | .inr (.inr (.inr (.inl (_, l)))) => normalized_index_value x l
  | _ => 1
def normalized_coordinate_transcendence_size_parameter (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (tower_height k : ℝ)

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
def atom_construction_hilbert_nullstellensatz_core_2 (i : Fin s) : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) := .atom (.t (.inr (.inl i)) (prefix_filter_set κ i) (base_scale_factor k s))
open Classical in
def atom_collection (i : Fin s) : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) :=
  .supList (.atom (.t (.inr (.inr (i, fun _ => 0))) (prefix_filter_set κ i) (2 * base_scale_factor k s)))
    ((Finset.univ : Finset (ι → Fin (block_count_from_fintype ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (prefix_filter_set κ i) (2 * base_scale_factor k s)))
def base_atom_hilbert_nullstellensatz_core : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) := .atom (.t (.inl ()) (special_nodes_set κ) (base_scale_factor k s))

open Classical in
def indicator_weight_hilbert_nullstellensatz_core (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (i : Fin s) : diagram_energy_bounds ι κ φ s → ℝ≥0 := fun l => if l ∈ prefix_filter_set κ i then node_scale_map x l else 0

open Classical in
def make_rule (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (i : Fin s) (Pre : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k)))) :
    rule_2 (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k)) where
  z := .inr (.inl i)
  T := prefix_filter_set κ i
  θ := base_scale_factor k s
  ω := indicator_weight_hilbert_nullstellensatz_core κ x i
  γ := affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := nonneg_gap k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n }

def recursive_intersection (x : configuration_type_transcendence_size_parameter_2 ι φ s k) : ℕ → boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k)))
  | 0 => base_atom_hilbert_nullstellensatz_core κ n
  | j + 1 => if h : j < s then recursive_intersection x j ⊓ (make_rule κ n x ⟨j, h⟩ (recursive_intersection x j)).K (.inl ()) else recursive_intersection x j

def rule_kernel_hilbert_nullstellensatz_core (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (i : Fin s) : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) :=
  (make_rule κ n x i (recursive_intersection κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def main_structure_instance_transcendence_size_parameter (x : configuration_type_transcendence_size_parameter_2 ι φ s k) : problem_data where
  ι := diagram_energy_bounds ι κ φ s
  V := message_type ι s (block_count_from_fintype ι n s k)
  fin := inferInstance
  dec := dec_value ι κ φ s
  k := tower_height k
  n := n
  dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s
  τ := node_scale_map x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => make_rule κ n x i (recursive_intersection κ n x i)

open Classical in
def all_structs : List problem_data := (Finset.univ : Finset (configuration_type_transcendence_size_parameter_2 ι φ s k)).toList.map (main_structure_instance_transcendence_size_parameter ι κ φ n s k)
end main_structure_instance_transcendence_size_parameter

section exponential_weight_set
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def evaluate_y_over_D (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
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
def pair_shift (p : ℕ) [Fact p.Prime] (n : ℕ) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) :=
  rename (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n)
end exponential_weight_set

end bounded_height_framework.hilbert_nullstellensatz_core
