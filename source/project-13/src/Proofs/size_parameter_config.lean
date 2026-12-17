import Proofs.family_reindex_expansion

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

class size_parameter_class where
  sz : ℕ → ℕ
  lam_ge_100 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  clamped_quantized_step : ℕ → ℕ → ℕ → ℕ
  block_count_ceil_ratio_bound : ∀ d n M, clamped_quantized_step d n M ≤ scaled_recursive_bound d n M

variable [size_parameter_class]

abbrev double_coset_submodule_action (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (size_parameter_class.sz k)) × (Fin s → Fin (k * k * size_parameter_class.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def cycle_depth_indicator (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := size_parameter_class.clamped_quantized_step (Fintype.card ι) n (ceil_ratio_k k s)
def cast_fin_index {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (cycle_depth_indicator ι n s k + 1)) (m : ι) :
    Fin (block_count_from_fintype ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (size_parameter_class.block_count_ceil_ratio_bound _ _ _))

section main_structure_instance_transcendence_size_parameter
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure good_state_structure : Prop where
  le : s ≤ k
  pos : 0 < base_scale_factor k s
  count : growth_factor_expr k s s / size_parameter_class.sz k < (base_scale_factor k s / 2) ^ Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s))
  theta : 3 ≤ base_scale_factor k s * size_parameter_class.sz k
  clamped_quantized_step : cycle_depth_indicator ι n s k < size_parameter_class.sz k
  log : (k + 1 : ℝ) * Real.log ((block_count_with_ceil (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
      inverse_twelve_k_sq k / k * size_parameter_class.sz k
  feasible_set_def : (k + 2) ^ s * ((1 + (cycle_depth_indicator ι n s k + 1) ^ Fintype.card ι) + 4) ≤ size_parameter_class.sz k

variable {ι κ φ s k}
def normalized_index_value (x : double_coset_submodule_action ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (size_parameter_class.sz k : ℝ≥0)
def node_scale_map (x : double_coset_submodule_action ι φ s k) : diagram_energy_bounds ι κ φ s → ℝ≥0
  | .inl l => normalized_index_value x l
  | .inr (.inr (.inr (.inl (_, l)))) => normalized_index_value x l
  | _ => 1
def normalized_coordinate_transcendence_size_parameter (x : double_coset_submodule_action ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (size_parameter_class.sz k : ℝ)

variable (κ)
open Classical in
def atom_collection (i : Fin s) : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) :=
  .supList (.atom (.t (.inr (.inr (i, fun _ => 0))) (prefix_filter_set κ i) (2 * base_scale_factor k s)))
    ((Finset.univ : Finset (ι → Fin (cycle_depth_indicator ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, cast_fin_index g))) (prefix_filter_set κ i) (2 * base_scale_factor k s)))

open Classical in
def indicator_weight_function_transcendence_size_parameter (x : double_coset_submodule_action ι φ s k) (i : Fin s) : diagram_energy_bounds ι κ φ s → ℝ≥0 :=
  fun l => if l ∈ prefix_filter_set κ i then node_scale_map x l else 0

open Classical in
def construct_indexed_element_from_configuration (x : double_coset_submodule_action ι φ s k) (i : Fin s) (Pre : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k)))) :
    rule_2 (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k)) where
  z := .inr (.inl i)
  T := prefix_filter_set κ i
  θ := base_scale_factor k s
  ω := indicator_weight_function_transcendence_size_parameter κ x i
  γ := affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := nonneg_gap k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n }

def recursive_intersection (x : double_coset_submodule_action ι φ s k) : ℕ → boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k)))
  | 0 => base_atom_hilbert_nullstellensatz_core κ n
  | j + 1 => if h : j < s then recursive_intersection x j ⊓ (construct_indexed_element_from_configuration κ n x ⟨j, h⟩ (recursive_intersection x j)).K (.inl ()) else recursive_intersection x j

def rule_kernel_hilbert_nullstellensatz_core (x : double_coset_submodule_action ι φ s k) (i : Fin s) : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) :=
  (construct_indexed_element_from_configuration κ n x i (recursive_intersection κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def main_structure_instance_transcendence_size_parameter (x : double_coset_submodule_action ι φ s k) : problem_data where
  ι := diagram_energy_bounds ι κ φ s
  V := message_type ι s (block_count_from_fintype ι n s k)
  fin := inferInstance
  dec := dec_value ι κ φ s
  k := size_parameter_class.sz k
  n := n
  dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s
  τ := node_scale_map x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => construct_indexed_element_from_configuration κ n x i (recursive_intersection κ n x i)
end main_structure_instance_transcendence_size_parameter

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
