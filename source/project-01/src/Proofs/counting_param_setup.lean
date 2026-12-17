import Proofs.hilbert_nullstellensatz_core

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.hilbert_nullstellensatz_core.conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting relative_rank_complement)

class size_bound_class where
  sz : ℕ → ℕ
  sigma_tendsto_at_top : ∀ k, 100 * k ^ 3 + 24 ≤ sz k

variable [size_bound_class]

abbrev index_data_structure (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (size_bound_class.sz k)) × (Fin s → Fin (k * k * size_bound_class.sz k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)

section main_structure_instance_transcendence_size_parameter
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure good_state_structure : Prop where
  le : s ≤ k
  pos : 0 < base_scale_factor k s
  nu : accumulated_bound k s 0 < 1
  count : growth_factor_expr k s s / size_bound_class.sz k < (base_scale_factor k s / 2) ^ Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s))
  theta : 3 ≤ base_scale_factor k s * size_bound_class.sz k
  exists_floor_interval : block_count_with_ceil (Fintype.card ι) n k s < size_bound_class.sz k
  log : (k + 1 : ℝ) * Real.log ((block_count_with_ceil (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ inverse_twelve_k_sq k / k * size_bound_class.sz k
  feasible_set_def : (k + 2) ^ s * ((1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 4) ≤ size_bound_class.sz k

variable {ι κ φ s k}
def normalized_index_value (x : index_data_structure ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (size_bound_class.sz k : ℝ≥0)
def node_scale_map (x : index_data_structure ι φ s k) : compatible_norm_map_structure ι κ φ s → ℝ≥0
  | .inl l => normalized_index_value x l
  | .inr (.inr (.inr (.inl (_, l)))) => normalized_index_value x l
  | _ => 1
def normalized_coordinate_transcendence_size_parameter (x : index_data_structure ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (size_bound_class.sz k : ℝ)

variable (κ)
open Classical in
def indicator_weight_hilbert_nullstellensatz_core (x : index_data_structure ι φ s k) (i : Fin s) : compatible_norm_map_structure ι κ φ s → ℝ≥0 := fun l => if l ∈ prefix_filter_set κ i then node_scale_map x l else 0

open Classical in
def make_rule (x : index_data_structure ι φ s k) (i : Fin s) (Pre : galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)))) :
    rule_2 (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)) where
  z := .inr (.inl i)
  T := prefix_filter_set κ i
  θ := base_scale_factor k s
  ω := indicator_weight_hilbert_nullstellensatz_core κ x i
  γ := affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := nonneg_gap k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ atom_collection κ n i ⊓ scaled_zeta_value κ n }

def recursive_intersection (x : index_data_structure ι φ s k) : ℕ → galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)))
  | 0 => scaled_zeta_value κ n
  | j + 1 => if h : j < s then recursive_intersection x j ⊓ (make_rule κ n x ⟨j, h⟩ (recursive_intersection x j)).K (.inl ()) else recursive_intersection x j

def rule_kernel_hilbert_nullstellensatz_core (x : index_data_structure ι φ s k) (i : Fin s) : galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k))) :=
  (make_rule κ n x i (recursive_intersection κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def main_structure_instance_transcendence_size_parameter (x : index_data_structure ι φ s k) : problem_data where
  ι := compatible_norm_map_structure ι κ φ s
  V := generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)
  fin := inferInstance
  dec := dec_value ι κ φ s
  k := size_bound_class.sz k
  n := n
  dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s
  τ := node_scale_map x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => make_rule κ n x i (recursive_intersection κ n x i)
end main_structure_instance_transcendence_size_parameter

end bounded_height_framework_2.hilbert_nullstellensatz_core.conditions
