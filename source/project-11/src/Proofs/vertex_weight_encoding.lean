import Proofs.geometric_weight_estimates

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open bounded_height_framework bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

class size_parameter_class where
  sz : ℕ → ℕ
  lam_ge_100 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  clamped_quantized_step : ℕ → ℕ → ℕ → ℕ
  block_count_ceil_ratio_bound : ∀ d n M, clamped_quantized_step d n M ≤ scaled_recursive_bound d n M

variable [size_parameter_class]

abbrev encoding_tuple_type (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (size_parameter_class.sz k)) × (Fin s → Fin (k * k * size_parameter_class.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def bound_index (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := size_parameter_class.clamped_quantized_step (Fintype.card ι) n
    (tower_double_exp_bound.ceiling_ratio_k_over_c k s)
def cast_fin_bound {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (bound_index ι n s k + 1))
    (m : ι) : Fin (tower_double_exp_bound.bound_index ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (size_parameter_class.block_count_ceil_ratio_bound _ _ _))

section main_construction_combinatorial_weight_encoding
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure sufficient_conditions : Prop where
  le : s ≤ k
  pos : 0 < tower_double_exp_bound.base_weight k s
  count : tower_double_exp_bound.exponential_growth_bound_recursive_bound_estimates k s s / size_parameter_class.sz k < (tower_double_exp_bound.base_weight k s / 2) ^ Fintype.card (tree_node_tree_pullback_submodule
      (tower_double_exp_bound.color_assignment ι κ φ n s))
  theta : 3 ≤ tower_double_exp_bound.base_weight k s * size_parameter_class.sz k
  clamped_quantized_step : bound_index ι n s k < size_parameter_class.sz k
  log : (k + 1 : ℝ) * Real.log ((tower_double_exp_bound.bound_d_n_M (Fintype.card ι) n k s + 2) *
      (k + 1)) + 2 ≤ tower_double_exp_bound.inv_twelve_k_sq k / k * size_parameter_class.sz k
  feasible_set_def : (k + 2) ^ s * ((1 + (bound_index ι n s k + 1) ^ Fintype.card ι) + 4) ≤ size_parameter_class.sz k

variable {ι κ φ s k}
def normalized_vertex_weight (x : encoding_tuple_type ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) /
    (size_parameter_class.sz k : ℝ≥0)
def vertex_weight_fn (x : encoding_tuple_type ι φ s k) : tower_double_exp_bound.entropy_method_data ι κ φ s → ℝ≥0
  | .inl l => normalized_vertex_weight x l
  | .inr (.inr (.inr (.inl (_, l)))) => normalized_vertex_weight x l
  | _ => 1
def normalized_layer_value (x : encoding_tuple_type ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (size_parameter_class.sz k : ℝ)

variable (κ)
open Classical in
def base_precondition_recursive_bound_estimates (i : Fin s) : boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ φ s) (tower_double_exp_bound.number_field_height ι s
    (tower_double_exp_bound.bound_index ι n s k))) :=
  .supList (.atom (.t (.inr (.inr (i,
      fun _ => 0))) (tower_double_exp_bound.filtered_prefix_subset κ i) (2 * tower_double_exp_bound.base_weight k s)))
    ((Finset.univ : Finset (ι → Fin (bound_index ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, cast_fin_bound g))) (tower_double_exp_bound.filtered_prefix_subset κ i) (2 * tower_double_exp_bound.base_weight
          k s)))

open Classical in
def indicator_weight_combinatorial_weight_encoding (x : encoding_tuple_type ι φ s k) (i : Fin s) : tower_double_exp_bound.entropy_method_data ι κ φ s → ℝ≥0 := fun l =>
    if l ∈ tower_double_exp_bound.filtered_prefix_subset κ i then vertex_weight_fn x l else 0

open Classical in
def layer_rule (x : encoding_tuple_type ι φ s k) (i : Fin s) (Pre : boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ φ s)
    (tower_double_exp_bound.number_field_height ι s
    (tower_double_exp_bound.bound_index ι n s k)))) :
    rule_2 (tower_double_exp_bound.entropy_method_data ι κ φ s) (tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k)) where
  z := .inr (.inl i)
  T := tower_double_exp_bound.filtered_prefix_subset κ i
  θ := tower_double_exp_bound.base_weight k s
  ω := indicator_weight_combinatorial_weight_encoding κ x i
  γ := tower_double_exp_bound.affine_coefficient_sum k s (i + 1) (normalized_layer_value x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := tower_double_exp_bound.natural_log_evaluation k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ base_precondition_recursive_bound_estimates κ n i ⊓ tower_double_exp_bound.base_hyperedge κ n }

def iterative_precondition (x : encoding_tuple_type ι φ s k) : ℕ → boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ φ s)
    (tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k)))
  | 0 => tower_double_exp_bound.base_hyperedge κ n
  | j + 1 => if h : j < s then iterative_precondition x j ⊓ (layer_rule κ n x ⟨j, h⟩ (iterative_precondition x j)).K (.inl
      ()) else iterative_precondition x j

def layer_precondition (x : encoding_tuple_type ι φ s k) (i : Fin s) : boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ φ s)
    (tower_double_exp_bound.number_field_height ι s
    (tower_double_exp_bound.bound_index ι n s k))) :=
  (layer_rule κ n x i (iterative_precondition κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def main_construction_combinatorial_weight_encoding (x : encoding_tuple_type ι φ s k) : problem_data where
  ι := tower_double_exp_bound.entropy_method_data ι κ φ s
  V := tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k)
  fin := inferInstance
  dec := tower_double_exp_bound.instance_name ι κ φ s
  k := size_parameter_class.sz k
  n := n
  dep := tower_double_exp_bound.color_assignment ι κ φ n s
  τ := vertex_weight_fn x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => layer_rule κ n x i (iterative_precondition κ n x i)
end main_construction_combinatorial_weight_encoding

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
