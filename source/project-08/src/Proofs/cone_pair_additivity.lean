module

public import Proofs.finsum_cone_properties

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {S : Set (X × X)} {n n' x x' y z : X}

theorem additive_on_inverse_pair (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ inner_product_form z n) (h₂ : 0 ≤ inner_product_form z n') : sieve_parameter_conditions n n' z :=
  le_antisymm (dist_zero_pairing_nonpos h z) (add_nonneg h₁ h₂)
theorem nonneg_of_nonneg_add (h₁ : 0 ≤ inner_product_form z x) (h₂ : 0 ≤ inner_product_form z y) : 0 ≤ inner_product_form z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (inner_add_le_right z x y)

def bounded_pairwise_condition (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, sieve_parameter_conditions q.1 q.2 z
def special_inverse_set (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ bounded_pairwise_condition S x ∧ bounded_pairwise_condition S x' ∧ ∀ z, bounded_pairwise_condition S z → sieve_parameter_conditions x x' z}
structure pair_sum_zero_structure (S : Set (X × X)) : Prop where
  H_dominates_image : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  step_bound_transfer : ∀ q ∈ S, bounded_pairwise_condition S q.1 ∧ bounded_pairwise_condition S q.2

theorem special_inverse_set.eval_with_bound (hx : x ∈ special_inverse_set S) : bounded_pairwise_condition S x := hx.choose_spec.2.1
theorem special_inverse_set.inner_add_le_right (hx : x ∈ special_inverse_set S) (hy : bounded_pairwise_condition S y) (hz : bounded_pairwise_condition S z) : inner_product_form z (x ⊞₂ y) = inner_product_form z x + inner_product_form z y := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [add2_comm, sieve_parameter_conditions.inner_add_le_right o (k y hy) (k z hz), add_comm]
theorem special_inverse_set.shift_assoc (hx : x ∈ special_inverse_set S) (hy : bounded_pairwise_condition S y) (hz : bounded_pairwise_condition S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [add2_comm x (y ⊞₂ z), add2_comm y z, sieve_parameter_conditions.shift_assoc o (k z hz) (k y hy), add2_comm z, add2_comm x y]

namespace pair_sum_zero_structure
variable (h : pair_sum_zero_structure S)
include h
theorem mem_2 (hn : (n, n') ∈ S) : n ∈ special_inverse_set S :=
  ⟨n', h.H_dominates_image _ hn, (h.step_bound_transfer _ hn).1, (h.step_bound_transfer _ hn).2, fun _ hz => hz _ hn⟩
theorem closed_under_addition_cone_projection_closure (hx : bounded_pairwise_condition S x) (hy : bounded_pairwise_condition S y) : bounded_pairwise_condition S (x ⊞₂ y) :=
  fun q hq => sieve_parameter_conditions.box (h.H_dominates_image q hq) (hx q hq) (hy q hq)
theorem zero_in_projection : convex_hull_like_set (special_inverse_set S) where
  zero := ⟨0, infop_zero_right 0, fun q _ => dist_relation_zero _ _, fun q _ => dist_relation_zero _ _, fun z _ => by simp [sieve_parameter_conditions]⟩
  smul a _ := fun ⟨x', o, k, k', c⟩ => ⟨a • x', dist_zero_scalar_mul o a, fun q hq => (k q hq).smul a,
    fun q hq => (k' q hq).smul a, fun z hz => (c z hz).subrelation_scalar_mult a⟩
  box x := fun ⟨x', o, k, k', c⟩ y ⟨y', growth_bound_member, span_decomposition_modular, ky', cayley_transform_cayley_transform_exponential⟩ =>
    have sum := box_product_relation growth_bound_member o (cayley_transform_cayley_transform_exponential x k) (cayley_transform_cayley_transform_exponential x' k')
    ⟨x' ⊞₂ y', sum.1, h.closed_under_addition_cone_projection_closure k span_decomposition_modular, h.closed_under_addition_cone_projection_closure k' ky', fun z hz => sum.2 z (cayley_transform_cayley_transform_exponential z hz) (c z hz)⟩
  add _ hx _ hy _ hz := special_inverse_set.inner_add_le_right hx (special_inverse_set.eval_with_bound hy) (special_inverse_set.eval_with_bound hz)
theorem zero_in_ker_subset (hz : bounded_pairwise_condition S z) : probabilistic_independence_bounds.cone_structure_probabilistic_independence_bounds {x | x ∈ special_inverse_set S ∧ inner_product_form z x = 0} where
  zero := ⟨h.zero_in_projection.zero, inner_zero_left_normed_cone_structure_2 z⟩
  smul a x hx := ⟨h.zero_in_projection.smul a x hx.1, by rw [bregman_smul_right, hx.2, mul_zero]⟩
  box x hx y hy := ⟨h.zero_in_projection.box x hx.1 y hy.1, by
    rw [special_inverse_set.inner_add_le_right hx.1 (special_inverse_set.eval_with_bound hy.1) hz, hx.2, hy.2, add_zero]⟩
end pair_sum_zero_structure

end entropy_decomposition_determinant.normed_smul_metric_space
