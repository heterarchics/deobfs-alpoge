module

public import Proofs.empty_module_13
public import Proofs.bit_decode_coordinate
import Proofs.setoid_comap_rank

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace path_x
variable {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (k : ℕ)
set_option linter.unusedVariables false in
theorem pull_preserves_properties_admissible_path_inner_product (hx : x.shift_admissible_point) (h : x.is_valid_path I) : (x.pull k).shift_admissible_point ∧ (x.pull k).is_valid_path (pair_index_type_entropy_decomposition_determinant.function_from_p k I) :=
  approximation_probability_convergence.pull_preserves_properties_admissible_path_inner_product k h
theorem pull_disjointness (h : Disjoint I I') (k' : ℕ) : Disjoint (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (pair_index_type_entropy_decomposition_determinant.function_from_p k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := approximation_probability_convergence.mem_approx_set_iff.1 hb
  obtain ⟨n', hn', j', -, e⟩ := approximation_probability_convergence.mem_approx_set_iff.1 hb'
  exact Finset.disjoint_left.1 h hn ((approximation_probability_convergence.approx_index_injective e).1 ▸ hn')
theorem pull_additivity (x x' : path_x pair_index_type_entropy_decomposition_determinant) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl
set_option linter.unusedVariables false in
theorem pull_preserves_relation_admissible_path_inner_product_2 (hx : x.shift_admissible_point) (hx' : x'.shift_admissible_point) (h : comparable_admissible_path_inner_product I x x') :
    comparable_admissible_path_inner_product (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := approximation_probability_convergence.pull_preserves_properties_admissible_path_inner_product k h.1
  obtain ⟨c', h_valid_index⟩ := approximation_probability_convergence.pull_preserves_properties_admissible_path_inner_product k h.2.1
  refine ⟨on, h_valid_index, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [approximation_probability_convergence.extension_is_bot_for_nonpositive c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [approximation_probability_convergence.extension_is_bot_for_nonpositive c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [approximation_probability_convergence.restriction_eq_on_I h.1 hs, approximation_probability_convergence.restriction_eq_on_I h.2.1 ht] at this
  rw [approximation_probability_convergence.restriction_eq_on_I on hs, approximation_probability_convergence.restriction_eq_on_I h_valid_index ht, pull, pull, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => approximation_probability_convergence.sub_comap_mono _ le) fun le => approximation_probability_convergence.sub_comap_mono _ le
theorem relation_tendsto_limit (hx : x.shift_admissible_point) (hx' : x'.shift_admissible_point) (h : comparable_admissible_path_inner_product I x x') :
    Tendsto (fun k => step_repr_inner_product_formula (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (x.pull k) (x'.pull k)) atTop (𝓝 (step_repr_inner_product_formula I x x')) :=
  approximation_probability_convergence.relation_tendsto_limit hx hx' h.1 h.2.1
end path_x

theorem mass_distribution_structure_entropy_decomposition_determinant_3.functional_cauchy_sequence (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type) {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.shift_admissible_point) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := approximation_probability_convergence.kernel_lipschitz m h (half_pos hε)
  have lim : Tendsto (fun k : ℕ => (∑ n ∈ I, class_with_size_at_least_two.size n : ℝ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := approximation_probability_convergence.approx_set_monotone le (subset_refl I)
  rw [dist_comm]
  exact (close (pair_index_type_entropy_decomposition_determinant.function_from_p k' I) _ _ (approximation_probability_convergence.approx_set_le_comap_measure sub) (approximation_probability_convergence.approx_set_le_comap_measure subset_rfl)
    ((approximation_probability_convergence.multi_node_approx_disagreement_bound le sub).trans hk.le)).trans_lt (half_lt_self hε)
theorem mass_distribution_structure_entropy_decomposition_determinant_3.commuting_renames_pullbacks (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type) {I : Finset pair_index_type_entropy_decomposition_determinant} {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (coordinate_function_space Nat_index_type), (∀ k, is_renaming_perm (h k)) ∧
      ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.shift_admissible_point → x.is_valid_path I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, multi_poly_index_map, lim⟩ := approximation_probability_convergence.exists_renaming_sequence_tending_to_zero hg
  refine ⟨h, fun k => ⟨_, multi_poly_index_map k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := approximation_probability_convergence.kernel_lipschitz m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := approximation_probability_convergence.approx_set_le_comap_measure (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, approximation_probability_convergence.pull_equals_approx k x, approximation_probability_convergence.move_compose_equiv]
  exact (close (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (g.symm ∘ pair_index_type_entropy_decomposition_determinant.approx k) _ (fun _ _ e => hg.mem_inv_x.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((multi_poly_index_map k).mem_inv_x.2 a b e)) hk.le).trans_lt (half_lt_self hε)

end entropy_decomposition_determinant
