module

public import Proofs.bilinear_sum_valuation
import Proofs.twist_valuation_split
public import Proofs.poly_degree_bounds_3
import Proofs.submodule_rank_invariance

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace filtration_step_bounds_pairings
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_function_data_structure M k)

theorem step_complement_identity (j : ℕ) : D.top_index (D.total_rank_sum - j) = j + 1 := by
  rw [matrix_step_function_data_structure.top_index, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega

theorem generator_pair_nonzero (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])

theorem product_membership_in_step (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    pair_valuation_existence.one_point_coords (1 + ∑ v, j v) (∏ v, matrix_row_to_poly (D.g v) 0 ^ j v) w ∈ (D.step_infimum_submodule (1 + ∑ v, j v)).1 := by
  refine finite_strict_complete_distance.mem_iinf_iff_forall.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine pair_valuation_existence.polynomial_shift_in_block_submodule (D.det v) (fun r => (D.z v).step (D.R v - r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (pair_valuation_existence.natDegree_lt_imp_degree_lt ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase v) => pair_valuation_existence.matrix_entry_power_degree_bound (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega

variable [Infinite K]

theorem exists_property : ∃ p, D.twisted_all_steps_in_complement p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => linear_product_factorization_valuations.eventually_nonvanishing (generator_pair_nonzero D v)).exists
  exact ⟨embed_pair_at_index s, pair_s_one_ne_zero s, hs⟩

theorem filtration_zero_is_bot : D.make_bound_element 0 = integral_element_structure.const ⊥ := integral_element_structure.ext (funext fun e => (D.chain_zero_is_bot e).trans (integral_element_structure.const_bot_eval e).symm)
theorem filtration_large_index_is_top {e : ℕ} (he : 2 * D.total_rank_sum < e) : D.make_bound_element e = integral_element_structure.const ⊤ :=
  integral_element_structure.ext (funext fun e' => (D.chain_large_is_top he e').trans (integral_element_structure.const_top_eval e').symm)
theorem filtration_monotone_filtration_step_bounds_pairings {e e' : ℕ} (h : e ≤ e') : D.make_bound_element e ≤ D.make_bound_element e' := D.chain_function_is_monotone h

theorem filtration_step_inequality (𝔟 : integral_element_structure M) (e : ℕ) : finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.b (e + 1) ⊓ D.step_infimum_submodule (e + 1)) ≤
    finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.b e ⊓ D.step_infimum_submodule e) + (𝔟.combine_x (D.make_bound_element (e + 1))).rank_in_subset := by
  obtain ⟨s, hs⟩ := exists_property D
  have hs' : D.twisted_all_steps_in_complement (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [matrix_step_function_data_structure.linear_2] at h ⊢
    linear_combination -h)⟩
  rw [linear_product_factorization_valuations.valuation_split_perpendicular hs.1, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, 𝔟.sat _ _ e (linear_product_factorization_valuations.linear_form_ne_zero hs.1), D.succ_valuation_identity hs', add_comm,
    ← integral_element_structure.pointwise_equals_global_limit _ hs.1]
  refine add_le_add le_rfl (finite_strict_complete_distance.val_strictMono_x.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e + 1) (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ ?_)))
  exact inf_le_inf_left _ (D.single_lower_le_upper_bound le_rfl)

theorem filtration_sum_bound (𝔟 : integral_element_structure M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.b e ⊓ D.step_infimum_submodule e) ≤
    ∑ j ∈ Finset.range e, finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.support_pair p ⊓ (D.make_bound_element (j + 1)).support_pair p) := by
  induction e with
  | zero => simp [linear_product_factorization_valuations.valuation_empty_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (filtration_step_inequality D 𝔟 e).trans (add_le_add ih (integral_element_structure.meet_val_lower_bound _ _ hp))

theorem inf_step_le_filtration_component (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.make_bound_element (1 + ∑ v, j v)).support_pair p := by
  intro x hx
  have sat := cocycle_rotation_degree_bounds.IsCompatibleWith.finset_prod_x (a := D.bounded_submodule_family (1 + ∑ v, j v)) Finset.univ fun v =>
    (cocycle_rotation_degree_bounds.IsCompatibleWith.linear_2 (D.chain_is_chain _) (generator_pair_nonzero D v)).pow (j v)
  have mem : (fun _ => x ()) ∈ (D.bounded_submodule_family (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap]
    convert D.single_lower_le_upper_bound le_rfl (product_membership_in_step D j (w := x ()) (finite_strict_complete_distance.mem_iinf_iff_forall.1 hx)) using 1
    funext r
    simp [mulVec_apply_x, poly_shift_matrix, pair_valuation_existence.one_point_coords, matrix_row_to_poly]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.make_bound_element (1 + ∑ v, j v)).b e).map (pair_to_monomial_matrix p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [mulVec_apply_x, pair_to_monomial_matrix]

theorem inf_step_le_sum_step (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.mk_step_function_data.support_pair p).step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have tag_of : ∀ v, (D.R v - j v : ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le : ∑ v, a v ≤ D.total_rank_sum - (∑ v, j v : ℕ) := by
      rw [matrix_step_function_data_structure.total_rank_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => tag_of v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.mk_step_function_data.support_pair p).anti le)
    change _ ≤ (D.make_bound_element (D.top_index _)).support_pair p
    rw [step_complement_identity, add_comm]
    exact (iInf_mono fun v => by rw [tag_of, ← (D.int v).1]).trans (inf_step_le_filtration_component D j p)
  · obtain ⟨v, boolean_component_weight⟩ := not_forall.1 h
    have le : (D.R v + 1 : ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 boolean_component_weight)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le

end filtration_step_bounds_pairings
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
