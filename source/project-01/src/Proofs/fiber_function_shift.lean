module

public import Proofs.probabilistic_independence_bounds_3
public import Proofs.signed_support_orthogonal

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (alg_closure p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}

private theorem invFun_of_is_identity (v : OnePoint (ZMod p)) : Function.invFun (ratio_in_field (K := alg_closure p) p) (ratio_in_field p v) = v :=
  Function.leftInverse_invFun (ratio_in_field p).injective v

private theorem predicate_transfer_via {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (ratio_in_field (K := alg_closure p) p), P (Function.invFun (ratio_in_field p) v) := fun v ratio_le_sum_cross => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ratio_le_sum_cross
  rw [invFun_of_is_identity]
  exact h w hw

theorem sum_congr_left (h : ∀ v ∈ C, z v = z' v) : map_fiber_function p C z s = map_fiber_function p C z' s :=
  congr_valuation_probabilistic_independence_bounds p _ _ _ _ (predicate_transfer_via h)

theorem sum_le_total (u : M.F) : ∑ v ∈ C, inner_product_def u (z v) ≤ inner_product_def u (map_fiber_function p C z s) := by
  have := sum_eval_le_agg_eval p (C.map (ratio_in_field p)) (fun v => z (Function.invFun (ratio_in_field p) v)) (ratio_in_field p s) u
  simp only [Finset.sum_map, invFun_of_is_identity, dist_symm_normed_cone_structure _ u] at this
  exact this

open Classical in
theorem sum_add_constant {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, normed_smul_metric_space.sieve_parameter_conditions n n' (z v)) :
    normed_smul_metric_space.sieve_parameter_conditions n n' (map_fiber_function p C z s) ∧
      ∀ a ∈ C, map_fiber_function p C (fun v => if v = a then z v ⊞₂ n else z v) s = map_fiber_function p C z s ⊞₂ n := by
  have lift_preserves := predicate_transfer_via fun v ratio_le_sum_cross => (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff hn _).2 (hk v ratio_le_sum_cross)
  refine ⟨(step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff hn _).1 (distance_preserved_under_construction p _ _ _ hn lift_preserves), fun a ha => ?_⟩
  have := shift_linearity_of_construction p _ _ (ratio_in_field p s) hn lift_preserves fun v => if Function.invFun (ratio_in_field p) v = a then 1 else 0
  simp only [Finset.sum_map, invFun_of_is_identity, Finset.sum_ite_eq', ha, ite_true, one_smul] at this
  refine Eq.trans (congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v _ => ?_) this
  split_ifs <;> simp [*]

theorem one_point_shift_additivity {P : Set M.F} (hP : cone_structure_probabilistic_independence_bounds P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, fiber_data_structure P (x v) (φ v)) {y : M.F}
    (hy : fiber_data_structure P y fun u => ∑ v ∈ C, φ v u) : map_fiber_function p C (fun v => z v ⊞₂ x v) s = map_fiber_function p C z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ C, ∃ y, fiber_data_structure P y (fun u => ∑ v ∈ D, φ v u) ∧
      map_fiber_function p C (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = map_fiber_function p C z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, fiber_data_structure.zero_2 hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', H_dominates_image, par⟩ := (hx a).exists_good_approximant
      have mem : ∀ v ∈ C, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v ratio_le_sum_cross => by
        split_ifs
        exacts [hP.box _ (hz v ratio_le_sum_cross) _ (hx v).mem, hz v ratio_le_sum_cross]
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc H_dominates_image (sum_add_constant H_dominates_image fun v ratio_le_sum_cross => par _ (hz v ratio_le_sum_cross)).1 (par y hy.mem), ← e,
        ← (sum_add_constant H_dominates_image fun v ratio_le_sum_cross => par _ (mem v ratio_le_sum_cross)).2 a (hD (Finset.mem_insert_self a D))]
      refine sum_congr_left fun v _ => ?_
      by_cases ratio_le_sum_cross : v = a
      · simp [ratio_le_sum_cross, ha]
      · simp [ratio_le_sum_cross]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.unique_2 hy' fun _ _ => rfl, ← e]
  exact sum_congr_left fun v ratio_le_sum_cross => (ite_eq_left ratio_le_sum_cross).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
