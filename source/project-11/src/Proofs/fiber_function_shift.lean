module

public import Proofs.probabilistic_independence_bounds_3
public import Proofs.signed_support_orthogonal

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}

private theorem invFun_of_is_identity (v : OnePoint (ZMod p)) : Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) (onepoint_embedding_zmodp_to_k p v) = v :=
  Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective v

private theorem predicate_transfer_via {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p), P (Function.invFun (onepoint_embedding_zmodp_to_k p) v) := fun v boolean_component_weight => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [invFun_of_is_identity]
  exact h w hw

theorem sum_congr_left (h : ∀ v ∈ C, z v = z' v) : map_fiber_function p C z s = map_fiber_function p C z' s :=
  congr_valuation_probabilistic_independence_bounds p _ _ _ _ (predicate_transfer_via h)

theorem sum_le_total (u : M.F) : ∑ v ∈ C, inner_product_form u (z v) ≤ inner_product_form u (map_fiber_function p C z s) := by
  have := sum_eval_le_agg_eval p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s) u
  simp only [Finset.sum_map, invFun_of_is_identity, dist_symm_normed_cone_structure _ u] at this
  exact this

open Classical in
theorem sum_add_constant {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, normed_smul_metric_space.sieve_parameter_conditions n n' (z v)) :
    normed_smul_metric_space.sieve_parameter_conditions n n' (map_fiber_function p C z s) ∧
      ∀ a ∈ C, map_fiber_function p C (fun v => if v = a then z v ⊞₂ n else z v) s = map_fiber_function p C z s ⊞₂ n := by
  have step_bound_transfer := predicate_transfer_via fun v boolean_component_weight => (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff hn _).2 (hk v boolean_component_weight)
  refine ⟨(step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff hn _).1 (distance_preserved_under_construction p _ _ _ hn step_bound_transfer), fun a ha => ?_⟩
  have := shift_linearity_of_construction p _ _ (onepoint_embedding_zmodp_to_k p s) hn step_bound_transfer fun v => if Function.invFun (onepoint_embedding_zmodp_to_k p) v = a then 1 else 0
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
      have mem : ∀ v ∈ C, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v boolean_component_weight => by
        split_ifs
        exacts [hP.box _ (hz v boolean_component_weight) _ (hx v).mem, hz v boolean_component_weight]
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc H_dominates_image (sum_add_constant H_dominates_image fun v boolean_component_weight => par _ (hz v boolean_component_weight)).1 (par y hy.mem), ← e,
        ← (sum_add_constant H_dominates_image fun v boolean_component_weight => par _ (mem v boolean_component_weight)).2 a (hD (Finset.mem_insert_self a D))]
      refine sum_congr_left fun v _ => ?_
      by_cases boolean_component_weight : v = a
      · simp [boolean_component_weight, ha]
      · simp [boolean_component_weight]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.unique_2 hy' fun _ _ => rfl, ← e]
  exact sum_congr_left fun v boolean_component_weight => (ite_eq_left boolean_component_weight).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
