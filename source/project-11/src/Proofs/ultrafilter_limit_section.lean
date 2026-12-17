module

public import Proofs.probabilistic_independence_bounds_3
public import Proofs.ultrafilter_product_map
public import Proofs.ultraproduct_quotient_invariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds
open normed_smul_metric_space katet_metric_space

section group_action_on_matroid
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {Γ : Type} [Group Γ]
def toF (a : group_action_on_matroid Γ M) : finite_strict_complete_distance.group_action_on_matroid Γ M := ⟨a.togroup_action_on_matroid, a.log_cubed_bound⟩
def mk_pair_from_sigma (a : finite_strict_complete_distance.group_action_on_matroid Γ M) : group_action_on_matroid Γ M := ⟨a.togroup_action_on_matroid, a.log_cubed_bound⟩
end group_action_on_matroid

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem sum_reindex_probabilistic_independence_bounds (f : M.F → ℝ) :
    ∑ v ∈ C.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p), f (z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) = ∑ v ∈ C, f (z v) := by
  simp only [Finset.sum_map, Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p).injective _]

theorem ultrafilter_map_commutes_with_section {I : Type} {𝒰 : Ultrafilter I} (D : I → M.filtration_x) {N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    (U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 (fun i => (D i).full_step_window_sub) N) {V : M.F}
    (hD : ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h : inner_product_form V (map_fiber_function p C z s) ≤ ∑ v ∈ C, inner_product_form V (z v)) :
    (U.map_gen_x fun i => (D i).map_gen_x).to_module_map (map_fiber_function p C z s) =
      map_fiber_function p C (fun v => (U.map_gen_x fun i => (D i).map_gen_x).to_module_map (z v)) s :=
  product_map_commutes_with_valuation p _ _ _ D U hD (h.trans_eq (sum_reindex_probabilistic_independence_bounds C z (inner_product_form V)).symm)

theorem ultrafilter_limit_commutes_with_section {I : Type} {𝒰 : Ultrafilter I} {P : I → finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}
    (U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 P N) (d : ∀ i, finite_strict_complete_distance.submodule_morphism M (P i))
    (h : ∀ᶠ i in (𝒰 : Filter I), (d i).to_module_map (map_fiber_function p C z s) = map_fiber_function p C (fun v => (d i).to_module_map (z v)) s) :
    (U.map_gen_x d).to_module_map (map_fiber_function p C z s) = map_fiber_function p C (fun v => (U.map_gen_x d).to_module_map (z v)) s := by
  simp only [U.to_submodule_morphism_coe]
  refine ((U.limit_submodule_lattice_hom Unit).ultrafilter_limit_congr_ultraproduct_limit_completeness_2 h).trans (product_map_commutes_with_ultrafilter_map p _ _ U (fun i => (d i).top_val.le)
    (fun v i => (d i).to_module_map (z (Function.invFun (onepoint_embedding_zmodp_to_k p) v))) fun v _ => finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded _ _).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds
