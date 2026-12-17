module

public import Proofs.probabilistic_independence

public import Proofs.ultrafilter_sum_approximation

public import Proofs.ultraproduct_approximation

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds

open normed_smul_metric_space katet_metric_space

section group_action_on_matroid

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {Γ : Type} [Group Γ]

def toF (a : group_action_on_matroid Γ M) : finite_strict_complete_distance.group_action_on_matroid Γ M := ⟨a.togroup_action_on_matroid, a.is_pow_of_succ⟩

def of_f_x (a : finite_strict_complete_distance.group_action_on_matroid Γ M) : group_action_on_matroid Γ M := ⟨a.togroup_action_on_matroid, a.is_pow_of_succ⟩

end group_action_on_matroid

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem sum_reindex_bijection (f : M.F → ℝ) :
    ∑ v ∈ C.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p), f (z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) = ∑ v ∈ C, f (z v) := by
  simp [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective _]

theorem ultrafilter_limit_commutes_with_evaluation {I : Type} {𝒰 : Ultrafilter I} (D : I → M.filtration_x) {N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}
    (U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 (fun i => (D i).to_onnf_abbrev) N) {V : M.F}
    (hD : ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h : inner_product_form V (fibonacci_map_zmod_p p C z s) ≤ ∑ v ∈ C, inner_product_form V (z v)) :
    (U.map_gen_x fun i => (D i).map_gen_x).to_module_map (fibonacci_map_zmod_p p C z s) =
      fibonacci_map_zmod_p p C (fun v => (U.map_gen_x fun i => (D i).map_gen_x).to_module_map (z v)) s :=
  ultrafilter_limit_sum_commutes p _ _ _ D U hD (by rwa [sum_reindex_bijection C z (inner_product_form V)])

theorem filter_limit_commutes_with_evaluation {I : Type} {𝒰 : Ultrafilter I} {P : I → finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}
    (U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 P N) (d : ∀ i, finite_strict_complete_distance.chain_transfer_class M (P i))
    (h : ∀ᶠ i in (𝒰 : Filter I), (d i).to_module_map (fibonacci_map_zmod_p p C z s) = fibonacci_map_zmod_p p C (fun v => (d i).to_module_map (z v)) s) :
    (U.map_gen_x d).to_module_map (fibonacci_map_zmod_p p C z s) = fibonacci_map_zmod_p p C (fun v => (U.map_gen_x d).to_module_map (z v)) s := by
  have hm (i) : (P i).top_val ≤ M.top_val := by
    unfold finite_strict_complete_distance.top_val; rw [← (d i).map_top_is_top, (d i).length_preserved_by_graded]
  rw [U.cone_map_eq_cofinite_map, finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation.ultralimit, (U.ultraproduct_submodule_lattice_hom Unit).ultralimit_respects_ae_equality h]; simp only [fibonacci_map_zmod_p, U.cone_map_eq_cofinite_map]
  exact (product_map_commutes_with_ultrafilter_map p _ _ U hm _ fun v _ => finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation.ultrafilter_limit_of_morphism_images d _).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.quotient_measure_bounds
