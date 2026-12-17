module

public import Proofs.probabilistic_independence

import Proofs.filtration_limit_evaluation

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {Γ : Type} [Group Γ]

theorem equivariant_embedding_preserves_sum (a : group_action_on_matroid Γ M) (V : M.F) (h : ∀ g, a.to_module_map g V = V) :
    ∃ (N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (d : finite_strict_complete_distance.chain_transfer_class M N) (V' : N.F) (b : group_action_on_matroid Γ N), finite_strict_complete_distance.asymptotic_cone_structure d V V' ∧
      (∀ g, b.to_module_map g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
        (b.hom g).app ι (d.to_onnf_abbrev ι S) = d.to_onnf_abbrev ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        inner_product_form V (fibonacci_map_zmod_p p C z s) ≤ ∑ v ∈ C, inner_product_form V (z v) →
          d.to_module_map (fibonacci_map_zmod_p p C z s) = fibonacci_map_zmod_p p C (fun v => d.to_module_map (z v)) s :=
  let ⟨D, _, N, U, V', b, hD, H⟩ := finite_strict_complete_distance.group_action_approximation_existence M V (quotient_measure_bounds.toF a) h
  ⟨N, _, V', quotient_measure_bounds.of_f_x b, H.2.1, H.2.2.2.1, fun g ι _ S => (H.2.2.1 g ι S).symm,
    fun C z s hs =>
    ultrafilter_limit_sum_commutes p _ _ _ D U hD (quotient_measure_bounds.sum_reindex_bijection C z (inner_product_form V) ▸ hs)⟩

theorem embedding_preserves_sum_unconditional (V : M.F) :
    ∃ (N : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (d : finite_strict_complete_distance.chain_transfer_class M N) (V' : N.F), finite_strict_complete_distance.asymptotic_cone_structure d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        inner_product_form V (fibonacci_map_zmod_p p C z s) ≤ ∑ v ∈ C, inner_product_form V (z v) →
          d.to_module_map (fibonacci_map_zmod_p p C z s) = fibonacci_map_zmod_p p C (fun v => d.to_module_map (z v)) s :=
  let ⟨N, d, V', _, h⟩ :=
    equivariant_embedding_preserves_sum (quotient_measure_bounds.of_f_x (finite_strict_complete_distance.group_action_on_matroid.triv Unit _)) V fun _ => rfl
  ⟨N, d, V', h.1, h.2.2.2⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
