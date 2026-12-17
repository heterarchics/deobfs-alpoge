import Proofs.transcendence_hypotheses_bundle
import Proofs.prop_chain_frame_determinant
import Proofs.lattice_reduction_axiom
import Proofs.differential_operator_separation
import Proofs.final_result_prop_h

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework
open scoped Classical

theorem valuation_extension_implication_chain : cond_a_implies_b_d_e := by
  intro o perturbation_weight k K _ _ _ _ z g n₀ n₁ N s
  have re := final_result_implies_prop_h o.extended_scheme_structure_instance.def_X o.val.index_indicator
  have deg_lex_monomial_order := prop_chain_b o.term.row_at_label (opaque_theorem_instance_2 o.extended_scheme_structure_instance.def_X o.val.index_indicator re)
    (opaque_implication_chain_3 o.extended_scheme_structure_instance.def_X o.val o.val.poly_eval_formula re)
  refine ⟨?_, fun X => ⟨?_, fun b => ?_⟩⟩
  · simp only [Set.ofPred_exists]
    exact Set.countable_iUnion fun j => Set.countable_iUnion fun l => Set.countable_iUnion fun l' =>
      Set.Subsingleton.countable fun X hX Y hY => (perturbation_weight.form k K).ext X Y (hX.trans hY.symm)
  · refine Set.Countable.mono ?_ (Set.countable_univ_pi fun _ : Fin s => (Set.countable_range (Nat.cast : ℕ → k)).union
      (X.K.support.countable_toSet.image fun y => y.val X.x))
    intro b hb i _
    rcases hb i with ⟨n, -, h⟩ | ⟨y, -, h1, h2⟩
    exacts [.inl ⟨n, h.symm⟩, .inr ⟨y, Finsupp.mem_support_iff.mpr h1, h2⟩]
  · refine (Set.countable_iUnion fun J : ∀ w : weight_set n₀ n₁, Fin (dim g w) → ℕ × ℕ × ℕ =>
      Set.Subsingleton.countable (s := {f : graded_index_type g n₀ n₁ → K | tower_solution X b ∧ ∀ w : weight_set n₀ n₁,
        dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w (fun i => f ⟨w, i⟩) ∧ (∀ j, ((J w j).1 : k) ∉ Set.range b) ∧
          ∀ i j, weighted_step_sum X z (J w j) (f ⟨w, i⟩) = if i = j then 1 else 0}) ?_).mono ?_
    · rintro f ⟨hb, hf⟩ f' ⟨-, hf'⟩
      funext ⟨w, i⟩
      obtain ⟨h1, h2, h3⟩ := hf w
      have : (Matrix.of fun i j => weighted_step_sum X z (J w j) (f ⟨w, i⟩)) = 1 := by
        ext i j
        rw [Matrix.of_apply, h3, Matrix.one_apply]
      exact ((deg_lex_monomial_order k K X s b hb z w _ _ h1).2 (J w) h2 (by rw [this]; simp)).2.2 _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h1 i) _
        (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (hf' w).1 i) fun j => (h3 i j).trans ((hf' w).2.2 i j).symm
    · rintro _ ⟨e, he, rfl⟩
      choose J h1 h2 using fun w : weight_set n₀ n₁ => (he.basis w w.2).2
      exact Set.mem_iUnion.mpr ⟨J, he.branch, fun w => ⟨(he.basis w w.2).1, fun j => (h1 w j).2, h2 w⟩⟩

end bounded_height_framework.algebraic_independence_bounding
