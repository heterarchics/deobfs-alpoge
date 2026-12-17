import Proofs.matrix_eval_uniqueness

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.E.pair_correlation_complexity bounded_height_framework.algebraic_number_theory_minkowski

private theorem lattice_hom_commutes_with_eval_evaluation_continuity_factorization {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : boolean_formula α) :
    (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [boolean_formula.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [boolean_formula.eval, ih, ih', hinf]

theorem matrix_factorization_implies_evaluation_uniqueness (h : matrix_construction_identities) : matrix_evaluation_uniqueness := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE h_k_exists
  obtain ⟨g, hg⟩ := probabilistic_independence_bounds.modular_pair_constructions.derivation_conjugation_existence hE h_k_exists
  have h_reindexed_eq_2 : (fun α => loc_rename g (E α)) = E' :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.step_data_transference_main dep (ι → witt_vector_over_Zp p), step_map_x ξ E' (single_indicator_map dep) σ a =
      (W.act.hom g).app Unit (step_map_x ξ E (single_indicator_map dep) σ a) := by
    intro a
    have frame : base_change_fiber_data (Matrix.of (G.step_update dep a.y (single_indicator_map dep))) := (h p dep a.y (single_indicator_map dep)).1
    simp only [step_map_x]
    rw [← h_reindexed_eq_2, ← hc.construct_jacket_instance.r_equivariance_under_sl2z E _ _ g hE frame]
    rfl
  have word : x.eval (step_map_x ξ E' (single_indicator_map dep) σ) =
      (W.act.hom g).app Unit (x.eval (step_map_x ξ E (single_indicator_map dep) σ)) := by
    rw [← lattice_hom_commutes_with_eval_evaluation_continuity_factorization _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.log_bound_invariant g Unit _).symm

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference
