import Proofs.diophantine_axiom_framework
import Proofs.gram_matrix_determinant
set_option autoImplicit false

theorem ideal_saturation_main_theorems.opaque_implication_chain_4 : ideal_saturation_main_theorems.diophantine_full_statement_extends_hypotheses → ideal_saturation_main_theorems.analytic_extension_property_ideal_saturation_main_theorems → ideal_saturation_main_theorems.analytic_family_derivative_compatibility → ideal_saturation_main_theorems.derivation_form_gl_invariance := by
  intro full_closure_structure_instance fl predicate_pullback_morphism s N n d a b p c θ k A _ _ _ _ _ δ F g m mu f f'
  funext φ
  refine congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M.det.re) (ideal_saturation_main_theorems.gram_matrix_determinant.map_aeval_2 fun v => ?_)
  obtain ⟨r, Φ, poly_f, rfl, h⟩ := fl p k A δ φ v
  obtain ⟨u, w⟩ := predicate_pullback_morphism s N n d a b 1 k A F _ Φ f Metric.isOpen_ball fun x => (h x).1
  obtain ⟨u', w'⟩ := predicate_pullback_morphism s N n d a b 1 k A _ _ Φ f' Metric.isOpen_ball fun x => (h x).1
  have q := m.invariant 1 _ _ _ (fun y => g.val.map (Φ y : A →+* ℂ)) u u' (fun i j => (h (g.val i j)).1)
    (fun y _ => ⟨ideal_saturation_main_theorems.gram_matrix_determinant.pullback_section _ g, ideal_saturation_main_theorems.gram_matrix_determinant.count_ones (Φ y : A →+* ℂ) g (((full_closure_structure_instance.logHeight_sum_bound s N d).2 A F mu).2.1 g)⟩) 0 (Metric.mem_ball_self poly_f) fun _ => 1
  rw [ideal_saturation_main_theorems.coefficient_true_branch, ideal_saturation_main_theorems.coefficient_true_branch, w p δ v 0 _ fun x => (h x).2, w' p δ v 0 _ fun x => (h x).2, map_sum, map_sum] at q
  simp only [map_smul] at q
  exact q
