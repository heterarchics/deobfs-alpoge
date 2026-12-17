import Proofs.subvariety_filtration
import Proofs.polynomial_vanishing_closure

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U.adjoin_closure_property
open matrix_quadratic_form_bounds

theorem f_implies_property (f : symplectic_structure) : adjoin_closure_implication := fun fromBlocks_2 g j M W K l1 choice_q_H_pi_bound _ _ hW => by
  have m1 := f.exists_reduction g M _ l1.1
  have double_poly_map := f.exists_reduction _ M _ choice_q_H_pi_bound.1
  have n1 := (f.height_bound_implies_2 _ _ _ (f.dimension_equals_height _ _ _ _ _ m1).1).2.2.2.2
  have shift_two := (f.height_bound_implies_2 _ _ _ (f.dimension_equals_height _ _ _ _ _ double_poly_map).1).2.2.2
  have H : good_element_structure_graded_factorization_step (symm_implies g) (rational_theta_series M) (symm_implies (j * g)) (rational_theta_series M) (F.is_irreducible_component_irreducible_component_dimension_3 (symm_implies g) (F.theta_specialization (rational_theta_series M)))
      (F.dim (symm_implies g) (F.theta_specialization (rational_theta_series M))) (F.is_irreducible_component_irreducible_component_dimension_3 (symm_implies (j * g)) (F.theta_specialization (rational_theta_series M)))
      (F.dim (symm_implies (j * g)) (F.theta_specialization (rational_theta_series M))) reindex_family_via_equiv_structure_transfer_via_reindexing fun c i => c ∘ Sum.map (fiber_set_bounded_dependence_structure i) (fiber_set_bounded_dependence_structure i) := by
    refine ⟨fun W K a b => ((f.lie_adjoint_bilinear_forms _ _ _ _ _ m1).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, m1.ne, (f.clifford_identities _ _ _ _ _ double_poly_map).1, fun W W' a => (shift_two.2 W a).2 W',
      fun τ h => ⟨((fromBlocks_2 g j).1 τ h).1, ((fromBlocks_2 g j).1 τ h).2 M⟩, fun u => ⟨Sum.elim
        (fun a => u (finProdFinEquiv.symm a).1 (.inl (finProdFinEquiv.symm a).2))
        fun a => u (finProdFinEquiv.symm a).1 (.inr (finProdFinEquiv.symm a).2), ?_⟩⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · funext i o
      cases o <;> simp only [Function.comp, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, fiber_set_bounded_dependence_structure,
        Equiv.symm_apply_apply]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.subpolynomial_counting_bound hW K
  exact ⟨p, h1, h2, h4.trans (shift_two.1 _ _ h3)⟩

end approximation_growth_bounds.U.adjoin_closure_property
