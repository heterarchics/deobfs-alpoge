import Proofs.diophantine_axiom_framework
import Proofs.gl_valuation_lift

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial IsLocalRing

theorem diophantine_implies_valuation_gl_invariance : diophantine_full_statement_extends_hypotheses → valuation_GL_invariance := by
  intro full_closure_structure_instance s N c d L _ O F g m hg ⟨F₀, e, r, I, u⟩
  subst e
  obtain ⟨g₀, e⟩ := gl_valuation_lift.lift O g hg
  have pointwise_subset_of_family_eq := full_closure_structure_instance.matrix_substitution_polynomial
  have m₀ : support_bounded_by_degree_ideal_saturation_main_theorems d F₀ := (support_map_of_injective F₀ O.subtype_injective).ge.trans m
  refine ⟨matrix_substitution_polynomial g₀.val F₀, by rw [((pointwise_subset_of_family_eq s N O F₀).2.2.2.2.2.1 L _).1, e], (full_closure_structure_instance.smooth N c O _ _ _ _ g₀ ?_).1 r, ?_⟩
  · rw [← (full_closure_structure_instance.move N O ⊥ g₀).2.2.2.2.1]
    exact (Submodule.span_span_of_tower O _ _).symm.trans ((congrArg (fun V : Submodule O (exponential_map_posdef N O) => Submodule.span (exponential_map_posdef N O) (V : Set (exponential_map_posdef N O)))
      (((full_closure_structure_instance.logHeight_sum_bound s N d).2 O F₀ m₀).2.1 g₀)).trans (Submodule.span_span_of_tower O _ _))
  have dt : ∀ I (H : approximate_eigen_valuation s N O), (jacobian_coefficient_matrix I (map (residue O) H)).det ≠ 0 ↔ IsUnit (jacobian_coefficient_matrix I H).det := fun I H => by
    rw [((pointwise_subset_of_family_eq s N O H).2.2.2.2.2.1 _ _).2.2.1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, residue_ne_zero_iff_isUnit]
  have e' : map (residue O) (matrix_substitution_polynomial g₀.val F₀) = matrix_substitution_polynomial (Matrix.GeneralLinearGroup.map (residue O) g₀).val (map (residue O) F₀) :=
    ((pointwise_subset_of_family_eq s N O F₀).2.2.2.2.2.1 _ _).1 _
  simp only [← dt] at u ⊢
  rw [e']
  generalize Matrix.GeneralLinearGroup.map (residue O) g₀ = h
  generalize map (residue O) F₀ = H at u
  have z0 : ∀ α, (0 : approximate_eigen_valuation s N (ResidueField O)).coeff α = 0 := fun _ => by simp
  refine gl_valuation_lift.det_update_col_def (fun α r => jacobian_coefficient_matrix (fun _ => α) (matrix_substitution_polynomial h.val H) r r) fun y hy => _root_.funext fun q => ?_
  have a : matrix_differential_operator_ideal_saturation_main_theorems (Matrix.of fun i j => y (i, j)) (matrix_substitution_polynomial h.val H) = 0 := MvPolynomial.ext _ _ fun α =>
    (((pointwise_subset_of_family_eq s N _ (matrix_substitution_polynomial h.val H)).2.2.2.2.2.2.1 _ (fun _ => α) q).trans (hy α)).trans (z0 α).symm
  have b := congrArg (matrix_substitution_polynomial (h⁻¹).val) a
  rw [(pointwise_subset_of_family_eq s N _ H).2.2.2.2.2.2.2.1, (pointwise_subset_of_family_eq s N _ _).2.1, h.mul_inv, (pointwise_subset_of_family_eq s N _ _).1, show matrix_substitution_polynomial (h⁻¹).val (0 : approximate_eigen_valuation s N (ResidueField O)) = 0 from map_zero _] at b
  have t := Matrix.eq_zero_of_mulVec_eq_zero u (v := fun r => (h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val) r.1 r.2)
    (_root_.funext fun p => ((pointwise_subset_of_family_eq s N _ H).2.2.2.2.2.2.1 _ I p).symm.trans (by rw [b]; exact z0 _))
  have t' : h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val = 0 := Matrix.ext fun i j => congrFun t (i, j)
  rw [Units.mul_left_eq_zero, Units.mul_right_eq_zero] at t'
  exact congrFun (congrFun t' q.1) q.2

end ideal_saturation_main_theorems
