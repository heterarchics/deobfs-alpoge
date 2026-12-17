import Proofs.homogeneous_ideal_properties
import Proofs.homogeneous_ideal_span
import Proofs.transcendence_jacobian_rank
set_option autoImplicit false

noncomputable section
namespace ideal_saturation_main_theorems.W
open MvPolynomial derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E Set

theorem auxiliary_data_implies_linear_independence_gl_reduction : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → homogeneous_ideal_nullstellensatz → linear_independence_GL_reduction_property := by
  intro _ _ coordinate_cell N n k _ _ I w sum_is_type_fn hI li
  obtain ⟨P, pr, hP, l1⟩ := sum_is_type_fn.integral k (RingHom.id k)
  rw [show (map (RingHom.id k) : exponential_map_posdef N k →+* exponential_map_posdef N k) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at hP
  have le : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
  obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp⟩ := descent_approximation_framework.stab_union I w hI fun P h f z m =>
    (height_bound_implications.comp h one_pos m f).symm.trans (by rw [z, map_zero])
  obtain ⟨l, hl, nz⟩ := coordinate_cell N (n + 1) k J j_cusp_form_discriminant_decay fun l hl => commutator_prop_imp l (descent_approximation_framework.span_set (P := P) (o := ⟨0, n.succ_pos.trans_le le⟩)
    (fun f m => (hP f).2 fun _ => ⟨0, I.mul_mem_left _ m⟩) (fun f m => (hP f).1 m)
    (fun m => X_ne_zero _ (l1 _ m (isHomogeneous_X _ _)))
    (fun L _ φ x a b => (sum_is_type_fn.smooth L φ x a b).imp fun _ h _ q => h.2.ge q) l (hl 0))
  obtain ⟨g, κ, inj, H⟩ := descent_approximation_framework.extend_derivations_to_adjoin li l hl fun x m z => nz k (RingHom.id k) x ⟨z, h_main_implication x m⟩
  refine ⟨g, κ, inj, fun K _ φ x q => ?_, fun v m z => by_contra fun v0 => ?_⟩
  · by_contra! z
    obtain ⟨i, hi⟩ := nz K φ _ ⟨mt (H K φ x).1 q.1, fun f m => by
      refine Eq.trans ?_ (q.2 _ (Ideal.subset_span ⟨f, aeval_ring_hom_transcendence_composite_result m, rfl⟩))
      refine Eq.trans ?_ (eval₂Hom_bind₁ φ x _ f).symm
      exact congrArg (eval₂ φ · f) (funext fun i => by simp [Matrix.mulVec, dotProduct])⟩
    exact hi ((H K φ x).2 z i)
  · obtain ⟨i, hi⟩ := nz k (RingHom.id k) _ ⟨mt (H k (RingHom.id k) v).1 v0, h_main_implication _ m⟩
    exact hi ((H k _ v).2 z i)

end ideal_saturation_main_theorems.W
