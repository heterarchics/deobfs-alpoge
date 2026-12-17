import Proofs.diophantine_axiom_framework
import Proofs.gram_matrix_determinant
set_option autoImplicit false

open Metric Filter Topology in
theorem ideal_saturation_main_theorems.subharmonic_bound_implies_norm_bound : derivation_frame_existence.spectral_sl2_analytic.subharmonic_global_bound → ideal_saturation_main_theorems.norm_bound_on_ball := by
  intro recursive_sequence_def N n d a b J c R θ G m cross_ratio_field f
  obtain ⟨e, he, e1⟩ : ∃ e : Fin 1 → ℂ, (fun _ => 1) = e ∧ ‖e‖ = 1 := ⟨_, rfl, (pi_norm_const (1 : ℂ)).trans norm_one⟩
  have v : ∀ y, ideal_saturation_main_theorems.atom_2 d θ G y = ‖ideal_saturation_main_theorems.coefficient_true_branch d θ G y e‖ ^ 2 := fun y => (ideal_saturation_main_theorems.gram_matrix_determinant.one_2 _).trans (congrArg (fun u => ‖ideal_saturation_main_theorems.coefficient_true_branch d θ G y u‖ ^ 2)
    ((funext fun i => by rw [Subsingleton.elim i 0, Pi.single_eq_same]).trans he))
  have mt : ∀ t ∈ ball (0 : ℂ) R, t • e ∈ ball (0 : Fin 1 → ℂ) R := fun t h => by rwa [mem_ball_zero_iff, norm_smul, e1, mul_one, ← mem_ball_zero_iff]
  have bound_card_product_function_space : ContinuousOn (fun t : ℂ => ideal_saturation_main_theorems.atom_2 d θ G (t • e)) (ball 0 R) :=
    (Complex.continuous_re.comp_continuousOn ((m.cont 1 _ G f e e).comp (continuous_id.smul continuous_const).continuousOn mt)).congr fun t _ =>
      (v _).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have q := recursive_sequence_def (fun t => ideal_saturation_main_theorems.atom_2 d θ G (t • e)) 0 R c m.pos bound_card_product_function_space (fun t h p => by
    obtain ⟨g, C, g1, g2, eta2_over_eta3_cubed⟩ := m.support 1 _ G f _ (mt t h) p e
    have s : Tendsto (fun s : ℂ => s - t) (𝓝 t) (𝓝 0) := (continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)
    refine ⟨fun s => g (s - t), C, g1.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self t), ?_, (s.eventually eta2_over_eta3_cubed).mono fun z k => ?_⟩
    · simpa only [sub_self, zero_smul, add_zero] using g2
    · simpa only [sub_zero, ← add_smul, add_sub_cancel, ← v] using k) 0 (mem_ball_self cross_ratio_field)
  simp only [zero_smul, v, sub_zero, norm_zero, zero_pow two_ne_zero] at q
  rw [he]
  refine q.trans_eq ?_
  rw [sq (R ^ 2), mul_div_mul_right _ _ (pow_pos cross_ratio_field 2).ne']
