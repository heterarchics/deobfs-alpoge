import Proofs.quadratic_form_tendsto

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open derivation_frame_existence.spectral_sl2_analytic

theorem main_implication_chain_transfer : full_hypotheses → transfer_property_spectral_sl2_analytic → bounded_transfer_property_spectral_sl2_analytic → strict_positivity_under_perturbation → metric_change_integral_bound → multi_section_norm_bound_under_map := by
  intro h gamma_bound_to_self_bound ol am multiplication_is_invariant n V _ _ _ G
  obtain ⟨C, hC⟩ := ol n V G
  refine ⟨max C 1, le_max_right _ _, fun Z X K ψ F r b l a hψ hb hl => ?_⟩
  obtain ⟨ht, h_linear_map, hc, -⟩ := gamma_bound_to_self_bound n V G Z X ψ F hψ
  obtain ⟨hk, hd⟩ := am n Z X ψ F hψ
  haveI := K.atom_2.1
  have hu : Continuous fun q : ℝ × Z.M => ‖F q.2‖ ^ 2 / (X.g (ψ q.2)).det.re *
      ((pull (ring_hom_prod_det_eq ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re) :=
    (hc.comp continuous_snd).mul hd
  have h1 := (quadratic_form_integral_limit.limsup_ratio K.μ hu).const_mul (C * (((n : ℝ) * a) ^ 2) ^ l.length)
  have h2 : squared_norm_vector (K.mk_word b (l.map Prod.fst) fun z => F z * (to_matrix (ring_hom_prod_det_eq ψ z)).det) ≤
      C * (((n : ℝ) * a) ^ 2) ^ l.length * ∫ x, ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (ring_hom_prod_det_eq ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re) ∂K.μ := by
    refine ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    have e0 : 0 < ε := hε
    obtain ⟨⟨K'⟩, hK⟩ := h.ideal_witness_finite_set_property n V G (Z.replace_form _ (hk ε e0))
    obtain ⟨-, b', hb'⟩ := hK K'
    obtain ⟨r1, r2⟩ := multiplication_is_invariant n V G Z K _ (hk ε e0) K'
    have s1 := r2 r _ b b' (l.map Prod.fst) _ hb hb' ht fun μ hμ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hμ
      obtain ⟨⟨-, w, hw⟩, h3, -⟩ := hl q hq
      refine ⟨fun x => ?_, h3⟩
      obtain ⟨c, c', W, W', h4, -⟩ := hw x
      exact ⟨c, W, h4⟩
    have s2 := hC (Z.replace_form _ (hk ε e0)) X K' ψ F hψ (fun z w => by
      show quadratic_form_re (X.g (ψ z)) (ring_hom_prod_det_eq (Z := Z) ψ z w) ≤ quadratic_form_re (pull (ring_hom_prod_det_eq (Z := Z) ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) w
      rw [quadratic_form_integral_limit.quadratic_form_linearity_in_first_arg, (((h.germ_at_zero n).1 _ (h_linear_map z)).2.2.2.2.2 _).2.1]
      exact le_add_of_nonneg_right (mul_nonneg e0.le (quadratic_form_integral_limit.quadratic_form_nonneg_on_possemidef (Z.pos z).posSemidef w))) _ b' hb' l a
      fun q hq => ⟨(hl q hq).1, (hl q hq).2.2⟩
    refine s1.trans ?_
    rw [← r1 _ hc]
    refine le_trans (le_of_eq ?_) s2
    unfold cone_data_transcendence_cone_existence.mk_word
    rw [List.map_map]
    rfl
  obtain ⟨-, t1, -, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := h.complex_real_smoothness_bridge n V G Z K _ ht
  obtain ⟨-, -, -, -, -, -, -, m1, -, -, rho_inv_mul_eq_one⟩ := h.polynomial_structure_invariance K.S K.P ((h.ideal_witness_finite_set_property n V G Z).2 K).1 r b hb
  have h3 : squared_norm_vector (K.mk_word b [] fun z => F z * (to_matrix (ring_hom_prod_det_eq ψ z)).det) = ∫ x, ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (ring_hom_prod_det_eq ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re) ∂K.μ := by
    unfold cone_data_transcendence_cone_existence.mk_word
    rw [List.map_nil, List.prod_nil, Matrix.one_mulVec, (m1 _).2.1 (rho_inv_mul_eq_one _ t1 t2), Completion.norm_coe, bound_on_bind_one_pow_height_bound_parameters]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    obtain ⟨a1, -, -, -, -, a2⟩ := (h.germ_at_zero n).1 _ (h_linear_map x)
    have a3 := ((h.germ_at_zero n).2.1 _ (X.pos (ψ x))).1.ne'
    have a_le_t_minus_invR_times_J_with_Q := ((h.germ_at_zero n).2.1 _ (Z.pos x)).1.ne'
    show ‖F x * (to_matrix (ring_hom_prod_det_eq ψ x)).det‖ ^ 2 / (Z.g x).det.re = ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (ring_hom_prod_det_eq ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re)
    rw [Complex.ofReal_zero, zero_smul, add_zero, (a2 _).2.2.1, Complex.re_ofReal_mul, a1, norm_mul]
    field_simp
  rw [← h3] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_)
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

end ideal_saturation_main_theorems.spectral_sl2_analytic
