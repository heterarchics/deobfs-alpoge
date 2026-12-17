import Mathlib
import Proofs.majorant_algebra_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace s_unit_equation_bound

section section_name_50
variable {C : auxiliary_sequence_data ℂ}

theorem mollified_smooth (hC : smooth_homogeneous C) {d : ℕ} {f : ℂ → ℝ} (hf : hermitian_complex_structure C d f) : ContDiffOn ℝ 1 f C.U := by
  induction hf with
  | const c => exact contDiffOn_const
  | gen hg => exact hC.2 _ hg
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono _ _ ih => exact ih
  | congr h _ ih => exact ih.congr h

theorem differentiable_at_from_smooth (hC : smooth_homogeneous C) {d : ℕ} {f : ℂ → ℝ} (hf : hermitian_complex_structure C d f) {x : ℂ} (hx : x ∈ C.U) :
    DifferentiableAt ℝ f x :=
  ((mollified_smooth hC hf).contDiffAt (hC.1.mem_nhds hx)).differentiableAt one_ne_zero

theorem extend_derivations_to_adjoin {α : ℕ} (hC : smooth_homogeneous C)
    (hfr : ∀ g ∈ C.G, ∀ e : ℂ, hermitian_complex_structure C α (fun x => fderiv ℝ g x (inverse_2pi_i_eta x e))) {d : ℕ} {f : ℂ → ℝ}
    (hf : hermitian_complex_structure C d f) (e : ℂ) : hermitian_complex_structure C (d + α) (fun x => fderiv ℝ f x (inverse_2pi_i_eta x e)) := by
  induction hf with
  | const c => exact box_eqv (fun x => by simp) (const_nat_is_pred _ 0)
  | gen hg => exact (hfr _ hg e).mono (by omega)
  | add h1 h2 ih1 ih2 =>
    refine (ih1.add ih2).congr fun x hx => ?_
    rw [fderiv_fun_add (differentiable_at_from_smooth hC h1 hx) (differentiable_at_from_smooth hC h2 hx)]
    rfl
  | @mul d' e' f g h1 h2 ih1 ih2 =>
    have a1 := (h1.mul ih2).mono (show d' + (e' + α) ≤ d' + e' + α by omega)
    have a2 := (h2.mul ih1).mono (show e' + (d' + α) ≤ d' + e' + α by omega)
    refine (a1.add a2).congr fun x hx => ?_
    rw [fderiv_fun_mul (differentiable_at_from_smooth hC h1 hx) (differentiable_at_from_smooth hC h2 hx)]
    simp
  | mono h _ ih => exact ih.mono (by omega)
  | @congr d' f g h _ ih =>
    refine ih.congr fun x hx => ?_
    have : g =ᶠ[nhds x] f := Filter.eventually_of_mem (hC.1.mem_nhds hx) h
    rw [this.fderiv_eq]

end section_name_50

def bounded_poly_property (D : auxiliary_sequence_data ℂ) : Prop :=
  ∃ (residual_vector lam h_poly_witness : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), weakly_constructible D 2 residual_vector ∧ weakly_constructible D 2 lam ∧ weakly_constructible D 2 h_poly_witness ∧
    DifferentiableOn ℂ residual_vector D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, hermitian_complex_structure D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * h_poly_witness z = 1 ∧ ‖(threshold_count z - residual_vector z) * h_poly_witness z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * eta_to_fourth z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(two_pi_i * eisenstein_e2 z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * eta_to_fourth w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * eta_to_fourth w * (threshold_count w - residual_vector w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|

theorem nonvanishing_derivative_component {f : ℂ → ℂ} {f' z ζ : ℂ} (h : HasDerivAt f f' z) (h1 : f' ≠ 0) (h2 : ζ ≠ 0) :
    fderiv ℝ (fun w => (f w).re) z ζ ≠ 0 ∨ fderiv ℝ (fun w => (f w).im) z ζ ≠ 0 := by
  rw [fderiv_re_eq_mul_re h, fderiv_im_eq_mul_im h]
  by_contra k
  push Not at k
  exact mul_ne_zero h1 h2 (Complex.ext k.1 k.2)

theorem disjunction_bound_unification (h0 : eisenstein_lambert_series) (hd : main_inductive_statement_lift_frame_transfer) {D : auxiliary_sequence_data ℂ} {n : ℕ} (hD : exterior_clifford_module_structure D n) (hn : n ≤ 90) {h nn : ℂ → ℝ}
    (weighted_root_sum : hermitian_complex_structure D 2 h) (sum_of_coefficients : hermitian_complex_structure D 2 nn) (pos : ∀ z ∈ D.U, 0 < h z) (finite_order_approximation_power_bound : ∀ z, 0 ≤ nn z)
    (compact_set_of_matrices : ∀ R : ℝ, IsCompact {z | z ∈ D.U ∧ nn z + (h z)⁻¹ ≤ R}) (ex : bounded_poly_property D) :
    ∃ D', domain_conditions D' ∧ D'.U = D.U := by
  let D' : auxiliary_sequence_data ℂ := ⟨D.U, insert (fun z => (h z)⁻¹) D.G⟩
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, hermitian_complex_structure D d f → hermitian_complex_structure D' d f :=
    fun hf => up (C := D) (D := D') subset_rfl (subset_insert _ _) hf
  have u0 : ∀ {d : ℕ} {f : ℂ → ℝ}, hermitian_complex_structure (mk_domain_with_re_im D.U) d f → hermitian_complex_structure D' d f :=
    fun hf => u (up (C := mk_domain_with_re_im D.U) (D := D) subset_rfl hD.gen hf)
  have gi : hermitian_complex_structure D' 1 (fun z => (h z)⁻¹) := hermitian_complex_structure.gen (mem_insert _ _)
  have sum_is_type_fn : smooth_homogeneous D' := by
    refine ⟨hD.smooth.1, ?_⟩
    rintro g (rfl | hg)
    · exact (mollified_smooth hD.smooth weighted_root_sum).inv fun z hz => (pos z hz).ne'
    · exact hD.smooth.2 g hg
  have matrix_power := two_pi_i_nonzero
  refine ⟨D', ⟨hD.sub, ?_, ⟨sum_is_type_fn, ?_, ?_, ?_, ?_⟩, fun l => u0 (primrec2_double_plus_one _ l), fun l => u0 (main_composite_result_height_bounds _ l), ?_⟩, rfl⟩
  · have b := (hd.2.2 D n 2 hD.smooth hD.base).2.2 h weighted_root_sum fun z hz => (pos z hz).ne'
    exact (hd.2.2 D' _ 0 sum_is_type_fn b).1 100 (by omega)
  · intro z hz
    have : (two_pi_i * eta_to_fourth z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero matrix_power (h0.1 z (hD.sub hz)).1)
    exact (Equiv.mulLeft₀ _ this).bijective
  · rintro g (rfl | hg) e
    · have a := u (extend_derivations_to_adjoin hD.smooth hD.fr weighted_root_sum e)
      refine (((mu_smul (-1) (gi.mul gi)).mul a).mono (by norm_num)).congr fun z hz => ?_
      have k := (hasDerivAt_inv (pos z hz).ne').comp_hasFDerivAt z (differentiable_at_from_smooth hD.smooth weighted_root_sum hz).hasFDerivAt
      have k' : fderiv ℝ (fun z => (h z)⁻¹) z = _ := k.fderiv
      rw [k']
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · exact (u (hD.fr g hg e)).mono (by norm_num)
  · refine ⟨fun z => nn z + (h z)⁻¹, ((u sum_of_coefficients).add (gi.mono (by norm_num))).mono (by norm_num), ?_, compact_set_of_matrices⟩
    exact fun z hz => add_nonneg (finite_order_approximation_power_bound z) (inv_pos.2 (pos z hz)).le
  · intro z hz ζ hζ
    obtain ⟨s0, -, torus_element_in_commutator, -, -, e2, phi_preserves_sum_condition, -⟩ := h0.1 z (hD.sub hz)
    have mem : ∀ g ∈ (mk_domain_with_re_im D.U).G, g ∈ D'.G := fun g hg => mem_insert_of_mem _ (hD.gen hg)
    by_cases k : eta2_over_eta3_cubed z = 0
    · have pair_two_eq_add : e4_over_eta4_sq z ≠ 0 := by
        intro pair_two_eq_add
        rw [k, pair_two_eq_add] at torus_element_in_commutator
        norm_num at torus_element_in_commutator
      rcases nonvanishing_derivative_component phi_preserves_sum_condition (by simp [matrix_power, s0, pair_two_eq_add]) hζ with a | a
      exacts [⟨_, mem _ (by simp [mk_domain_with_re_im]), a⟩, ⟨_, mem _ (by simp [mk_domain_with_re_im]), a⟩]
    · rcases nonvanishing_derivative_component e2 (by simp [matrix_power, s0, k]) hζ with a | a
      exacts [⟨_, mem _ (by simp [mk_domain_with_re_im]), a⟩, ⟨_, mem _ (by simp [mk_domain_with_re_im]), a⟩]
  · obtain ⟨residual_vector, lam, h_poly_witness, a, g, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, a7⟩ := ex
    exact ⟨residual_vector, lam, h_poly_witness, a, g, fun l => u (a1 l), fun l => u (a2 l), fun l => u (a3 l), a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five,
      fun i => u (iterate_ack_four_le_ack_six i), a7⟩

theorem compact_set_of_matrices {O K : Set ℂ} {h nn : ℂ → ℝ} (hK : IsClosed K) (h_open_cover : O ⊆ K) (hh : ContinuousOn h K)
    (hn : ContinuousOn nn K) (hb : ∀ z ∈ K, 0 < h z → z ∈ O)
    (mollified_bound : ∀ R : ℝ, Bornology.IsBounded {z | z ∈ K ∧ nn z ≤ R}) (R : ℝ) :
    IsCompact {z | z ∈ {z | z ∈ O ∧ 0 < h z} ∧ nn z + (h z)⁻¹ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((mollified_bound R).subset ?_)
  · have c1 := hh.preimage_isClosed_of_isClosed hK (isClosed_Ici (a := (0 : ℝ)))
    have c2 := (((continuousOn_const (c := R)).sub hn).mul hh).preimage_isClosed_of_isClosed hK
      (isClosed_Ici (a := (1 : ℝ)))
    convert c1.inter c2 using 1
    ext z
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, Pi.mul_apply, Pi.sub_apply]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨⟨h_open_cover a, b.le⟩, h_open_cover a, ?_⟩
      have := mul_le_mul_of_nonneg_right (show (h z)⁻¹ ≤ R - nn z by linarith) b.le
      rwa [inv_mul_cancel₀ b.ne'] at this
    · rintro ⟨⟨a, b⟩, -, c⟩
      have b' : 0 < h z := by
        rcases b.eq_or_lt with k | k
        · rw [← k] at c; norm_num at c
        · exact k
      refine ⟨⟨hb z a b', b'⟩, ?_⟩
      have : (h z)⁻¹ ≤ R - nn z := by
        rw [inv_eq_one_div, div_le_iff₀ b']; exact c
      linarith
  · rintro z ⟨⟨a, b⟩, c⟩
    exact ⟨h_open_cover a, by linarith [inv_pos.2 b]⟩

theorem normalized_domain_open {O : Set ℂ} {h : ℂ → ℝ} (hO : IsOpen O) (hh : ContinuousOn h O) :
    IsOpen {z | z ∈ O ∧ 0 < h z} := hh.isOpen_inter_preimage hO isOpen_Ioi

theorem q_param_norm_formula (z : ℂ) : ‖abc_analytic_foundation.e_anticommutation z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [abc_analytic_foundation.e_anticommutation, Complex.norm_exp]
  simp

theorem norm_mul_le_of_norm_le {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem norm_add_le_of_norm_le {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a + b‖ ≤ A + B :=
  (norm_add_le a b).trans (add_le_add ha hb)

theorem norm_le_one_add_of_norm_sub_one_le {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : ‖a‖ ≤ 1 + A := by
  have := norm_add_le (a - 1) 1
  simp only [sub_add_cancel, norm_one] at this
  linarith

theorem one_minus_le_norm_of_norm_sub_one_le {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : 1 - A ≤ ‖a‖ := by
  have := norm_sub_norm_le (1 : ℂ) a
  rw [norm_sub_rev, norm_one] at this
  linarith

end s_unit_equation_bound

end

end bounded_height_finiteness.K
