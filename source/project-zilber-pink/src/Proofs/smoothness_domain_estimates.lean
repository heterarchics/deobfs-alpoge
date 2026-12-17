import Mathlib
import Proofs.majorant_algebra_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace s_unit_equation_bound

section section_name_78
variable {C : matrix_inverse_data ℂ}

theorem root_map_cont_diff (hC : smooth_homogeneous C) {d : ℕ} {f : ℂ → ℝ} (hf : hermitian_complex_structure C d f) : ContDiffOn ℝ 1 f C.U := by
  induction hf with
  | const c => exact contDiffOn_const
  | gen hg => exact hC.2 _ hg
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono _ _ ih => exact ih
  | congr h _ ih => exact ih.congr h

theorem differentiable_at_from_smooth (hC : smooth_homogeneous C) {d : ℕ} {f : ℂ → ℝ} (hf : hermitian_complex_structure C d f) {x : ℂ} (hx : x ∈ C.U) :
    DifferentiableAt ℝ f x :=
  ((root_map_cont_diff hC hf).contDiffAt (hC.1.mem_nhds hx)).differentiableAt one_ne_zero

theorem param_matrix {α : ℕ} (hC : smooth_homogeneous C)
    (hfr : ∀ g ∈ C.G, ∀ e : ℂ, hermitian_complex_structure C α (fun x => fderiv ℝ g x (inverse_2pi_i_eta x e))) {d : ℕ} {f : ℂ → ℝ}
    (hf : hermitian_complex_structure C d f) (e : ℂ) : hermitian_complex_structure C (d + α) (fun x => fderiv ℝ f x (inverse_2pi_i_eta x e)) := by
  induction hf with
  | const c => exact box_eqv (fun x => by simp) (ring_hom_agreement_on_vanishing_elements _ 0)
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

end section_name_78

def root_system_parameters (D : matrix_inverse_data ℂ) : Prop :=
  ∃ (y0_in_domain_X lam h_poly_witness : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), weakly_constructible D 2 y0_in_domain_X ∧ weakly_constructible D 2 lam ∧ weakly_constructible D 2 h_poly_witness ∧
    DifferentiableOn ℂ y0_in_domain_X D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, hermitian_complex_structure D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * h_poly_witness z = 1 ∧ ‖(threshold_count z - y0_in_domain_X z) * h_poly_witness z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * eta_to_fourth z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(two_pi_i * eisenstein_e2 z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * eta_to_fourth w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * eta_to_fourth w * (threshold_count w - y0_in_domain_X w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|

theorem nonvanishing_derivative_component {f : ℂ → ℂ} {f' z ζ : ℂ} (h : HasDerivAt f f' z) (h1 : f' ≠ 0) (h2 : ζ ≠ 0) :
    fderiv ℝ (fun w => (f w).re) z ζ ≠ 0 ∨ fderiv ℝ (fun w => (f w).im) z ζ ≠ 0 := by
  rw [fderiv_re_eq_mul_re h, fderiv_im_eq_mul_im h]
  by_contra k
  push Not at k
  exact mul_ne_zero h1 h2 (Complex.ext k.1 k.2)

theorem loc_product_form_transfer (h0 : eisenstein_lambert_series) (hd : main_inductive_statement_lift_frame_transfer) {D : matrix_inverse_data ℂ} {n : ℕ} (hD : main_hypothesis_bundle_derivation_property_equivalence D n) (hn : n ≤ 90) {h nn : ℂ → ℝ}
    (real_to_complex : hermitian_complex_structure D 2 h) (sum_of_coefficients : hermitian_complex_structure D 2 nn) (pos : ∀ z ∈ D.U, 0 < h z) (existence_of_approximation_integral_element_scaling_ackermann : ∀ z, 0 ≤ nn z)
    (annihilator_is_zero : ∀ R : ℝ, IsCompact {z | z ∈ D.U ∧ nn z + (h z)⁻¹ ≤ R}) (ex : root_system_parameters D) :
    ∃ D', domain_conditions D' ∧ D'.U = D.U := by
  let D' : matrix_inverse_data ℂ := ⟨D.U, insert (fun z => (h z)⁻¹) D.G⟩
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, hermitian_complex_structure D d f → hermitian_complex_structure D' d f :=
    fun hf => up (C := D) (D := D') subset_rfl (subset_insert _ _) hf
  have u0 : ∀ {d : ℕ} {f : ℂ → ℝ}, hermitian_complex_structure (mk_domain_with_re_im D.U) d f → hermitian_complex_structure D' d f :=
    fun hf => u (up (C := mk_domain_with_re_im D.U) (D := D) subset_rfl hD.gen hf)
  have gi : hermitian_complex_structure D' 1 (fun z => (h z)⁻¹) := hermitian_complex_structure.gen (mem_insert _ _)
  have submatrix_2 : smooth_homogeneous D' := by
    refine ⟨hD.smooth.1, ?_⟩
    rintro g (rfl | hg)
    · exact (root_map_cont_diff hD.smooth real_to_complex).inv fun z hz => (pos z hz).ne'
    · exact hD.smooth.2 g hg
  have mk_indexed_function := two_pi_i_nonzero
  refine ⟨D', ⟨hD.sub, ?_, ⟨submatrix_2, ?_, ?_, ?_, ?_⟩, fun l => u0 (p_ne_two_jet_integral_uniqueness _ l), fun l => u0 (two_pow_le_ack_three _ l), ?_⟩, rfl⟩
  · have b := (hd.2.2 D n 2 hD.smooth hD.base).2.2 h real_to_complex fun z hz => (pos z hz).ne'
    exact (hd.2.2 D' _ 0 submatrix_2 b).1 100 (by omega)
  · intro z hz
    have : (two_pi_i * eta_to_fourth z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero mk_indexed_function (h0.1 z (hD.sub hz)).1)
    exact (Equiv.mulLeft₀ _ this).bijective
  · rintro g (rfl | hg) e
    · have a := u (param_matrix hD.smooth hD.fr real_to_complex e)
      refine (((sandwich_mul_distrib (-1) (gi.mul gi)).mul a).mono (by norm_num)).congr fun z hz => ?_
      have k := (hasDerivAt_inv (pos z hz).ne').comp_hasFDerivAt z (differentiable_at_from_smooth hD.smooth real_to_complex hz).hasFDerivAt
      have k' : fderiv ℝ (fun z => (h z)⁻¹) z = _ := k.fderiv
      rw [k']
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · exact (u (hD.fr g hg e)).mono (by norm_num)
  · refine ⟨fun z => nn z + (h z)⁻¹, ((u sum_of_coefficients).add (gi.mono (by norm_num))).mono (by norm_num), ?_, annihilator_is_zero⟩
    exact fun z hz => add_nonneg (existence_of_approximation_integral_element_scaling_ackermann z) (inv_pos.2 (pos z hz)).le
  · intro z hz ζ hζ
    obtain ⟨s0, -, torus_element_in_commutator, -, -, e2, g_inverse_lipschitz, -⟩ := h0.1 z (hD.sub hz)
    have mem : ∀ g ∈ (mk_domain_with_re_im D.U).G, g ∈ D'.G := fun g hg => mem_insert_of_mem _ (hD.gen hg)
    by_cases k : eta2_over_eta3_cubed z = 0
    · have matrix_left_inverse : pair_with_shift z ≠ 0 := by
        intro matrix_left_inverse
        rw [k, matrix_left_inverse] at torus_element_in_commutator
        norm_num at torus_element_in_commutator
      rcases nonvanishing_derivative_component g_inverse_lipschitz (by simp [mk_indexed_function, s0, matrix_left_inverse]) hζ with a | a
      exacts [⟨_, mem _ (by simp [mk_domain_with_re_im]), a⟩, ⟨_, mem _ (by simp [mk_domain_with_re_im]), a⟩]
    · rcases nonvanishing_derivative_component e2 (by simp [mk_indexed_function, s0, k]) hζ with a | a
      exacts [⟨_, mem _ (by simp [mk_domain_with_re_im]), a⟩, ⟨_, mem _ (by simp [mk_domain_with_re_im]), a⟩]
  · obtain ⟨y0_in_domain_X, lam, h_poly_witness, a, g, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := ex
    exact ⟨y0_in_domain_X, lam, h_poly_witness, a, g, fun l => u (a1 l), fun l => u (a2 l), fun l => u (a3 l), a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A,
      fun i => u (iterate_ack_four_le_ack_six i), a7⟩

theorem annihilator_is_zero {O K : Set ℂ} {h nn : ℂ → ℝ} (hK : IsClosed K) (h_open_cover : O ⊆ K) (hh : ContinuousOn h K)
    (hn : ContinuousOn nn K) (hb : ∀ z ∈ K, 0 < h z → z ∈ O)
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ R : ℝ, Bornology.IsBounded {z | z ∈ K ∧ nn z ≤ R}) (R : ℝ) :
    IsCompact {z | z ∈ {z | z ∈ O ∧ 0 < h z} ∧ nn z + (h z)⁻¹ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((extract_witness_from_existential_bounded_field_degree_framework R).subset ?_)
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

theorem cocycle_ray_open {O : Set ℂ} {h : ℂ → ℝ} (hO : IsOpen O) (hh : ContinuousOn h O) :
    IsOpen {z | z ∈ O ∧ 0 < h z} := hh.isOpen_inter_preimage hO isOpen_Ioi

theorem q_param_norm_formula (z : ℂ) : ‖abc_analytic_foundation.exp_decay_factor z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [abc_analytic_foundation.exp_decay_factor, Complex.norm_exp]
  simp

theorem matrix_norm_mul_le {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B := by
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
