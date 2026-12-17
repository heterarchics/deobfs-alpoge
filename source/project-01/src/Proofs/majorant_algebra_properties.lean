import Mathlib
import Proofs.constructible_zero_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace s_unit_equation_bound

section basic
variable {X : Type} {C : auxiliary_sequence_data X}

theorem const_nat_is_pred (d : ℕ) (c : ℝ) : hermitian_complex_structure C d (fun _ => c) := (hermitian_complex_structure.const c).mono (Nat.zero_le d)

theorem box_eqv {d : ℕ} {f g : X → ℝ} (h : ∀ x, g x = f x) (hf : hermitian_complex_structure C d f) : hermitian_complex_structure C d g :=
  hf.congr (fun x _ => h x)

theorem mu_smul {d : ℕ} {f : X → ℝ} (c : ℝ) (hf : hermitian_complex_structure C d f) : hermitian_complex_structure C d (fun x => c * f x) :=
  ((hermitian_complex_structure.const c).mul hf).mono (by omega)

theorem sub_2 {d : ℕ} {f g : X → ℝ} (hf : hermitian_complex_structure C d f) (hg : hermitian_complex_structure C d g) : hermitian_complex_structure C d (fun x => f x - g x) :=
  box_eqv (fun x => by ring) (hf.add (mu_smul (-1) hg))

theorem complex_majorant_iff_re_im {d : ℕ} {f : X → ℂ} :
    weakly_constructible C d f ↔ hermitian_complex_structure C d (fun x => (f x).re) ∧ hermitian_complex_structure C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine box_eqv (fun x => ?_) ((mu_smul (l 1) h.1).add (mu_smul (l Complex.I) h.2))
  have e : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem complex_majorant_mul {d e : ℕ} {f g : X → ℂ} (hf : weakly_constructible C d f) (hg : weakly_constructible C e g) :
    weakly_constructible C (d + e) (fun x => f x * g x) := by
  rw [complex_majorant_iff_re_im] at *
  exact ⟨box_eqv (fun x => Complex.mul_re _ _) (sub_2 (hf.1.mul hg.1) (hf.2.mul hg.2)),
    box_eqv (fun x => Complex.mul_im _ _) ((hf.1.mul hg.2).add (hf.2.mul hg.1))⟩

theorem complex_majorant_const (d : ℕ) (c : ℂ) : weakly_constructible C d (fun _ => c) := fun l => const_nat_is_pred d (l c)

theorem complex_majorant_sub {d : ℕ} {f g : X → ℂ} (hf : weakly_constructible C d f) (hg : weakly_constructible C d g) :
    weakly_constructible C d (fun x => f x - g x) := fun l => box_eqv (fun x => by simp) (sub_2 (hf l) (hg l))

theorem complex_majorant_mono {d e : ℕ} {f : X → ℂ} (h : d ≤ e) (hf : weakly_constructible C d f) : weakly_constructible C e f :=
  fun l => (hf l).mono h

theorem complex_majorant_congr {d : ℕ} {f g : X → ℂ} (h : ∀ x, g x = f x) (hf : weakly_constructible C d f) : weakly_constructible C d g :=
  fun l => box_eqv (fun x => by rw [h x]) (hf l)

theorem up {D : auxiliary_sequence_data X} (hU : D.U ⊆ C.U) (hG : C.G ⊆ D.G) {d : ℕ} {f : X → ℝ} (hf : hermitian_complex_structure C d f) :
    hermitian_complex_structure D d f := by
  induction hf with
  | const c => exact hermitian_complex_structure.const c
  | gen hg => exact hermitian_complex_structure.gen (hG hg)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono h _ ih => exact ih.mono h
  | congr h _ ih => exact ih.congr fun x hx => h x (hU hx)

theorem complex_majorant_re_im_in_G {f : X → ℂ} (h1 : (fun x => (f x).re) ∈ C.G) (h2 : (fun x => (f x).im) ∈ C.G) :
    weakly_constructible (C.ext ℂ) 1 (fun p => f p.1) :=
  complex_majorant_iff_re_im.2 ⟨hermitian_complex_structure.gen (Or.inl ⟨_, h1, rfl⟩), hermitian_complex_structure.gen (Or.inl ⟨_, h2, rfl⟩)⟩

theorem complex_majorant_snd : weakly_constructible (C.ext ℂ) 1 (fun p => p.2) := fun l => hermitian_complex_structure.gen (Or.inr ⟨l, rfl⟩)

end basic

theorem hasFDeriv_re_of_hasDerivAt {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.reCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem hasFDeriv_im_of_hasDerivAt {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.imCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem fderiv_re_eq_mul_re {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).re) z e = (f' * e).re := by
  rw [(hasFDeriv_re_of_hasDerivAt h).fderiv]; rfl

theorem fderiv_im_eq_mul_im {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).im) z e = (f' * e).im := by
  rw [(hasFDeriv_im_of_hasDerivAt h).fderiv]; rfl

theorem norm_of_pi_eq_two_pi : ‖two_pi_i‖ = 2 * Real.pi := by
  simp [two_pi_i, abs_of_pos Real.pi_pos]

theorem norm_of_pi_lower_bound : 6 ≤ ‖two_pi_i‖ := by rw [norm_of_pi_eq_two_pi]; linarith [Real.pi_gt_three]

theorem norm_of_pi_upper_bound : ‖two_pi_i‖ ≤ 7 := by rw [norm_of_pi_eq_two_pi]; linarith [Real.pi_lt_d2]

theorem two_pi_i_nonzero : two_pi_i ≠ 0 := norm_pos_iff.1 (by linarith [norm_of_pi_lower_bound])

theorem complex_diff_implies_cont_diff_one {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 f U := (hf.contDiffOn hU).restrict_scalars ℝ

theorem complex_diff_implies_cont_diff_one_re {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).re) U := Complex.reCLM.contDiff.comp_contDiffOn (complex_diff_implies_cont_diff_one hU hf)

theorem complex_diff_implies_cont_diff_one_im {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).im) U := Complex.imCLM.contDiff.comp_contDiffOn (complex_diff_implies_cont_diff_one hU hf)

theorem real_fderiv_of_complex_deriv_condition {D : auxiliary_sequence_data ℂ} {α : ℕ} {f F : ℂ → ℂ}
    (hs : ∀ z ∈ D.U, eta_to_fourth z ≠ 0 ∧ HasDerivAt f (two_pi_i * eta_to_fourth z * F z) z) (hF : weakly_constructible D α F) (e : ℂ) :
    hermitian_complex_structure D α (fun z => fderiv ℝ (fun w => (f w).re) z (inverse_2pi_i_eta z e)) ∧
      hermitian_complex_structure D α (fun z => fderiv ℝ (fun w => (f w).im) z (inverse_2pi_i_eta z e)) := by
  have h := complex_majorant_iff_re_im.1 (complex_majorant_mul hF (complex_majorant_const 0 e))
  have k : ∀ z ∈ D.U, two_pi_i * eta_to_fourth z * F z * inverse_2pi_i_eta z e = F z * e := by
    intro z hz
    have := (hs z hz).1
    have := two_pi_i_nonzero
    simp only [inverse_2pi_i_eta, ContinuousLinearMap.mul_apply']
    field_simp
  exact ⟨h.1.congr fun z hz => by rw [fderiv_re_eq_mul_re (hs z hz).2, k z hz],
    h.2.congr fun z hz => by rw [fderiv_im_eq_mul_im (hs z hz).2, k z hz]⟩

def mk_domain_with_re_im (U : Set ℂ) : auxiliary_sequence_data ℂ :=
  ⟨U, {fun z => (eta2_over_eta3_cubed z).re, fun z => (eta2_over_eta3_cubed z).im, fun z => (e4_over_eta4_sq z).re, fun z => (e4_over_eta4_sq z).im}⟩

structure exterior_clifford_module_structure (D : auxiliary_sequence_data ℂ) (n : ℕ) : Prop where
  sub : D.U ⊆ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation
  smooth : smooth_homogeneous D
  base : Base D n
  fr : ∀ g ∈ D.G, ∀ e, hermitian_complex_structure D 3 (fun z => fderiv ℝ g z (inverse_2pi_i_eta z e))
  gen : (mk_domain_with_re_im D.U).G ⊆ D.G

theorem primrec2_double_plus_one (U : Set ℂ) : weakly_constructible (mk_domain_with_re_im U) 1 e4_over_eta4_sq :=
  complex_majorant_iff_re_im.2 ⟨hermitian_complex_structure.gen (by simp [mk_domain_with_re_im]), hermitian_complex_structure.gen (by simp [mk_domain_with_re_im])⟩

theorem main_composite_result_height_bounds (U : Set ℂ) : weakly_constructible (mk_domain_with_re_im U) 1 eta2_over_eta3_cubed :=
  complex_majorant_iff_re_im.2 ⟨hermitian_complex_structure.gen (by simp [mk_domain_with_re_im]), hermitian_complex_structure.gen (by simp [mk_domain_with_re_im])⟩

theorem domain_satisfies_smoothness_condition_at_level_5 (h0 : eisenstein_lambert_series) (hd : main_inductive_statement_lift_frame_transfer) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation)
    (h : (InjOn e4_over_eta4_sq U ∧ ∀ z ∈ U, eta2_over_eta3_cubed z ≠ 0) ∨ (InjOn eta2_over_eta3_cubed U ∧ ∀ z ∈ U, e4_over_eta4_sq z ≠ 0)) : exterior_clifford_module_structure (mk_domain_with_re_im U) 5 := by
  have s0 : ∀ z ∈ U, eta_to_fourth z ≠ 0 := fun z hz => (h0.1 z (hs hz)).1
  have torus_element_in_commutator : ∀ z ∈ U, e4_over_eta4_sq z ^ 3 - eta2_over_eta3_cubed z ^ 2 = 1728 := fun z hz => (h0.1 z (hs hz)).2.2.1
  have e2 : ∀ z ∈ U, HasDerivAt e4_over_eta4_sq (two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.1
  have phi_preserves_sum_condition : ∀ z ∈ U, HasDerivAt eta2_over_eta3_cubed (two_pi_i * eta_to_fourth z * (-e4_over_eta4_sq z ^ 2 / 2)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.2.1
  have d2 : DifferentiableOn ℂ e4_over_eta4_sq U := fun z hz => (e2 z hz).differentiableAt.differentiableWithinAt
  have d3 : DifferentiableOn ℂ eta2_over_eta3_cubed U := fun z hz => (phi_preserves_sum_condition z hz).differentiableAt.differentiableWithinAt
  have matrix_power := two_pi_i_nonzero
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, subset_rfl⟩
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [complex_diff_implies_cont_diff_one_re hU d3, complex_diff_implies_cont_diff_one_im hU d3, complex_diff_implies_cont_diff_one_re hU d2, complex_diff_implies_cont_diff_one_im hU d2]
  · rcases h with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · have index_three := hd.2.1 U e4_over_eta4_sq hU d2 hi fun z hz => by
        rw [(e2 z hz).deriv]; simp [matrix_power, s0 z hz, hn z hz]
      have sum_is_type_fn : smooth_homogeneous (⟨U, {fun z => (e4_over_eta4_sq z).re, fun z => (e4_over_eta4_sq z).im}⟩ : auxiliary_sequence_data ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [complex_diff_implies_cont_diff_one_re hU d2, complex_diff_implies_cont_diff_one_im hU d2]⟩
      have x1 := complex_majorant_re_im_in_G (C := ⟨U, {fun z => (e4_over_eta4_sq z).re, fun z => (e4_over_eta4_sq z).im}⟩) (f := e4_over_eta4_sq) (by simp) (by simp)
      exact (hd.2.2 _ 0 3 sum_is_type_fn index_three).2.1 eta2_over_eta3_cubed (fun p => e4_over_eta4_sq p.1 * e4_over_eta4_sq p.1 * e4_over_eta4_sq p.1 - p.2 * p.2 - 1728) (complex_diff_implies_cont_diff_one hU d3)
        (complex_majorant_sub (complex_majorant_sub (complex_majorant_mul (complex_majorant_mul x1 x1) x1) (complex_majorant_mono (by norm_num) (complex_majorant_mul complex_majorant_snd complex_majorant_snd))) (complex_majorant_const 3 _))
        fun z hz => ⟨by linear_combination torus_element_in_commutator z hz, -(1 * eta2_over_eta3_cubed z + eta2_over_eta3_cubed z * 1),
          by simpa [← two_mul] using hn z hz,
          (((hasDerivAt_id' (eta2_over_eta3_cubed z)).fun_mul (hasDerivAt_id' (eta2_over_eta3_cubed z))).const_sub
            (e4_over_eta4_sq z * e4_over_eta4_sq z * e4_over_eta4_sq z)).sub_const 1728⟩
    · have index_three := hd.2.1 U eta2_over_eta3_cubed hU d3 hi fun z hz => by
        rw [(phi_preserves_sum_condition z hz).deriv]; simp [matrix_power, s0 z hz, hn z hz]
      have sum_is_type_fn : smooth_homogeneous (⟨U, {fun z => (eta2_over_eta3_cubed z).re, fun z => (eta2_over_eta3_cubed z).im}⟩ : auxiliary_sequence_data ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [complex_diff_implies_cont_diff_one_re hU d3, complex_diff_implies_cont_diff_one_im hU d3]⟩
      have x1 := complex_majorant_re_im_in_G (C := ⟨U, {fun z => (eta2_over_eta3_cubed z).re, fun z => (eta2_over_eta3_cubed z).im}⟩) (f := eta2_over_eta3_cubed) (by simp) (by simp)
      have box_power := (hd.2.2 _ 0 3 sum_is_type_fn index_three).2.1 e4_over_eta4_sq (fun p => p.2 ^ 3 - eta2_over_eta3_cubed p.1 * eta2_over_eta3_cubed p.1 - 1728) (complex_diff_implies_cont_diff_one hU d2)
        (complex_majorant_sub (complex_majorant_sub (complex_majorant_congr (fun p => by ring) (complex_majorant_mul (complex_majorant_mul complex_majorant_snd complex_majorant_snd) complex_majorant_snd))
          (complex_majorant_mono (by norm_num) (complex_majorant_mul x1 x1))) (complex_majorant_const 3 _))
        fun z hz => ⟨by linear_combination torus_element_in_commutator z hz, ((3 : ℕ) : ℂ) * e4_over_eta4_sq z ^ (3 - 1),
          by simpa using hn z hz, ((hasDerivAt_pow 3 (e4_over_eta4_sq z)).sub_const (eta2_over_eta3_cubed z * eta2_over_eta3_cubed z)).sub_const 1728⟩
      have : mk_domain_with_re_im U = (⟨U, {fun z => (eta2_over_eta3_cubed z).re, fun z => (eta2_over_eta3_cubed z).im}⟩ : auxiliary_sequence_data ℂ).adjoin_element_reduction_mod_p e4_over_eta4_sq := by
        simp only [mk_domain_with_re_im, auxiliary_sequence_data.adjoin_element_reduction_mod_p]
        congr 1
        ext g
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      rw [this]
      exact box_power
  · have a2 := real_fderiv_of_complex_deriv_condition (D := mk_domain_with_re_im U) (α := 3) (fun z hz => ⟨s0 z hz, e2 z hz⟩)
      (complex_majorant_congr (fun z => by ring) (complex_majorant_mono (by norm_num) (complex_majorant_mul (main_composite_result_height_bounds U) (complex_majorant_const 0 (-1 / 3)))))
    have a3 := real_fderiv_of_complex_deriv_condition (D := mk_domain_with_re_im U) (α := 3) (fun z hz => ⟨s0 z hz, phi_preserves_sum_condition z hz⟩)
      (complex_majorant_congr (fun z => by ring) (complex_majorant_mono (by norm_num) (complex_majorant_mul (complex_majorant_mul (primrec2_double_plus_one U) (primrec2_double_plus_one U)) (complex_majorant_const 0 (-1 / 2)))))
    rintro g (rfl | rfl | rfl | rfl) e
    exacts [(a3 e).1, (a3 e).2, (a2 e).1, (a2 e).2]

end s_unit_equation_bound

end

end bounded_height_finiteness.K
