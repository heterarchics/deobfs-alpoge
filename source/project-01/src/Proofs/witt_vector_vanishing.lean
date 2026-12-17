import Proofs.witt_vector_filtration_18

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms perturbed_point)

private lemma ghost_component_vanishes (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : valuation_ring_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) (theorem_implies : (k : ℝ) < t) :
    perturbed_point p K n t k r = ⊥ := by
  have h : (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h₁
    rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ degree_2 p 1 a := h₁ ha
    have e₂ : degree_2 p 1 a ≤ k := h₂ ha
    linarith
  rw [perturbed_point, h, Submodule.map_bot]

private lemma constant_coeff_commutes_with_witt_map (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : valuation_ring_structure p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => m + 1) K) P).coeff 0) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K x P).coeff 0 := by
  let f : local_chart_data_theta_series_lie_algebra K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (witt_eval_hom_witt_vector_polynomial_idioms p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, teichm_ller_lift, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem witt_vector_vanishing_under_unit_condition : vanishing_under_unit_condition_witt_vector_valuation_filtration_3_2 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x theorem_implies hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [ghost_component_vanishes p (m + 1) _ (by exact_mod_cast theorem_implies), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have left_kernel_of_one_minus_eps : (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (det_ratio_def ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := constant_coeff_commutes_with_witt_map p m x (det_ratio_def ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ left_kernel_of_one_minus_eps)

end bounded_height_framework_2.witt_vector_valuation_filtration
