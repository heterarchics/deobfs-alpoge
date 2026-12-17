import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex Filter Topology

variable {g : ℕ}

private theorem symmetric_perturbation_stays_in_set {τ Δ : triplet_structure g} (hτ : τ ∈ symm_implies g) (hΔ : Δ.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, τ + t • Δ ∈ symm_implies g := by
  have hq : ∀ᶠ t : ℂ in 𝓝 0, ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1,
      0 < u ⬝ᵥ ((τ + t • Δ).map im *ᵥ u) := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun u hu => ?_
    have hc : Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ ((τ + p.1 • Δ).map im *ᵥ p.2) :=
      continuous_snd.dotProduct
        (((continuous_const.add (continuous_fst.smul continuous_const)).matrix_map
          continuous_im).matrix_mulVec continuous_snd)
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have h0 : 0 < u ⬝ᵥ ((τ + (0 : ℂ) • Δ).map im *ᵥ u) := by
      simpa using hτ.2.dotProduct_mulVec_pos hu0
    exact continuousAt_const.eventually_lt hc.continuousAt h0
  filter_upwards [hq] with t ht
  have hsym : (τ + t • Δ).IsSymm := hτ.1.add (hΔ.smul t)
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hsym.eq]
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simp [norm_smul, hn.ne']
    have hpos := mul_pos hn (mul_pos hn (ht _ hu))
    have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [star_trivial, e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact hpos

theorem non_splitting_chain_holds : chart_smoothness_and_injectivity := by
  intro g M 𝒯 hL X τ₀ m D Φ hX hC
  obtain rfl := hC.val
  have hmaps : Set.MapsTo (fun w i j => Φ w i j) D {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ symm_implies g} :=
    fun w hw => hX (hC.g_S_bound ▸ Set.mem_image_of_mem Φ hw)
  refine ⟨fun u hu => hu.comp hC.jet_implies hmaps, fun s hs => ?_⟩
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  have hD : D ∈ 𝓝 (0 : Fin m → ℂ) := hC.op.mem_nhds hC.zero
  have h_tau0_nonneg : Φ 0 ∈ symm_implies g := hmaps hC.zero
  set φ : (Fin m → ℂ) → Fin g → Fin g → ℂ := fun w i j => Φ w i j
  set φ' := fderiv ℂ φ 0
  have hφ : HasFDerivAt φ φ' 0 := ((hC.jet_implies 0 hC.zero).differentiableAt hD).hasFDerivAt
  let transp : (Fin g → Fin g → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => Fin g → ℂ) j)
  have hswap : φ' = transp.comp φ' := by
    refine hφ.unique ((transp.hasFDerivAt.comp 0 hφ).congr_of_eventuallyEq ?_)
    filter_upwards [hD] with w hw
    funext i j
    exact ((hX (hC.g_S_bound ▸ Set.mem_image_of_mem Φ hw) : Φ w ∈ symm_implies g).1.apply i j).symm
  have hN : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i => rational_theta_series M (Matrix.of τ) i)
      {τ | Matrix.of τ ∈ symm_implies g} := differentiableOn_pi.2 hB.jet_implies
  obtain ⟨L, h_witness_81⟩ : ∃ L, HasFDerivWithinAt (fun τ : Fin g → Fin g → ℂ => fun i => rational_theta_series M (Matrix.of τ) i)
      L {τ | Matrix.of τ ∈ symm_implies g} (φ 0) := ⟨_, (hN _ h_tau0_nonneg).hasFDerivWithinAt⟩
  have hG : HasFDerivAt (fun w => rational_theta_series M (Φ w)) (L.comp φ') 0 :=
    h_witness_81.comp_hasFDerivAt 0 hφ (eventually_of_mem hD hmaps)
  let flat_lift_composed_chain_morphism : (Fin (m + 1) → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hG' : HasFDerivAt (fun w => rational_theta_series M (Φ w)) (L.comp φ') (flat_lift_composed_chain_morphism 0) := by rwa [map_zero]
  have hF := ((hasFDerivAt_apply (0 : Fin (m + 1)) (0 : Fin (m + 1) → ℂ)).const_add s).smul
    (hG'.comp (0 : Fin (m + 1) → ℂ) flat_lift_composed_chain_morphism.hasFDerivAt)
  have hF' : HasFDerivAt (fun w : Fin (m + 1) → ℂ => (s + w 0) • rational_theta_series M (Φ (Fin.tail w)))
      ((s + (0 : Fin (m + 1) → ℂ) 0) • (L.comp φ').comp flat_lift_composed_chain_morphism +
        (ContinuousLinearMap.proj 0).smulRight (rational_theta_series M (Φ (flat_lift_composed_chain_morphism 0)))) 0 := hF
  rw [hF'.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hwi : ∀ i, s * L (φ' (flat_lift_composed_chain_morphism w)) i + w 0 * rational_theta_series M (Φ 0) i = 0 := by
    intro i
    have := congrFun hw i
    simpa [flat_lift_composed_chain_morphism, map_zero] using this
  set Δ' : Fin g → Fin g → ℂ := φ' (flat_lift_composed_chain_morphism w)
  have hsym : (Matrix.of Δ').IsSymm := by
    ext i j
    exact (congrArg (fun F : (Fin m → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) => F (flat_lift_composed_chain_morphism w) i j) hswap).symm
  have has_deriv_at_smul_single : HasDerivAt (fun t : ℂ => φ 0 + t • Δ') Δ' 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ').const_add (φ 0)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t : ℂ in 𝓝 0, φ 0 + t • Δ' ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ symm_implies g} :=
    symmetric_perturbation_stays_in_set h_tau0_nonneg hsym
  have has_fderiv : HasFDerivWithinAt (fun τ : Fin g → Fin g → ℂ => fun i => rational_theta_series M (Matrix.of τ) i)
      L {τ | Matrix.of τ ∈ symm_implies g} ((fun t : ℂ => φ 0 + t • Δ') 0) := by simpa using h_witness_81
  have homogeneous_poly_deriv_at_zero := has_fderiv.comp_hasDerivAt 0 has_deriv_at_smul_single homogeneous_form_eval_diophantine_approximation_main_2
  have hΔ : Matrix.of Δ' = 0 := by
    refine hB.derivative_injectivity (Φ 0) h_tau0_nonneg (Matrix.of Δ') (-w 0 / s) hsym fun i => ?_
    have hi := (hasDerivAt_pi.1 homogeneous_poly_deriv_at_zero i).deriv
    have hL : L Δ' i = -w 0 / s * rational_theta_series M (Φ 0) i := by
      rw [div_mul_eq_mul_div, eq_div_iff hs]
      linear_combination hwi i
    exact hi.trans hL
  have boolean_component_weight : flat_lift_composed_chain_morphism w = 0 := hC.derivative_injectivity (hΔ.trans (map_zero φ').symm)
  have hw0 : w 0 = 0 := by
    obtain ⟨T, hT, kernel_nonzero⟩ := hB.Z_F_family _ h_tau0_nonneg
    obtain ⟨i, h_mem_subring⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
    have h := hwi i
    rw [show Δ' = 0 from hΔ, map_zero, Pi.zero_apply, mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_right (Finset.prod_ne_zero_iff.1 kernel_nonzero i h_mem_subring)
  funext k
  refine Fin.cases hw0 (fun k => ?_) k
  exact congrFun boolean_component_weight k

end matrix_quadratic_form_bounds
