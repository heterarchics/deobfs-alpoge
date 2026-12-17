import Proofs.valuation_deriv_axioms

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical

namespace polynomial_neg_one_evaluation

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem polynomial_value_neg_one (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {p u : F} (hp : P.to_fin_conversion p = 1)
    (hp0 : p ≠ 0) (h : P.upper_tail_sup 0 (u - p⁻¹)) : P.to_fin_conversion u = -1 := by
  have hinv : P.to_fin_conversion p⁻¹ = -1 := by rw [P.valuation_inv_negates hM hp0, hp]
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : p⁻¹ ≠ 0 := inv_ne_zero hp0
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact kernel_preservation_bounded_height_polynomials_and_eigenform_exi (neg_eq_zero.mp h)
    · rw [P.valuation_neg_symmetry hM, hinv] at h
      omega
  have h1 : P.upper_tail_sup (-1) u := by
    have := hA k F P (-1) _ _ (P.val_mono_valuation_algebraic_properties_3 (by norm_num) h) (Or.inr hinv.ge : P.upper_tail_sup (-1) p⁻¹)
    rwa [sub_add_cancel] at this
  have h2 : ¬ P.upper_tail_sup 0 u := by
    intro hu0
    have := P.val_sub_valuation_algebraic_properties_3 hM hA hu0 h
    rw [sub_sub_cancel] at this
    rcases this with h | h
    · exact kernel_preservation_bounded_height_polynomials_and_eigenform_exi h
    · omega
  rcases h1 with h1 | h1
  · exact absurd h1 hu
  · have : ¬ 0 ≤ P.to_fin_conversion u := fun h' => h2 (Or.inr h')
    omega

end polynomial_neg_one_evaluation

theorem opaque_prop_e_chain : prop_e_lattice_reduction_core := by
  intro hL hC hA hS hK hD hM Ω F _ _ _ _ X
  obtain ⟨lift, -, -, -⟩ := hA Ω F X
  obtain ⟨θ, hθ⟩ := hK Ω F X
  refine ⟨lift, θ, hθ, fun d => ?_, fun hV y => ?_, ?_⟩
  · obtain ⟨a, ha, -⟩ := (lift d 0).exists
    constructor
    · intro h0
      by_cases hP : Nonempty (valuation_subring_data_reduced_basis_valuation Ω F)
      · obtain ⟨y⟩ := hP
        obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 0 ha fun q hq => by
          rw [zero_mul]
          exact (hθ d a ha ⟨q, hq⟩).trans (by rw [h0]; rfl)
        refine ⟨a', ha', fun P => ?_⟩
        by_cases h_deriv_approx : P = y
        · subst h_deriv_approx
          simpa using hy
        · exact hreg P h_deriv_approx
      · exact ⟨a, ha, fun P => (hP ⟨P⟩).elim⟩
    · rintro ⟨a', ha', hreg⟩
      refine LinearMap.ext fun q => ?_
      rw [← hθ d a' ha' q, hS Ω F X d a' ∅ (fun P => P.frame_K_of_other_place) 0 ha' ⟨by simp, fun P _ => hreg P⟩ q q.2]
      simp
  · have hz := y.valuation_uniformizer_val hL.h_val_surjective
    obtain ⟨bound_add_diophantine_approximation_bounds_7, aeval_scaling_homogeneous_norm_and_integral_dependence, -⟩ := hC Ω F X y y.frame_K_of_other_place hz
    let φ : X.R 2 0 →ₗ[Ω] Ω :=
      { toFun := fun q => dual_coefficient_map X 2 y.frame_K_of_other_place y 0 q
        map_add' := fun q q' => by
          simp only [dual_coefficient_map, Submodule.coe_add, add_div]
          exact bound_add_diophantine_approximation_bounds_7 0 _ _
        map_smul' := fun c q => by
          simp only [dual_coefficient_map, Submodule.coe_smul, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
          exact aeval_scaling_homogeneous_norm_and_integral_dependence 0 c _ }
    have : FiniteDimensional Ω (X.R 2 0) := hL.h_finite_dim_7 Ω F _
    have co_intertwining : (LinearMap.range θ).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v frame_derivative_formula => Subtype.ext ?_
      rw [Submodule.mem_dualCoannihilator] at frame_derivative_formula
      exact hV v.1 v.2 fun d a ha => (hθ d a ha v).trans (frame_derivative_formula (θ d) ⟨d, rfl⟩)
    have htop : LinearMap.range θ = ⊤ := by
      have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range θ)
      rwa [co_intertwining, Submodule.dualAnnihilator_bot, eq_comm] at this
    obtain ⟨d, hd⟩ : φ ∈ LinearMap.range θ := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 1 ha fun q hq => by
      rw [one_mul]
      exact (hθ d a ha ⟨q, hq⟩).trans (by rw [hd]; rfl)
    refine ⟨d, a', ha', polynomial_neg_one_evaluation.polynomial_value_neg_one hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation y hz (y.valuation_uniformizer_is_nonzero hL.h_val_surjective) ?_,
      hreg⟩
    simpa using hy
  · intro j σ hj d d' hd q q' hq'
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', homomorphism_lift_via_surjection⟩ := hM Ω F X ⟨j, σ, hj⟩ d d' a hd ha
    rw [← hθ d' a' ha' q', ← hθ d a ha q, hq']
    exact homomorphism_lift_via_surjection q.1 q.2 (hq' ▸ q'.2)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
