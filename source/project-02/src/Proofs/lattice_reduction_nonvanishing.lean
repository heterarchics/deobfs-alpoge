import Proofs.eigenvalue_decomposition
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem lattice_reduction_implies_basis_nonvanishing : evaluation_bounds_and_jacobian := by
  intro hC hP hK L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hS
  obtain ⟨-, θ, hθ, -, -, h_theta_bound_11⟩ := hP Ω F C.X
  have hlift : ∀ i, good_element_condition_growth_sequence_moments (Matrix.vecCons d₀ d i) (Matrix.vecCons a₀ a i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hS.lift.1
    · simpa using hS.lift.2 i
  have homomorphism_lift_via_surjection : ∀ i (q : C.X.R 2 0), frame_deriv_sum C.X (Matrix.vecCons a₀ a i) q = θ (Matrix.vecCons d₀ d i) q :=
    fun i q => hθ _ _ (hlift i) q
  have : FiniteDimensional Ω (C.X.R 2 0) := hC.h_finite_dim_7 Ω F _
  have total_coeff_degree : ((2 : ℤ) • C.X.K + 0 : divisor_data Ω F).degree_2 = 4 * (genus_2 Ω F : ℤ) - 4 := by
    rw [add_zero, divisor_data.divisor_smul_coeff, hC.rank_formula_3 Ω F C.X]; ring
  have hdim : finrank Ω (C.X.R 2 0) = r + 1 := by
    have h1 := hC.finrank_degree Ω F ((2 : ℤ) • C.X.K + 0) (by rw [total_coeff_degree]; omega)
    rw [total_coeff_degree] at h1
    have h2 := hS.card
    show finrank Ω (bounded_element_submodule Ω ((2 : ℤ) • C.X.K + 0)) = r + 1
    omega
  let Φ : C.X.R 2 0 →ₗ[Ω] (Fin (r + 1) → Ω) := LinearMap.pi fun i => θ (Matrix.vecCons d₀ d i)
  have hinj : Function.Injective Φ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun q hq => ?_)
    have h0 : ∀ i, frame_deriv_sum C.X (Matrix.vecCons a₀ a i) q = 0 := fun i => by rw [homomorphism_lift_via_surjection]; exact congrFun hq i
    exact Subtype.ext (hS.inj q q.2 (by simpa using h0 0) fun i => by simpa using h0 i.succ)
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim, Module.finrank_fin_fun])).1 hinj
  have hN : ∀ (δ : Derivation ℤ Ω Ω) (α : Derivation ℤ F F), good_element_condition_growth_sequence_moments δ α → (δ t = 0 ∨ δ t = 1) →
      (∀ c, ∃ c', δ (algebraMap L Ω c) = algebraMap L Ω c') → ∀ q ∈ C.X.R 2 0, (∀ γ, C.ρ γ q = q) →
      frame_deriv_sum C.X α q ∈ C.N.1 := by
    intro δ α hl ht hL q hq hinv
    have hcomm := ((hK L Ω t hb C.N).2 δ ht hL).2
    rw [hθ δ α hl ⟨q, hq⟩]
    refine (hK L Ω t hb C.N).1 _ fun γ => ?_
    have := h_theta_bound_11 (C.ρ γ) γ.toRingEquiv (C.aeval_intertwining γ) δ δ (fun c => hcomm γ c) ⟨q, hq⟩ ⟨q, hq⟩ (by
      show q = C.ρ γ q * C.X.D (C.ρ γ C.X.x) ^ 2
      rw [C.fix γ, C.X.hD, one_pow, mul_one, hinv γ])
    exact this.symm
  obtain ⟨q_bracket_bound, integral_valued_implies_bounded_denominator⟩ := hsurj fun _ => 1
  have h_theta_le_bound : θ d₀ q_bracket_bound = 1 := congrFun integral_valued_implies_bounded_denominator 0
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (θ d₀)
  refine ⟨fun q hq h => hS.inj q hq (h d₀ a₀ hS.lift.1) fun i => h (d i) (a i) (hS.lift.2 i),
    fun q hq hinv => ⟨hN d₀ a₀ hS.lift.1 (Or.inr hS.edge_point.1) (fun c => ⟨0, by rw [hS.edge_point.2 c, map_zero]⟩)
      q hq hinv, fun i => hN (d i) (a i) (hS.lift.2 i) (Or.inl (hS.smooth_number_large_range_existence i).1) (hS.smooth_number_large_range_existence i).2 q hq hinv⟩,
    ⟨f, fun q hq => ?_, ?_⟩, ?_, ?_⟩
  · have := LinearMap.congr_fun hf ⟨q, hq⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at this
    rw [this]; exact (hθ d₀ a₀ hS.lift.1 ⟨q, hq⟩).symm
  · rw [eq_top_iff]; intro y _
    refine ⟨y • (q_bracket_bound : F), (C.X.R 2 0).smul_mem y q_bracket_bound.2, ?_⟩
    have := LinearMap.congr_fun hf (y • q_bracket_bound)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, Submodule.coe_smul] at this
    rw [this, map_smul, h_theta_le_bound, smul_eq_mul, mul_one]
  · let B := Module.finBasisOfFinrankEq Ω (C.X.R 2 0) hdim
    refine ⟨fun j => (B j : F), ?_⟩
    rw [show (fun j => (B j : F)) = (C.X.R 2 0).subtype ∘ B from rfl, Set.range_comp, Submodule.span_image,
      B.span_eq, Submodule.map_top, Submodule.range_subtype]
  · intro e he
    have hmem : ∀ j, e j ∈ C.X.R 2 0 := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
    have hli : LinearIndependent Ω e := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, he, hdim, Fintype.card_fin]
    refine ⟨hli, fun h0 => ?_, fun g => ?_⟩
    · unfold derivative_product at h0
      obtain ⟨v, cons_le_sum_pairs, frame_derivative_formula⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hq : Φ (∑ j, v j • ⟨e j, hmem j⟩) = 0 := by
        funext i
        have := congrFun frame_derivative_formula i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
        simp only [Φ, LinearMap.pi_apply, map_sum, map_smul, smul_eq_mul, Pi.zero_apply]
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [homomorphism_lift_via_surjection i ⟨e j, hmem j⟩, mul_comm]
      have zero_character_bounded_denominator := hinj (hq.trans (map_zero Φ).symm)
      apply cons_le_sum_pairs
      have h3 : ∑ j, v j • e j = 0 := by
        have := congrArg Subtype.val zero_character_bounded_denominator
        simpa using this
      ext j
      exact Fintype.linearIndependent_iff.1 hli v h3 j
    · unfold derivative_product
      have hm : (Matrix.of fun i j => frame_deriv_sum C.X (Matrix.vecCons a₀ a i) (∑ k, g j k • e k)) =
          (Matrix.of fun i j => frame_deriv_sum C.X (Matrix.vecCons a₀ a i) (e j)) * g.transpose := by
        ext i j
        have hs : ∑ k, g j k • e k ∈ C.X.R 2 0 :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmem k)
        have coroot_commutes_with_other_e : (⟨∑ k, g j k • e k, hs⟩ : C.X.R 2 0) = ∑ k, g j k • ⟨e k, hmem k⟩ :=
          Subtype.ext (by simp)
        rw [Matrix.of_apply, show ∑ k, g j k • e k = ((⟨∑ k, g j k • e k, hs⟩ : C.X.R 2 0) : F) from rfl,
          homomorphism_lift_via_surjection i, coroot_commutes_with_other_e, map_sum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, Matrix.of_apply, homomorphism_lift_via_surjection i ⟨e k, hmem k⟩, Matrix.transpose_apply, mul_comm]
      rw [hm, Matrix.det_mul, Matrix.det_transpose, mul_comm]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
