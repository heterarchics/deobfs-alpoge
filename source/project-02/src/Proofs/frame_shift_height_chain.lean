import Proofs.adelic_height_approximation
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

open Module
open scoped NNReal Classical

namespace frame_scalar_shift

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem frame_shift_under_scalar_multiplication (hc : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (c n : ℤ) {s : F} (hs0 : s ≠ 0) :
    (X.R n 0).map (LinearMap.mul Ω F s) = X.R (c + n) (-(property_closed_under_division Ω s + c • X.K)) := by
  have hM := hc.valuation_log_index_multiplicative_height_valuation_decompositio
  have hI := hc.valuation_ring_membership
  have hds : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, (property_closed_under_division Ω s + c • X.K) P = P.to_fin_conversion s + c * X.K P := fun P => by
    simp [valuation_agrees_with hc.valuation_finite_support_3 hs0]
  ext p
  simp only [Submodule.mem_map, LinearMap.mul_apply']
  unfold Frame.R
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hI] at hq ⊢
    intro P
    have h1 := P.field_valuation_mul hM ((P.iff_le_valuation hs0).2 le_rfl) (hq P)
    refine P.val_mono_valuation_algebraic_properties_3 ?_ h1
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul]
    omega
  · intro hp
    refine ⟨p / s, ?_, mul_div_cancel₀ p hs0⟩
    rw [hI] at hp ⊢
    intro P
    by_cases hp0 : p = 0
    · simp [hp0, valuation_subring_data_reduced_basis_valuation.zero_base_valuation_arithmetic_laurent_series]
    have h1 := (P.iff_le_valuation hp0).1 (hp P)
    refine (P.iff_le_valuation (div_ne_zero hp0 hs0)).2 ?_
    rw [P.valuation_div_subtracts hM hp0 hs0]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul] at h1 ⊢
    omega

end frame_scalar_shift

open frame_scalar_shift

theorem height_implication_chain_11_main : height_implication_chain_11 := by
  intro hc ha hb hn L Ω F _ _ _ _ _ _ t ht hg C c norm_inv_two_complex_le_one s hs hs0
  have hdl := ha.degree L Ω t ht F F F
  have hI := hc.valuation_ring_membership
  obtain ⟨E, hE⟩ : ∃ E : divisor_data Ω F, E = property_closed_under_division Ω s + c • C.X.K := ⟨_, rfl⟩
  have h_e_eq_zero : (0 : divisor_data Ω F) ≤ E := Finsupp.le_def.2 fun P => by
    have h1 := (hI Ω F _ s).1 hs P
    rw [P.iff_le_valuation hs0] at h1
    simp only [hE, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, valuation_agrees_with hc.valuation_finite_support_3 hs0,
      Finsupp.coe_zero, Pi.zero_apply, add_zero] at h1 ⊢
    omega
  have degree_map_preserved := hc.rank_formula_3 Ω F C.X
  have total_coeff_degree : E.degree_2 = c * (2 * genus_2 Ω F - 2) := by
    rw [hE, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, hc.valuation_sep Ω F s hs0, degree_map_preserved, zero_add]
  refine ⟨E, h_e_eq_zero, total_coeff_degree, fun n hn2 => ?_⟩
  obtain ⟨h_mul_c, -, -, -, mulC⟩ := hb L Ω F t ht hg C c norm_inv_two_complex_le_one
  obtain ⟨nat_add_definable, -, -, -, -⟩ := hb L Ω F t ht hg C n hn2
  obtain ⟨admissible_ring_exists, -, -, -, -⟩ := hb L Ω F t ht hg C (c + n) (by omega)
  have is_unit_preserved_under_ring_map := frame_shift_under_scalar_multiplication hc C.X c n hs0
  rw [← hE] at is_unit_preserved_under_ring_map
  have hle : C.X.R (c + n) (-E) ≤ C.X.R (c + n) 0 :=
    frame_rank_monotone hI (Finsupp.le_def.2 fun P => by
      have := Finsupp.le_def.1 h_e_eq_zero P
      simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega)
  have ad_single_eq_cast : admissible_norm (C.ν (c + n)) ((C.X.R n 0).map (LinearMap.mul Ω F s)) := by
    rw [is_unit_preserved_under_ring_map]; exact hdl.sub _ _ _ admissible_ring_exists hle
  have bound : ∀ b : ring_hom_data L t, ∀ v ∈ C.X.R c 0, ∀ q ∈ C.X.R n 0,
      C.ν (c + n) b (v * q) ≤ C.ν c b v * C.ν n b q := fun b v frame_derivative_formula q hq => (mulC n hn2 b v frame_derivative_formula q hq).1
  have pos : ∀ b : ring_hom_data L t, 0 < C.ν c b s := fun b => by
    obtain ⟨r, e, h_deformation, h_witness_3⟩ := h_mul_c.1 b
    rw [← h_deformation] at hs
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hs
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact hs0 (by simp [h])
    rw [h_witness_3 a]
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (Finset.le_sup (Finset.mem_univ i))
  have hml := hdl.map_le (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F s) (C.X.R n 0) (fun b => C.ν c b s)
    nat_add_definable ad_single_eq_cast pos (hdl.line (C.ν c) (C.X.R c 0) s h_mul_c hs hs0).1
    (fun b q hq => by rw [LinearMap.mul_apply']; exact bound b s hs q hq)
  have existence_of_differentiable_determinant_function : C.X.R n 0 ⊓ LinearMap.ker (LinearMap.mul Ω F s) = ⊥ := by
    rw [LinearMap.ker_eq_bot.2 (mul_right_injective₀ hs0), inf_bot_eq]
  rw [existence_of_differentiable_determinant_function, (hn L Ω t ht F (C.ν n) (C.X.R n 0) 0 nat_add_definable).1, is_unit_preserved_under_ring_map] at hml
  have hrk := hc.finrank_degree Ω F ((c + n) • C.X.K + -E) (by
    rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.valuation_neg_reduced_basis_valuation, total_coeff_degree, degree_map_preserved]; nlinarith)
  rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.valuation_neg_reduced_basis_valuation, total_coeff_degree, degree_map_preserved] at hrk
  have finrank_eq_2 : (finrank Ω (C.X.R (c + n) (-E)) : ℝ) = (2 * n - 1) * (genus_2 Ω F - 1) := by
    have h2 : ((finrank Ω (C.X.R (c + n) (-E)) : ℤ) : ℝ) = ((2 * n - 1) * (genus_2 Ω F - 1) : ℤ) := by
      unfold Frame.R; rw [hrk]; ring_nf
    push_cast at h2
    exact h2
  refine ⟨?_, fun a hna => ?_⟩
  · unfold sup_value norm_of_vector
    rw [neg_zero, ← finrank_eq_2]
    linarith
  · have h_conclusion_3 := (hn L Ω t ht F (C.ν c) (C.X.R c 0) 0 h_mul_c).2.2.2 s hs hs0
    have hsub : (Ω ∙ s) ≤ C.X.R c 0 := (Submodule.span_singleton_le_iff_mem _ _).2 hs
    have admissible_norm_map : admissible_norm (C.ν (c + n)) (Submodule.map₂ (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0)) := by
      rw [Submodule.map₂_span_singleton_eq_map]; exact ad_single_eq_cast
    have height_of_pair_u_one := hdl.tensor (C.ν c) (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0) _ _
      (hdl.sub _ _ _ h_mul_c hsub) nat_add_definable admissible_norm_map
      (fun b v frame_derivative_formula q hq => by rw [LinearMap.mul_apply']; exact bound b v (hsub frame_derivative_formula) q hq) h_conclusion_3 hna
    rwa [Submodule.map₂_span_singleton_eq_map, is_unit_preserved_under_ring_map, neg_add_eq_sub] at height_of_pair_u_one

end bounded_height_framework.reduced_basis_valuation.Height
