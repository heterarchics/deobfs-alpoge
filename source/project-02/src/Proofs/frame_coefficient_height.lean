import Proofs.adelic_height_approximation
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

open Module lattice_reduction_core
open scoped NNReal Classical

namespace frame_coefficient_height_step

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem valuation_neg_twice_K (hI : valuation_ring_membership_char) (X : Frame Ω F) (x : valuation_subring_data_reduced_basis_valuation Ω F) (n j : ℤ) {f : F}
    (hf : f ∈ X.R n (-Finsupp.single x j)) : x.upper_tail_sup (j - n * X.K x) f := by
  rw [Frame.R, hI Ω F] at hf
  have := hf x
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same] at this
  exact x.val_mono_valuation_algebraic_properties_3 (by omega) this

theorem height_step_single_coeff (hI : valuation_ring_membership_char) (hK : has_valuation_axioms) (X : Frame Ω F) (x : valuation_subring_data_reduced_basis_valuation Ω F)
    (hz : x.to_fin_conversion x.frame_K_of_other_place = 1) (n j : ℤ) (f : F) :
    f ∈ X.R n (-Finsupp.single x (j + 1)) ↔
      f ∈ X.R n (-Finsupp.single x j) ∧ dual_coefficient_map X n x.frame_K_of_other_place x j f = 0 := by
  obtain ⟨-, -, -, -, independent_on_Z, -, -, -, h_le_pow_nine, -⟩ := hK Ω F X x x.frame_K_of_other_place hz
  have hx : ∀ m : ℤ, f ∈ X.R n (-Finsupp.single x m) ↔
      x.upper_tail_sup (m - n * X.K x) f ∧ ∀ P, P ≠ x → P.upper_tail_sup (-(n * X.K P)) f := by
    intro m
    rw [Frame.R, hI Ω F]
    constructor
    · intro h
      refine ⟨?_, fun P hP => ?_⟩
      · have := h x
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same] at this
        exact x.val_mono_valuation_algebraic_properties_3 (by omega) this
      · have := h P
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte] at this
        exact P.val_mono_valuation_algebraic_properties_3 (by omega) this
    · rintro ⟨h1, h2⟩ P
      by_cases hP : P = x
      · subst hP
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same]
        exact P.val_mono_valuation_algebraic_properties_3 (by omega) h1
      · simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte]
        exact P.val_mono_valuation_algebraic_properties_3 (by omega) (h2 P hP)
  rw [hx, hx, h_le_pow_nine, h_le_pow_nine, independent_on_Z, independent_on_Z]
  unfold dual_coefficient_map
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun l hl => h1 l (by omega), h2⟩, h1 j (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun l hl => ?_, h2⟩
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
    · exact h1 l hl
    · exact h3

end frame_coefficient_height_step

theorem height_implication_chain_seven : height_implication_chain_7 := by
  intro hC hA hB hK hL L Ω F _ _ _ _ _ _ t ht hg C x h hh n hn j kernel_nonzero
  obtain ⟨μ, hμ, hs, rfl⟩ := hh
  have hz : x.to_fin_conversion x.frame_K_of_other_place = 1 := x.valuation_uniformizer_val hC.h_val_surjective
  have hM := hA.mean L Ω t ht
  have hD := hA.degree L Ω t ht F F F
  obtain ⟨bound_add_diophantine_approximation_bounds_7, aeval_scaling_homogeneous_norm_and_integral_dependence, -⟩ := hK Ω F C.X x x.frame_K_of_other_place hz
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => dual_coefficient_map C.X n x.frame_K_of_other_place x j q
      map_add' := fun f g => by simp only [dual_coefficient_map, add_div]; exact bound_add_diophantine_approximation_bounds_7 _ _ _
      map_smul' := fun c f => by simp only [dual_coefficient_map, smul_div_assoc, RingHom.id_apply]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ _ }
  set W := C.X.R n (-Finsupp.single x (j : ℤ)) with h_span
  have h_w_nonneg : W ≤ C.X.R n 0 := frame_rank_monotone hC.valuation_ring_membership (Finsupp.le_def.mpr fun P => by
    simp only [Finsupp.add_apply, Finsupp.neg_apply, add_zero,
      Finsupp.single_apply]
    split_ifs <;> omega)
  have existence_of_differentiable_determinant_function : W ⊓ LinearMap.ker l = C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) := by
    ext f
    rw [frame_coefficient_height_step.height_step_single_coeff hC.valuation_ring_membership hK C.X x hz]
    rfl
  have admissible_norm_applied : admissible_norm (C.ν n) W := hD.sub _ _ _ (hB L Ω F t ht hg C n hn).1 h_w_nonneg
  have hex : ∃ v ∈ W, l v ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply kernel_nonzero
    rw [← existence_of_differentiable_determinant_function]
    exact inf_eq_left.mpr fun v frame_derivative_formula => hcon v frame_derivative_formula
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, h1⟩ := (hμ b).unit
    rw [hb] at h1
    simp at h1
  set m : ℤ := n + j with hm
  have hφ : ∀ b, μ b ^ m ≠ 0 := fun b => zpow_ne_zero _ (hμ0 b)
  have h_valuation_prop_3 : finite_dg_structure fun b => neg_log (μ b ^ m) := by
    have := hM.map₂ (fun a _ => (m : ℝ) * a) _ _ (by simp) hs hs
    simpa [valuation_mul_pow] using this
  have key := ((hL L Ω t ht F (C.ν n) W l (fun b => μ b ^ m) admissible_norm_applied hex hφ).2 h_valuation_prop_3).1
    fun b v frame_derivative_formula => (hμ b).upper n (by omega) j v (h_w_nonneg frame_derivative_formula) (frame_coefficient_height_step.valuation_neg_twice_K hC.valuation_ring_membership C.X x n j frame_derivative_formula)
  have h_sieve_weight : (step_mean fun b => neg_log (μ b ^ m)) = m * step_mean fun b => neg_log (μ b) := by
    rw [← hM.integral_axioms_2.smul (m : ℝ) _ hs]
    congr 1
    funext b
    simp [valuation_mul_pow]
  rw [existence_of_differentiable_determinant_function, h_sieve_weight] at key
  unfold sup_value
  rw [hm] at key
  push_cast at key
  linarith

end bounded_height_framework.reduced_basis_valuation.Height
