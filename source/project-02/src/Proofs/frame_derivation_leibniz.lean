import Proofs.flat_derivation_extension
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.exponential_series_and_frame_derivations

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

noncomputable def commutator_derivation (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : good_element_condition_growth_sequence_moments d a) : Derivation Ω F F :=
  Derivation.mk'
    { toFun := fun f => X.D (a f) - a (X.D f)
      map_add' := fun f g => by simp only [map_add]; ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, ha c, Derivation.map_algebraMap,
          mul_zero, add_zero]
        ring }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, map_add]
      ring

theorem frame_derivation_leibniz_expansion (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : good_element_condition_growth_sequence_moments d a) (f : F) : X.D (a f) = a (X.D f) + X.D (a X.x) * X.D f := by
  have h := hL.derivation_scaling_value Ω F X.D (commutator_derivation X ha) X.x X.hD
  have hf := congrArg (fun δ : Derivation Ω F F => δ f) h
  simp only [Derivation.smul_apply, smul_eq_mul] at hf
  change X.D (a f) - a (X.D f) = (X.D (a X.x) - a (X.D X.x)) * X.D f at hf
  rw [X.hD, Derivation.map_one_eq_zero, sub_zero] at hf
  linear_combination hf

theorem derivation_preserves_R3 (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : good_element_condition_growth_sequence_moments d a) (homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, P.upper_tail_sup 0 (a P.frame_K_of_other_place)) {q : F} (hq : q ∈ X.R 3 0) :
    a q + 3 * q * X.D (a X.x) ∈ X.R 3 0 := by
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  unfold Frame.R at hq ⊢
  rw [hL.valuation_ring_membership] at hq ⊢
  intro P
  have neg_j_tau_product := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at neg_j_tau_product ⊢
  have hz : P.to_fin_conversion P.frame_K_of_other_place = 1 := P.valuation_uniformizer_val hL.h_val_surjective
  obtain ⟨hw, hK⟩ := X.frame_derivative_and_K_identity hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value hL.frame_k_formula P hz
  have h_analytic_5 := frame_derivation_leibniz_expansion hL X ha P.frame_K_of_other_place
  have h_z_prop : a P.frame_K_of_other_place ∈ P.R := (hL.valuation_ring_char Ω F P _).mpr (homogeneous_lift_valuation_coefficient_matrix_encoding P)
  rw [hK] at neg_j_tau_product ⊢
  set z := P.frame_K_of_other_place
  set w := X.D z
  have height_bound_with_discriminant_height_and_lattice_definitions : q / w ^ 3 ∈ P.R := by
    rw [hL.valuation_ring_char]
    rcases neg_j_tau_product with h0 | h0
    · left; rw [h0, zero_div]
    · by_cases zero_character_bounded_denominator : q = 0
      · left; rw [zero_character_bounded_denominator, zero_div]
      · right
        rw [P.valuation_div_subtracts hM zero_character_bounded_denominator (pow_ne_zero 3 hw), P.valuation_nat_pow_scales hM hw]
        push_cast
        linarith
  set h := q / w ^ 3 with hh
  have h_choose_q : q = w ^ 3 * h := by rw [hh]; field_simp
  have h_weyl_norm := ((hL.h_derivation_coeff_formula Ω F P z a d hz ha).1).mpr h_z_prop
  let e : Derivation ℤ F F := w⁻¹ • X.D.restrictScalars ℤ
  have he : ∀ f, e f = w⁻¹ * X.D f := fun f => rfl
  have he0 : ∀ c : Ω, e (algebraMap Ω F c) = algebraMap Ω F ((0 : Derivation ℤ Ω Ω) c) := by
    intro c
    rw [he, Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
  have hl_backward := ((hL.h_derivation_coeff_formula Ω F P z e 0 hz he0).1).mpr
    (by rw [he, inv_mul_cancel₀ hw]; exact P.R.one_mem)
  have commutator_in_r : a h + 3 * h * e (a z) ∈ P.R := by
    refine add_mem (h_weyl_norm h height_bound_with_discriminant_height_and_lattice_definitions) (mul_mem (mul_mem ?_ height_bound_with_discriminant_height_and_lattice_definitions) (hl_backward _ h_z_prop))
    rw [show (3 : F) = 1 + 1 + 1 by norm_num]
    exact add_mem (add_mem P.R.one_mem P.R.one_mem) P.R.one_mem
  have heq : a q + 3 * q * X.D (a X.x) = w ^ 3 * (a h + 3 * h * e (a z)) := by
    rw [he, h_analytic_5, h_choose_q, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [heq, show -(3 * -P.to_fin_conversion w) = 3 * P.to_fin_conversion w + 0 by ring]
  refine P.field_valuation_mul hM ?_ ((hL.valuation_ring_char Ω F P _).mp commutator_in_r)
  right
  rw [P.valuation_nat_pow_scales hM hw]
  push_cast
  rfl

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.exponential_series_and_frame_derivations
