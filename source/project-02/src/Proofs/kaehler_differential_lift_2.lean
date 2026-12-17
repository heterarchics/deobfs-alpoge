import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem lift_kaehler_differential_squeeze_lemma (Φ : Frame k F) (q s : F) :
    Φ.D.liftKaehlerDifferential (q • KaehlerDifferential.D k F s) = q * Φ.D s := by
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem lift_kaehler_differential_injective (hO : derivation_scaling_by_unit_value) (Φ : Frame k F) :
    Function.Injective Φ.D.liftKaehlerDifferential := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  rw [← Module.forall_dual_apply_eq_zero_iff F ω]
  intro ψ
  have hD := hO k F Φ.D (ψ.compDer (KaehlerDifferential.D k F)) Φ.x Φ.hD
  have hψ : ψ = (ψ.compDer (KaehlerDifferential.D k F) Φ.x) • Φ.D.liftKaehlerDifferential := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation k F)
    intro s
    have hs := congrArg (fun d : Derivation k F F => d s) hD
    simp only [Derivation.smul_apply, smul_eq_mul] at hs
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, ← hs]
    rfl
  rw [hψ, LinearMap.smul_apply, hω, smul_zero]

private theorem ratio_in_valuation_ring_reduced_basis_valuation (hE : exists_derivation_unit_value) (hO : derivation_scaling_by_unit_value) (hX : derivation_coefficient_formula_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) {s : F}
    (hs : s ∈ P.R) : Φ.D s / Φ.D z ∈ P.R := by
  have hDz := Φ.frame_derivative_nonzero_at_root_reduced_basis_valuation hC hE hO P hz
  let a : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
  have ha : ∀ f, a f = Φ.D f / Φ.D z := fun f => by
    simp [a, div_eq_inv_mul]
  have hb : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
    intro c
    simp [ha]
  have h1 := (hX k F P z a 0 hz hb).1.mpr (by rw [ha, div_self hDz]; exact P.R.one_mem)
  simpa [ha] using h1 s hs

private theorem valuation_ring_equiv_truncation (hE : exists_derivation_unit_value) (hO : derivation_scaling_by_unit_value) (hX : derivation_coefficient_formula_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1)
    (ω : Ω[F⁄k]) :
    ω ∈ AddSubmonoid.closure {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s} ↔
      Φ.D.liftKaehlerDifferential ω / Φ.D z ∈ P.R := by
  have hDz := Φ.frame_derivative_nonzero_at_root_reduced_basis_valuation hC hE hO P hz
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem η hη =>
      obtain ⟨r, hr, s, hs, rfl⟩ := hη
      rw [lift_kaehler_differential_squeeze_lemma, mul_div_assoc]
      exact P.R.mul_mem _ _ hr (ratio_in_valuation_ring_reduced_basis_valuation hE hO hX hC Φ P hz hs)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, add_div]
      exact P.R.add_mem _ _ ha hb
  · intro h
    apply AddSubmonoid.subset_closure
    refine ⟨_, h, z, (hR k F P z).mpr (Or.inr (by omega)), ?_⟩
    apply lift_kaehler_differential_injective hO Φ
    rw [lift_kaehler_differential_squeeze_lemma, div_mul_cancel₀ _ hDz]

private theorem valuation_condition_via_frame_differential (hE : exists_derivation_unit_value) (hO : derivation_scaling_by_unit_value) (hK : frame_K_formula) (hM : valuation_multiplicative_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1)
    (f : F) : P.upper_tail_sup (-(Φ.K P)) f ↔ f / Φ.D z ∈ P.R := by
  have hDz := Φ.frame_derivative_nonzero_at_root_reduced_basis_valuation hC hE hO P hz
  rw [hK k F Φ P z hz, neg_neg, hR k F P]
  by_cases hf : f = 0
  · simp [hf, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  · rw [P.iff_le_valuation hf, P.iff_le_valuation (div_ne_zero hf hDz), P.valuation_div_subtracts hM hf hDz]
    omega

private theorem kaehler_differential_restrict_scalars_eq (hE : exists_derivation_unit_value) (hO : derivation_scaling_by_unit_value) (hK : frame_K_formula) (hX : derivation_coefficient_formula_reduced_basis_valuation)
    (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) (Φ : Frame k F) :
    (kaehler_submodule k F).map (Φ.D.liftKaehlerDifferential.restrictScalars k) = bounded_element_submodule k Φ.K := by
  unfold kaehler_submodule bounded_element_submodule
  rw [Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨ω, hω, rfl⟩ P
    have hz := P.valuation_uniformizer_val hP
    rw [valuation_condition_via_frame_differential hE hO hK hM hC hR Φ P hz]
    exact (valuation_ring_equiv_truncation hE hO hX hC hR Φ P hz ω).mp (hω P)
  · intro hf
    refine ⟨f • KaehlerDifferential.D k F Φ.x, fun P => ?_, ?_⟩
    · have hz := P.valuation_uniformizer_val hP
      rw [valuation_ring_equiv_truncation hE hO hX hC hR Φ P hz, lift_kaehler_differential_squeeze_lemma, Φ.hD, mul_one,
        ← valuation_condition_via_frame_differential hE hO hK hM hC hR Φ P hz]
      exact hf P
    · rw [lift_kaehler_differential_squeeze_lemma, Φ.hD, mul_one]

theorem main_result_55 : conj_prop_g := by
  intro hE hO hK _ _ hX hM _ hC hR hP k F _ _ _ _ Φ
  rw [← kaehler_differential_restrict_scalars_eq hE hO hK hX hM hC hR hP Φ]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (Φ.D.liftKaehlerDifferential.restrictScalars k)
    (lift_kaehler_differential_injective hO Φ) (kaehler_submodule k F)))

end bounded_height_framework.reduced_basis_valuation
