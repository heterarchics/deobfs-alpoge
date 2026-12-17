module
public import Proofs.torsion_bound_weierstrass
public import Proofs.height_valuation_bounds_2

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open diophantine_approximation_height_bounds IsDedekindDomain NumberField
open scoped NNReal

private lemma height_one_spectrum_positive_j_invariant_torsion_3 {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (w' : HeightOneSpectrum (𝓞 M')) :
    0 < ramification_index_of_height_one (F := M) w' :=
  w'.asIdeal.ramificationIdx_pos (𝓞 M)

theorem valuation_from_height_embedding {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (κ' : M' →+* ℂ) (w : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (hw : lies_over_height_one w' w) :
    ∃ v' : Valuation κ'.fieldRange ℝ≥0,
      valuation_from_height_spectrum (κ'.comp (algebraMap M M')) w κ'.fieldRange
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' ∧
      ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
        (2 : ℝ≥0) ^ (-(valuation_log_at w' y : ℝ) / ramification_index_of_height_one (F := M) w') := by
  have he : 0 < ramification_index_of_height_one (F := M) w' := height_one_spectrum_positive_j_invariant_torsion_3 w'
  set e := ramification_index_of_height_one (F := M) w' with e_def
  have hr : (1 : ℝ≥0) < 2 ^ ((e : ℝ)⁻¹) :=
    NNReal.one_lt_rpow (by norm_num) (by positivity)
  let v₀ : Valuation M' ℝ≥0 := (w'.valuation M').map
    (WithZeroMulInt.toNNReal (zero_lt_one.trans hr).ne')
    (WithZeroMulInt.toNNReal_strictMono hr).monotone
  let v' : Valuation κ'.fieldRange ℝ≥0 :=
    v₀.comap (κ'.rangeRestrictFieldEquiv.symm : κ'.fieldRange →+* M')
  have key : ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
      (2 : ℝ≥0) ^ (-(valuation_log_at w' y : ℝ) / e) := by
    intro y hy
    have hsymm : κ'.rangeRestrictFieldEquiv.symm ⟨κ' y, y, rfl⟩ = y := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    have fatou_component : w'.valuation M' y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    simp only [v', v₀, Valuation.comap_apply, RingHom.coe_coe, hsymm, Valuation.map_apply]
    rw [WithZeroMulInt.toNNReal_neg_apply _ fatou_component, WithZero.toAdd_unzero_eq_log fatou_component,
      ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    simp only [valuation_log_at, Int.cast_neg, neg_neg]
    field_simp
  refine ⟨v', fun x hx => ?_, key⟩
  have hx' : algebraMap M M' x ≠ 0 := (map_ne_zero _).2 hx
  change v' ⟨κ' (algebraMap M M' x), algebraMap M M' x, rfl⟩ = _
  rw [key _ hx', valuation_compatibility_algebra_map hw, ← e_def, ← NNReal.rpow_intCast]
  congr 1
  push_cast
  field_simp

theorem height_multiplicativity_j_invariant_torsion {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Field M'] [NumberField M'] [Algebra L M] [Algebra M M'] [Algebra L M'] [IsScalarTower L M M']
    (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M)) (w' : HeightOneSpectrum (𝓞 M'))
    (h₁ : lies_over_height_one w' w'') (h₂ : lies_over_height_one w'' w) :
    ramification_index_of_height_one (F := L) w' = ramification_index_of_height_one (F := M) w' * ramification_index_of_height_one (F := L) w'' := by
  have : w'.asIdeal.LiesOver w''.asIdeal := ⟨h₁.symm⟩
  rw [ramification_index_of_height_one, ramification_index_of_height_one, ramification_index_of_height_one, mul_comm]
  exact Ideal.ramificationIdx_tower (R := 𝓞 L) w''.asIdeal w'.asIdeal

end valuation_height_bounds_4.entropy_structure
