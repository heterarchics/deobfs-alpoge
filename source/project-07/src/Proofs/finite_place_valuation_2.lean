module
public import Proofs.log_height_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField IsDedekindDomain Real

private theorem finite_place_valuation_formula {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-valuation_log_at v x) := by
  have complex_sign_to_zmod2 : v.valuation F x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', valuation_log_at, neg_neg,
    WithZeroMulInt.toNNReal_neg_apply _ complex_sign_to_zmod2]
  push_cast
  congr 1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, WithZero.exp k = v.valuation F x := ⟨_, WithZero.exp_log complex_sign_to_zmod2⟩
  revert complex_sign_to_zmod2
  rw [← hk]
  intro complex_sign_to_zmod2
  rfl

theorem finite_place_log_formula_holds : finite_place_log_formula_height_valuation_decomposition := by
  intro F _ _ v x hx
  have hN : 0 ≤ local_height_weight v := by
    unfold local_height_weight
    exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
  rw [finite_place_valuation_formula v hx, Real.posLog, Real.log_zpow, max_mul_of_nonneg _ _ hN,
    zero_mul]
  push_cast
  rfl

end bounded_height_framework.height_valuation_decomposition
