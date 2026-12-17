module
public import Proofs.hensel_embedding_extension

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open valuation_height_bounds_3.heights_valuations_kahler

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private lemma constant_coeff_valuation_lt_one (s : PowerSeries k) :
    Valued.v ((s : LaurentSeries k) - HahnSeries.C (PowerSeries.constantCoeff s)) < 1 := by
  have h : Valued.v ((s - PowerSeries.C (PowerSeries.constantCoeff s) : PowerSeries k) :
      LaurentSeries k) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    obtain rfl : n = 0 := by omega
    simp
  rw [PowerSeries.coe_sub, PowerSeries.coe_C] at h
  exact h.trans_lt (by simp)

private def valuation_comap_embedding (ψ : E →ₐ[k] LaurentSeries k) :
    Valuation E (WithZero (Multiplicative ℤ)) :=
  Valued.v.comap (ψ : E →+* LaurentSeries k)

private lemma valuation_comap_evaluates (ψ : E →ₐ[k] LaurentSeries k) (x : E) :
    valuation_comap_embedding ψ x = Valued.v (ψ x) :=
  rfl

private lemma valuation_comap_base_field_bound (ψ : E →ₐ[k] LaurentSeries k) (c : k) :
    valuation_comap_embedding ψ (algebraMap k E c) ≤ 1 := by
  rw [valuation_comap_evaluates, ψ.commutes, LaurentSeries.algebraMap_apply, ← PowerSeries.coe_C]
  exact (LaurentSeries.val_le_one_iff_eq_coe k _).2 ⟨_, rfl⟩

private lemma alg_hom_to_laurent_val_lt_one_after_sub_const (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    {s : PowerSeries k} (hs : ψ x = s) :
    valuation_comap_embedding ψ (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1 := by
  rw [valuation_comap_evaluates, map_sub, ψ.commutes, hs, LaurentSeries.algebraMap_apply]
  exact constant_coeff_valuation_lt_one s

private lemma alg_hom_to_laurent_val_le_one_on_integral (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsIntegral k x) : valuation_comap_embedding ψ x ≤ 1 := by
  set w := valuation_comap_embedding ψ
  let f : k →+* w.integer :=
    (algebraMap k E).codRestrict w.integer (valuation_comap_base_field_bound ψ)
  obtain ⟨p, hp, hpx⟩ := hx
  refine (Valuation.integer.integers w).isIntegral_iff_v_le_one.1 ⟨p.map f, hp.map f, ?_⟩
  rwa [Polynomial.eval₂_map]

private lemma alg_hom_to_laurent_algebraic_implies_in_base (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k E c = x := by
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ x)).1
    (alg_hom_to_laurent_val_le_one_on_integral ψ hx.isIntegral)
  set z := x - algebraMap k E (PowerSeries.constantCoeff s)
  have hz : valuation_comap_embedding ψ z < 1 := alg_hom_to_laurent_val_lt_one_after_sub_const ψ hs.symm
  refine ⟨PowerSeries.constantCoeff s, ?_⟩
  by_contra kernel_nonzero
  have norm_nonneg_z : z ≠ 0 := sub_ne_zero.2 (Ne.symm kernel_nonzero)
  have hinv : valuation_comap_embedding ψ z⁻¹ ≤ 1 :=
    alg_hom_to_laurent_val_le_one_on_integral ψ
      (hx.sub (isAlgebraic_algebraMap (PowerSeries.constantCoeff s))).inv.isIntegral
  exact (((valuation_comap_embedding ψ).val_lt_one_iff norm_nonneg_z).1 hz).not_ge hinv

theorem valuation_continuity_main_result : valuation_continuity_property := by
  intro k E _ _ _ ψ
  have hO := Valuation.isEquiv_valuation_valuationSubring (valuation_comap_embedding ψ)
  refine ⟨fun x hx => alg_hom_to_laurent_algebraic_implies_in_base ψ hx,
    (valuation_comap_embedding ψ).valuationSubring,
    ⟨valuation_comap_base_field_bound ψ, fun y hy => ?_⟩,
    fun x s hs => hO.lt_one_iff_lt_one.1 (alg_hom_to_laurent_val_lt_one_after_sub_const ψ hs)⟩
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ y)).1 hy
  exact ⟨_, hO.lt_one_iff_lt_one.1 (alg_hom_to_laurent_val_lt_one_after_sub_const ψ hs.symm)⟩

end valuation_height_bounds_3.quadratic_field_height_bounds
