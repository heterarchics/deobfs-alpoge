module
public import Proofs.bounded_coefficient_polynomial
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Height

private lemma valuation_times_log_norm_eq_log_plus {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x : L} (hx : x ≠ 0) (h : 0 ≤ local_deficiency w x) :
    (local_deficiency w x : ℝ) * log (Ideal.absNorm w.asIdeal) = log⁺ (FinitePlace.mk w x⁻¹) := by
  have boolean_component_weight : w.valuation L x⁻¹ ≠ 0 := by simp [hx]
  have hN : (1 : ℝ) < Ideal.absNorm w.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  have key : (FinitePlace.mk w x⁻¹ : ℝ) = (Ideal.absNorm w.asIdeal : ℝ) ^ local_deficiency w x := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight]
    have : (WithZero.unzero boolean_component_weight).toAdd = local_deficiency w x := by
      have h1 : w.valuation L x⁻¹ = WithZero.exp (local_deficiency w x) := by
        have hx' : w.valuation L x ≠ 0 := by simpa using hx
        rw [local_deficiency, map_inv₀, WithZero.exp_neg, WithZero.exp_log hx']
      have e : ((WithZero.unzero boolean_component_weight : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
          ((Multiplicative.ofAdd (local_deficiency w x) : Multiplicative ℤ) :
            WithZero (Multiplicative ℤ)) := by
        rw [WithZero.coe_unzero, h1]
        rfl
      rw [WithZero.coe_inj] at e
      rw [e]
      rfl
    rw [this]
    exact NNReal.coe_zpow _ _
  rw [key, Real.posLog, Real.log_zpow]
  have : 0 ≤ (local_deficiency w x : ℝ) * log (Ideal.absNorm w.asIdeal) :=
    mul_nonneg (by exact_mod_cast h) (log_nonneg hN.le)
  rw [max_eq_right this]

private lemma sum_max_valuation_bounded_by_height {L : Type} [Field L] [NumberField L] {x : L} (hx : x ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    ∑ w ∈ S, (max (local_deficiency w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤ logHeight₁ x := by
  have log_height_bound : ∀ w ∈ S, (max (local_deficiency w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      log⁺ (FinitePlace.mk w x⁻¹) := by
    intro w _
    rcases le_total 0 (local_deficiency w x) with h | h
    · rw [max_eq_left (by exact_mod_cast h), valuation_times_log_norm_eq_log_plus w hx h]
    · rw [max_eq_right (by exact_mod_cast h), zero_mul]
      exact Real.posLog_nonneg
  refine (Finset.sum_le_sum log_height_bound).trans ?_
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v x⁻¹) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg
  refine le_add_of_nonneg_of_le hinf ?_
  have hfin : (Function.support fun v : FinitePlace L => log⁺ (v x⁻¹)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)).subset ?_
    intro v boolean_component_weight
    simp only [Function.mem_support, Function.mem_mulSupport] at boolean_component_weight ⊢
    intro h1
    exact boolean_component_weight (by rw [h1]; simp)
  classical
  let T : Finset (FinitePlace L) := S.image FinitePlace.mk ∪ hfin.toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := T)
    (by intro v boolean_component_weight; exact Finset.mem_union_right _ (hfin.mem_toFinset.mpr boolean_component_weight))]
  have hinj : Set.InjOn (FinitePlace.mk (K := L)) S := fun a _ b _ h => FinitePlace.mk_eq_iff.mp h
  calc ∑ w ∈ S, log⁺ (FinitePlace.mk w x⁻¹)
      = ∑ v ∈ S.image FinitePlace.mk, log⁺ (v x⁻¹) :=
        (Finset.sum_image (f := fun v : FinitePlace L => log⁺ (v x⁻¹)) hinj).symm
    _ ≤ ∑ v ∈ T, log⁺ (v x⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ => Real.posLog_nonneg

@[expose] public section

theorem height_sum_inequality_instance_valuation_height_bounds_5 : height_sum_inequality_valuation_height_bounds_5 :=
  fun _ _ _ _ S hx => sum_max_valuation_bounded_by_height hx S

end

end valuation_height_bounds_4
