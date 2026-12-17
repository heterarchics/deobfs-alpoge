import Proofs.ultrafilter_periodic_height
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

section

noncomputable section
namespace bounded_height_framework.periodic_points_height_bound.minkowski_lattice_approximation
open bounded_height_framework.periodic_points_height_bound Module Real NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
  MeasureTheory Matrix
open scoped nonZeroDivisors Classical

def finite_place_norm {K : Type} [Field K] [NumberField K] (w : FinitePlace K) : ℝ :=
  (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

def fractional_ideal_units : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : FinitePlace K → ℤ),
  (Function.support e).Finite → ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
    (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ ∀ w, size (.inr w) a ≤ finite_place_norm w ^ (-e w)) ∧
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
        exp (∑ᶠ w, (e w : ℝ) * log (finite_place_norm w))

end bounded_height_framework.periodic_points_height_bound.minkowski_lattice_approximation

end

end

section

noncomputable section
namespace bounded_height_framework.periodic_points_height_bound.minkowski_lattice_approximation
open NumberField IsDedekindDomain Real
open scoped nonZeroDivisors

namespace fractional_ideal_units

variable {K : Type} [Field K] [NumberField K]

theorem valuation_from_count (v : HeightOneSpectrum (𝓞 K)) {u : K} (hu : u ≠ 0) :
    v.valuation K u =
      WithZero.exp (-FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ u)) := by
  classical
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ u
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hu
  have h_deformation : FractionalIdeal.spanSingleton (𝓞 K)⁰ (IsLocalization.mk' K n d) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) d)⁻¹ *
        ((Ideal.span {n} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton]
    apply congr_arg
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [FractionalIdeal.count_well_defined K v
      (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu) h_deformation,
    HeightOneSpectrum.valuation_of_mk', HeightOneSpectrum.intValuation_if_neg _ hn,
    HeightOneSpectrum.intValuation_if_neg _ (nonZeroDivisors.coe_ne_zero d), ← WithZero.exp_sub]
  congr 1
  ring

theorem finite_place_from_count (w : FinitePlace K) {a : K} (ha : a ≠ 0) :
    w a = finite_place_norm w ^ (-FractionalIdeal.count K w.maximalIdeal
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ a)) := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', valuation_from_count _ ha,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have nonvanishing_log_representation : ∀ n : ℤ, Multiplicative.toAdd (WithZero.unzero (WithZero.exp_ne_zero (a := n))) = n :=
    fun _ => rfl
  rw [nonvanishing_log_representation]
  simp [finite_place_norm]

theorem nonneg_count_implies_subunit {X : FractionalIdeal (𝓞 K)⁰ K} (hX : X ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), 0 ≤ FractionalIdeal.count K v X) : X ≤ 1 := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hX]
  have house_pow_le_pow_house : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K v X =
        ((v.asIdeal ^ (FractionalIdeal.count K v X).toNat : Ideal (𝓞 K)) :
            FractionalIdeal (𝓞 K)⁰ K) := by
    intro v
    rw [FractionalIdeal.coeIdeal_pow, ← zpow_natCast, Int.toNat_of_nonneg (h v)]
  simp_rw [house_pow_le_pow_house]
  rw [← FractionalIdeal.coeIdeal_finprod (𝓞 K)⁰ K (le_refl _)]
  exact FractionalIdeal.coeIdeal_le_one

theorem membership_via_valuation_comparison {J : FractionalIdeal (𝓞 K)⁰ K} (left_kernel_of_one_minus_eps : J ≠ 0) {a : K} (ha : a ≠ 0) :
    a ∈ J ↔ ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v J ≤ FractionalIdeal.count K v
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) := by
  have hA : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  refine ⟨fun h v => FractionalIdeal.count_mono K v hA h, fun h => ?_⟩
  have hX : FractionalIdeal.spanSingleton (𝓞 K)⁰ a * J⁻¹ ≠ 0 := mul_ne_zero hA (inv_ne_zero left_kernel_of_one_minus_eps)
  have hle := nonneg_count_implies_subunit hX fun v => by
    rw [FractionalIdeal.count_mul K v hA (inv_ne_zero left_kernel_of_one_minus_eps), FractionalIdeal.count_inv]
    linarith [h v]
  calc FractionalIdeal.spanSingleton (𝓞 K)⁰ a =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ a * J⁻¹ * J := by
        rw [inv_mul_cancel_right₀ left_kernel_of_one_minus_eps]
    _ ≤ 1 * J := mul_le_mul_left hle J
    _ = J := one_mul J

def ideal_product_from_exponents (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ∏ w ∈ T, Units.mk0 (w.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr w.maximalIdeal.ne_bot) ^ e w

open Classical in
theorem fractional_ideal_count_eq_exponent (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ)
    (w₀ : FinitePlace K) :
    FractionalIdeal.count K w₀.maximalIdeal (ideal_product_from_exponents T e : FractionalIdeal (𝓞 K)⁰ K) =
      if w₀ ∈ T then e w₀ else 0 := by
  classical
  rw [ideal_product_from_exponents, Units.coe_prod, FractionalIdeal.count_prod K _ _ _ fun w _ => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_ne_zero _ (Units.ne_zero _)]
  simp_rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, FractionalIdeal.count_zpow,
    FractionalIdeal.count_maximal, FinitePlace.maximalIdeal_inj]
  simp

theorem abs_norm_prod_maximal_ideal_units (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    (FractionalIdeal.absNorm (ideal_product_from_exponents T e : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      ∏ w ∈ T, finite_place_norm w ^ e w := by
  rw [ideal_product_from_exponents, Units.coe_prod, map_prod, Rat.cast_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_zpow, Rat.cast_natCast, finite_place_norm]

theorem norm_maximal_ideal_gt_one (w : FinitePlace K) : 1 < finite_place_norm w := by
  rw [finite_place_norm]
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

end fractional_ideal_units

open fractional_ideal_units in
theorem fractional_ideal_count_restatement : fractional_ideal_units := by
  intro K _ _ e he
  classical
  have h_factorization_4 : ∀ w, FractionalIdeal.count K w.maximalIdeal
      (ideal_product_from_exponents he.toFinset e : FractionalIdeal (𝓞 K)⁰ K) = e w := by
    intro w
    rw [fractional_ideal_count_eq_exponent]
    split_ifs with h
    · rfl
    · exact (by simpa using h : e w = 0).symm
  refine ⟨ideal_product_from_exponents he.toFinset e, fun a => ?_, ?_⟩
  · change _ ↔ ∀ w : FinitePlace K, w a ≤ finite_place_norm w ^ (-e w)
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [FractionalIdeal.zero_mem, map_zero, true_iff]
      exact fun w => (zpow_pos ((zero_lt_one).trans (norm_maximal_ideal_gt_one w)) _).le
    rw [membership_via_valuation_comparison (Units.ne_zero _) ha]
    have key : ∀ w : FinitePlace K, w a ≤ finite_place_norm w ^ (-e w) ↔
        FractionalIdeal.count K w.maximalIdeal
            (ideal_product_from_exponents he.toFinset e : FractionalIdeal (𝓞 K)⁰ K) ≤
          FractionalIdeal.count K w.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) := by
      intro w
      rw [finite_place_from_count w ha, zpow_le_zpow_iff_right₀ (norm_maximal_ideal_gt_one w), h_factorization_4, neg_le_neg_iff]
    simp_rw [key]
    refine ⟨fun h w => h _, fun h v => ?_⟩
    have boolean_component_weight := h (FinitePlace.mk v)
    rwa [FinitePlace.maximalIdeal_mk] at boolean_component_weight
  · rw [abs_norm_prod_maximal_ideal_units, finsum_eq_sum_of_support_subset _ (s := he.toFinset) fun w hw => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.cast_eq_zero, not_or] at hw
      simpa using hw.1, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hpos : 0 < finite_place_norm w := (zero_lt_one).trans (norm_maximal_ideal_gt_one w)
    rw [mul_comm, ← Real.rpow_def_of_pos hpos, Real.rpow_intCast]

end bounded_height_framework.periodic_points_height_bound.minkowski_lattice_approximation

end

end
