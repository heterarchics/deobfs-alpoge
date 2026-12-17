module
public import Proofs.derivation_valuation_norm_criterion

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem valuation_lt_one_of_inverse_not_in_subring_gaussian_theta_transformations_3 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h


private theorem maximal_dvr_unique.maximal_dvr_is_unique {F' : Type} [Field F']
    {A W : ValuationSubring F'} [IsDiscreteValuationRing A] (h : A ≤ W) (hW : W ≠ ⊤) :
    W = A := by
  by_contra kernel_nonzero
  obtain ⟨x, hxW, hxA⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h (Ne.symm kernel_nonzero))
  apply hW
  rw [eq_top_iff]
  intro y _
  by_cases hyA : y ∈ A
  · exact h hyA
  have hx0 : x ≠ 0 := fun e => hxA (e ▸ A.zero_mem)
  have hy0 : y ≠ 0 := fun e => hyA (e ▸ A.zero_mem)
  have ha : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
  have hb : y⁻¹ ∈ A := (A.mem_or_inv_mem y).resolve_left hyA
  have hamax : (⟨x⁻¹, ha⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, ratio_le_sum_cross⟩ := isUnit_iff_exists_inv.1 hu
    apply hxA
    have hv' : x⁻¹ * (v : F') = 1 := congrArg Subtype.val ratio_le_sum_cross
    have : x = v := by
      field_simp at hv'
      exact hv'.symm
    rw [this]
    exact v.2
  have corollary_Q : (⟨y⁻¹, hb⟩ : A) ≠ 0 := fun e => inv_ne_zero hy0 (congrArg Subtype.val e)
  have delta_bound_hypothesis : (⟨x⁻¹, ha⟩ : A) ∈ (Ideal.span {(⟨y⁻¹, hb⟩ : A)}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hPb, hP⟩
    have hP0 : P ≠ ⊥ := fun e => corollary_Q (by
      have := hPb (Ideal.mem_span_singleton_self _)
      rwa [e, Ideal.mem_bot] at this)
    rw [IsLocalRing.eq_maximalIdeal (hP.isMaximal hP0)]
    exact hamax
  obtain ⟨n, hn⟩ := delta_bound_hypothesis
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  have hc' : (c : F') * y⁻¹ = x⁻¹ ^ n := congrArg Subtype.val hc
  have hy : y = c * x ^ n := by
    rw [inv_pow] at hc'
    field_simp at hc'
    linear_combination (exp := 1) -hc'
  rw [hy]
  exact W.mul_mem _ _ (h c.2) (W.pow_mem hxW n)


private theorem valuation_lt_one_inv_not_in_subring (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : O.valuation x < 1) : x⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le]
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).2 h

open Polynomial IntermediateField in
private theorem norm_in_subring_and_inverse_condition (F M : IntermediateField L' K)
    (O : ValuationSubring K) (adjoin_le_sup : F ≤ M) [FiniteDimensional F (extendScalars adjoin_le_sup)]
    (z : extendScalars adjoin_le_sup) (hI : ∀ i, ((minpoly F z).coeff i : K) ∈ O) (hz : (z : K) ∈ O) :
    ((Algebra.norm F z : F) : K) ∈ O ∧
      ((z : K)⁻¹ ∉ O → ((Algebra.norm F z : F) : K)⁻¹ ∉ O) := by
  have hint : IsIntegral F z := .of_finite F z
  set g := minpoly F z with g_def_2
  have hN : Algebra.norm F z = ((-1) ^ g.natDegree * g.coeff 0) ^
      Module.finrank F⟮z⟯ (extendScalars adjoin_le_sup) := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hint,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen,
      minpoly_gen, adjoin.powerBasis_dim]
  set k := Module.finrank F⟮z⟯ (extendScalars adjoin_le_sup) with k_def
  have hcoe : ((Algebra.norm F z : F) : K) = ((-1) ^ g.natDegree * (g.coeff 0 : K)) ^ k := by
    rw [hN]
    push_cast
    rfl
  have hm1 : (-1 : K) ^ g.natDegree ∈ O := pow_mem (neg_mem (one_mem O)) _
  refine ⟨?_, fun hz' => ?_⟩
  · rw [hcoe]
    exact pow_mem (O.mul_mem _ _ hm1 (hI 0)) k
  have norm_nonneg_z : (z : K) ≠ 0 := fun h => hz' (by rw [h, inv_zero]; exact O.zero_mem)
  have h_val_bound_5 := valuation_lt_one_of_inverse_not_in_subring_gaussian_theta_transformations_3 O norm_nonneg_z hz'
  have hg : aeval (z : K) g = 0 := by
    have h2 := congrArg (IntermediateField.val (extendScalars adjoin_le_sup)) (minpoly.aeval F z)
    rwa [← Polynomial.aeval_algHom_apply, map_zero] at h2
  have hq : aeval (z : K) g.divX ∈ O := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (by rw [coeff_divX]; exact hI (i + 1)) (pow_mem hz i)
  have hg0 : (g.coeff 0 : K) = -(aeval (z : K) g.divX * z) := by
    have h3 := congrArg (aeval (z : K)) (divX_mul_X_add g)
    rw [map_add, map_mul, aeval_X, aeval_C, hg] at h3
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h3
  have cons_le_sum_pairs : O.valuation (g.coeff 0 : K) < 1 := by
    rw [hg0, Valuation.map_neg, map_mul]
    calc _ ≤ 1 * O.valuation (z : K) := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
      _ < 1 := by rwa [one_mul]
  have hk : k ≠ 0 := Module.finrank_pos.ne'
  have h_z_ne_zero_2 : z ≠ 0 := fun h => norm_nonneg_z (by rw [h]; rfl)
  have : Module.Free F (extendScalars adjoin_le_sup) := Module.Free.of_divisionRing _ _
  have valuation_bound_submodule : ((Algebra.norm F z : F) : K) ≠ 0 := fun h =>
    (Algebra.norm_ne_zero_iff.2 h_z_ne_zero_2) (Subtype.val_injective (h.trans rfl))
  refine valuation_lt_one_inv_not_in_subring O valuation_bound_submodule ?_
  rw [hcoe, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  exact pow_lt_one₀ zero_le cons_le_sum_pairs hk


open IntermediateField in
private theorem minpoly_coeff_in_subring_henselian (hU : valuation_uniqueness_over_algebraic_extension)
    (F M : IntermediateField L' K) (O : ValuationSubring K) (adjoin_le_sup : F ≤ M)
    [IsDiscreteValuationRing (O.comap (algebraMap F K))]
    (henselian_ring : HenselianLocalRing (O.comap (algebraMap F K)))
    [FiniteDimensional F (extendScalars adjoin_le_sup)] (z : extendScalars adjoin_le_sup) (hz : (z : K) ∈ O)
    (i : ℕ) :
    ((minpoly F z).coeff i : K) ∈ O := by
  set A := O.comap (algebraMap F K) with ha_def_2
  let : Algebra A (extendScalars adjoin_le_sup) :=
    ((algebraMap F (extendScalars adjoin_le_sup)).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F (extendScalars adjoin_le_sup) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set W₁ := O.comap (algebraMap (extendScalars adjoin_le_sup) K) with hW₁
  have h_comap_eq : W₁.comap (algebraMap F (extendScalars adjoin_le_sup)) = A := by
    ext x
    rfl
  have hzi : IsIntegral A z := by
    by_contra hni
    have destructured_hyp : IsIntegrallyClosedIn (integralClosure A (extendScalars adjoin_le_sup)).toSubring
        (extendScalars adjoin_le_sup) :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure A (extendScalars adjoin_le_sup)) _)
    obtain ⟨V, h_vars_subset, hzV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure A (extendScalars adjoin_le_sup)).toSubring) (x := z) hni
    have mem_v_all : A ≤ V.comap (algebraMap F (extendScalars adjoin_le_sup)) := fun a ha =>
      h_vars_subset (isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))
    have h_le_top : V.comap (algebraMap F (extendScalars adjoin_le_sup)) ≠ ⊤ := by
      intro htop
      apply hzV
      have h_height_bound_34 : ∀ x : F, algebraMap F (extendScalars adjoin_le_sup) x ∈ V := fun x => by
        have : x ∈ V.comap (algebraMap F (extendScalars adjoin_le_sup)) := htop ▸ trivial
        exact this
      let φ : F →+* V := (algebraMap F (extendScalars adjoin_le_sup)).codRestrict V.toSubring h_height_bound_34
      have hint : IsIntegral F z := .of_finite F z
      have h_is_integral_13 : IsIntegral V z := by
        refine ⟨(minpoly F z).map φ, (minpoly.monic hint).map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        exact minpoly.aeval F z
      obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)
        (K := extendScalars adjoin_le_sup)).1 h_is_integral_13
      rw [← hy]
      exact y.2
    have dvr_unique := maximal_dvr_unique.maximal_dvr_is_unique mem_v_all h_le_top
    have halg : Algebra.IsAlgebraic F (extendScalars adjoin_le_sup) := Algebra.IsAlgebraic.of_finite _ _
    have h_henselian_ring_2 : HenselianLocalRing (W₁.comap (algebraMap F (extendScalars adjoin_le_sup))) := by
      rw [h_comap_eq]
      exact henselian_ring
    have hWV := hU F (extendScalars adjoin_le_sup) halg W₁ V h_henselian_ring_2 (h_comap_eq.trans dvr_unique.symm)
    apply hzV
    rw [← hWV]
    exact hz
  have exists_orthogonal_nilpotent_element := minpoly.isIntegrallyClosed_eq_field_fractions' F hzi
  rw [exists_orthogonal_nilpotent_element, Polynomial.coeff_map]
  exact ((minpoly A z).coeff i).2


theorem valuation_uniqueness_implies_norm_membership : main_step_one := by
  unfold main_step_one norm_membership_criterion
  intro hU L' K _ _ _ F M O adjoin_le_sup h_discrete_val_ring henselian_ring hfd z
  have hI : ∀ w : IntermediateField.extendScalars adjoin_le_sup, (w : K) ∈ O →
      ∀ i, ((minpoly F w).coeff i : K) ∈ O := fun w hw i =>
    minpoly_coeff_in_subring_henselian hU F M O adjoin_le_sup henselian_ring w hw i
  constructor
  · intro hz
    exact (norm_in_subring_and_inverse_condition F M O adjoin_le_sup z (hI z hz) hz).1
  · intro hN
    by_contra hz
    have norm_nonneg_z : z ≠ 0 := fun e => hz (by rw [e]; exact O.zero_mem)
    have hw : ((z⁻¹ : IntermediateField.extendScalars adjoin_le_sup) : K) ∈ O := by
      rw [IntermediateField.coe_inv]
      exact (O.mem_or_inv_mem _).resolve_left hz
    have hw' : ((z⁻¹ : IntermediateField.extendScalars adjoin_le_sup) : K)⁻¹ ∉ O := by
      rw [IntermediateField.coe_inv, inv_inv]
      exact hz
    have h2 := (norm_in_subring_and_inverse_condition F M O adjoin_le_sup z⁻¹ (hI _ hw) hw).2 hw'
    apply h2
    have h_norm_inv_eq_one : Algebra.norm F z⁻¹ = (Algebra.norm F z)⁻¹ := by
      have : Algebra.norm F z⁻¹ * Algebra.norm F z = 1 := by
        rw [← map_mul, inv_mul_cancel₀ norm_nonneg_z, map_one]
      exact eq_inv_of_mul_eq_one_left this
    rw [h_norm_inv_eq_one, IntermediateField.coe_inv, inv_inv]
    exact hN


end bounded_height_framework_2.gaussian_theta_transformations
