module
public import Proofs.dual_height_implication

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.polynomial_evaluation_injectivity
open Dual Polynomial
open scoped NNReal

private lemma valuation_subring_unit_iff_val_one {K : Type*} [Field K] (w : Valuation K ℝ≥0)
    (a : w.valuationSubring) : IsUnit a ↔ w a = 1 := by
  have ha : w a ≤ 1 := a.2
  constructor
  · rintro ha'
    obtain ⟨b, hb⟩ := ha'.exists_right_inv
    have hK : (a : K) * (b : K) = 1 := by
      have := congrArg (fun x : w.valuationSubring => (x : K)) hb
      simpa using this
    have hb1 : w b ≤ 1 := b.2
    by_contra kernel_nonzero
    have hlt := mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne ha kernel_nonzero) hb1
    rw [← map_mul, hK, map_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    have kernel_nonzero : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    let b : w.valuationSubring := ⟨(a : K)⁻¹, by
      show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ kernel_nonzero])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

private lemma residue_zero_iff_val_lt_one_dual_hensel_bounded_subring {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ w a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    valuation_subring_unit_iff_val_one]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, ne_of_lt⟩

private lemma residue_nonzero_iff_val_eq_one {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a ≠ 0 ↔ w a = 1 := by
  rw [Ne, residue_zero_iff_val_lt_one_dual_hensel_bounded_subring]
  exact ⟨fun h => le_antisymm a.2 (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

private lemma monic_splits_over_alg_closed {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : q.Monic) : ∃ s : Multiset A, q = (s.map fun a => X - C a).prod := by
  classical
  set p := q.map (algebraMap A K) with hp
  have pm : p.Monic := hq.map _
  have hroots : ∀ α ∈ p.roots, ∃ a : A, algebraMap A K a = α := by
    intro α hα
    have hint : IsIntegral A α :=
      ⟨q, hq, by rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots pm.ne_zero).1 hα⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 hint
  let lift : K → A := fun α => if h : ∃ a : A, algebraMap A K a = α then h.choose else 0
  obtain ⟨sc_from_ack_two, hs⟩ : ∃ sc_from_ack_two : Multiset A, sc_from_ack_two.map (algebraMap A K) = p.roots := by
    refine ⟨p.roots.map lift, ?_⟩
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id p.roots]
    refine Multiset.map_congr rfl fun α hα => ?_
    simp only [Function.comp_apply, lift, dif_pos (hroots α hα), id]
    exact (hroots α hα).choose_spec
  refine ⟨sc_from_ack_two, Polynomial.map_injective (algebraMap A K) (fun a b h => Subtype.ext h) ?_⟩
  calc q.map (algebraMap A K) = (p.roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq pm IsAlgClosed.card_roots_eq_natDegree).symm
    _ = _ := by
        rw [← hs, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun a _ => ?_
        simp

private lemma lift_root_preserving_residue {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : IsUnit q.leadingCoeff) (e : A) (he : IsLocalRing.residue A (q.eval e) = 0) :
    ∃ z, q.eval z = 0 ∧ IsLocalRing.residue A z = IsLocalRing.residue A e := by
  obtain ⟨u, hu⟩ := hq
  have hm : (C ((u⁻¹ : Aˣ) : A) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  obtain ⟨s, hs⟩ := monic_splits_over_alg_closed A _ hm
  have key : ∀ x, (C ((u⁻¹ : Aˣ) : A) * q).eval x = (s.map fun a => x - a).prod := by
    intro x
    rw [hs, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have h0 : IsLocalRing.residue A ((s.map fun a => e - a).prod) = 0 := by
    rw [← key, eval_mul, eval_C, map_mul, he, mul_zero]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at h0
  obtain ⟨a, ha, hae⟩ := h0
  refine ⟨a, ?_, ?_⟩
  · have h := key a
    rw [eval_mul, eval_C, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)] at h
    exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
  · simp only [Function.comp_apply, map_sub] at hae
    exact (sub_eq_zero.1 hae).symm

variable {F Ω : Type} [Field F] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q Ω] {g : ℕ} {s : ultrametric_data}
  {v : Valuation F ℝ≥0} {w : Valuation Ω ℝ≥0} {ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring}
  {T : Fin g → F} {t : Fin g → Ω}

private structure compatible_valuation_data (s : ultrametric_data) (v : Valuation F ℝ≥0) (w : Valuation Ω ℝ≥0)
    (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring) (T : Fin g → F) (t : Fin g → Ω) :
    Prop where
  h_val_compat : ∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c
  w_alg_map_eq : ∀ c, w (algebraMap dual_algebraic_closure_Q Ω c) = s.v c
  valuation_bound_9 : ∀ i, v (T i) ≤ 1
  h_val_bound_2 : ∀ i, w (t i) ≤ 1
  res_const : ∀ c h h', ι ⟨algebraMap dual_algebraic_closure_Q F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap dual_algebraic_closure_Q Ω c, h'⟩
  residue_eq : ∀ i h h', ι ⟨T i, h⟩ = IsLocalRing.residue _ ⟨t i, h'⟩
  zero_iff : ∀ x, ι x = 0 ↔ v x < 1
  gauss_norm : kahler_metric_condition s.v v T

private lemma gen_sub_iterate (P : MvPolynomial (Fin g) dual_algebraic_closure_Q) (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, MvPolynomial.map s.v.valuationSubring.subtype P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, (Valuation.mem_valuationSubring_iff _ _).2 (hP d)⟩,
    ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

private lemma compatible_valuation_data.to_function_integral (D : compatible_valuation_data s v w ι T t) (P : MvPolynomial (Fin g) dual_algebraic_closure_Q)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨P', rfl⟩ := gen_sub_iterate P hP
  let φv : s.v.valuationSubring →+* v.valuationSubring := (algebraMap dual_algebraic_closure_Q F).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.h_val_compat]; exact hc
  let h_extension_prop : s.v.valuationSubring →+* w.valuationSubring := (algebraMap dual_algebraic_closure_Q Ω).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.w_alg_map_eq]; exact hc
  let lift_modular : Fin g → v.valuationSubring := fun i => ⟨T i, D.valuation_bound_9 i⟩
  let iterated_power_tower_bounded_height_finiteness : Fin g → w.valuationSubring := fun i => ⟨t i, D.h_val_bound_2 i⟩
  have eT : ((MvPolynomial.eval₂ φv lift_modular P' : v.valuationSubring) : F) =
      MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype φv lift_modular P'
  have cylinder_indicator : ((MvPolynomial.eval₂ h_extension_prop iterated_power_tower_bounded_height_finiteness P' : w.valuationSubring) : Ω) =
      MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype h_extension_prop iterated_power_tower_bounded_height_finiteness P'
  have ratio_le_sum_cross : MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ v.valuationSubring :=
    eT ▸ (MvPolynomial.eval₂ φv lift_modular P').2
  have hw : MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ w.valuationSubring :=
    cylinder_indicator ▸ (MvPolynomial.eval₂ h_extension_prop iterated_power_tower_bounded_height_finiteness P').2
  refine ⟨ratio_le_sum_cross, hw, ?_⟩
  have a1_2 : (⟨_, ratio_le_sum_cross⟩ : v.valuationSubring) = MvPolynomial.eval₂ φv lift_modular P' := Subtype.ext eT.symm
  have kw : (⟨_, hw⟩ : w.valuationSubring) = MvPolynomial.eval₂ h_extension_prop iterated_power_tower_bounded_height_finiteness P' := Subtype.ext cylinder_indicator.symm
  rw [a1_2, kw, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => D.res_const c.1 _ _
  · funext i
    exact D.residue_eq i _ _

private lemma compatible_valuation_data.mem_and_inv_mem_implies_reduction_nonzero (D : compatible_valuation_data s v w ι T t) (P : MvPolynomial (Fin g) dual_algebraic_closure_Q)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) (h1 : v (MvPolynomial.aeval T P) = 1) :
    w (MvPolynomial.aeval t P) = 1 ∧
      ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨h, h', e⟩ := D.to_function_integral P hP
  refine ⟨?_, h, h', e⟩
  have kernel_nonzero : ι ⟨_, h⟩ ≠ 0 := fun h0 => (ne_of_lt ((D.zero_iff _).1 h0)) h1
  rw [e] at kernel_nonzero
  exact (residue_nonzero_iff_val_eq_one w _).1 kernel_nonzero

private lemma loc_scale (hG : kahler_metric_condition s.v v T) (P : MvPolynomial (Fin g) dual_algebraic_closure_Q) (hP : P ≠ 0) :
    ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ (∀ d, s.v ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) = 1 := by
  classical
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image P.support (fun d => s.v (P.coeff d))
    (MvPolynomial.support_nonempty.2 hP)
  have hc : P.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : s.v (P.coeff d₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have co_intertwining : ∀ d, s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d) ≤ 1 := by
    intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hd : d ∈ P.support
    · rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 aeval_homogeneous_scalar_mul_polynomial_kernel_quotient), mul_one]
      exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, mul_zero]
      exact zero_le_one
  refine ⟨P.coeff d₀, hc, co_intertwining, ?_⟩
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d _ => co_intertwining d) ?_
  have h1 : (MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀ = 1 := by
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc]
  have hm : d₀ ∈ (MvPolynomial.C (P.coeff d₀)⁻¹ * P).support := by
    rw [MvPolynomial.mem_support_iff, h1]
    exact one_ne_zero
  calc (1 : ℝ≥0) = s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀) := by rw [h1, map_one]
    _ ≤ _ := Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d)) hm

private lemma coeff_bound_via_house (hG : kahler_metric_condition s.v v T) (P : MvPolynomial (Fin g) dual_algebraic_closure_Q) (hP : v (MvPolynomial.aeval T P) ≤ 1)
    (d) : s.v (P.coeff d) ≤ 1 := by
  classical
  by_cases hd : d ∈ P.support
  · rw [hG] at hP
    exact le_trans (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd) hP
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le_one

private lemma compatible_valuation_data.lift_fraction_ring (D : compatible_valuation_data s v w ι T t) (p q : MvPolynomial (Fin g) dual_algebraic_closure_Q) (hq : q ≠ 0) {x : F} {z : Ω}
    (hx : x * MvPolynomial.aeval T q = MvPolynomial.aeval T p) (hxv : v x ≤ 1)
    (hz : z * MvPolynomial.aeval t q = MvPolynomial.aeval t p) :
    w z ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨z, h'⟩ := by
  obtain ⟨c, -, integral_valued_implies_bounded_denominator, hv1⟩ := loc_scale D.gauss_norm q hq
  have hx1 : x * MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hx]
    ring
  have coordinate_satisfies_H : z * MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hz]
    ring
  have hp1 : ∀ d, s.v ((MvPolynomial.C c⁻¹ * p).coeff d) ≤ 1 :=
    coeff_bound_via_house D.gauss_norm _ (by rw [← hx1, map_mul, hv1, mul_one]; exact hxv)
  obtain ⟨hw1, hqv, hqw, eq⟩ := D.mem_and_inv_mem_implies_reduction_nonzero _ integral_valued_implies_bounded_denominator hv1
  obtain ⟨h_selector_def, h_submodule_pow_le, poly_range_in_domain⟩ := D.to_function_integral _ hp1
  have hzw : w z ≤ 1 := by
    have h := congrArg w coordinate_satisfies_H
    rw [map_mul, hw1, mul_one] at h
    rw [h]
    exact (Valuation.mem_valuationSubring_iff _ _).1 h_submodule_pow_le
  refine ⟨hzw, fun h h' => ?_⟩
  have ev : (⟨x, h⟩ : v.valuationSubring) * ⟨_, hqv⟩ = ⟨_, h_selector_def⟩ := Subtype.ext hx1
  have embed_torsion : (⟨z, h'⟩ : w.valuationSubring) * ⟨_, hqw⟩ = ⟨_, h_submodule_pow_le⟩ := Subtype.ext coordinate_satisfies_H
  have kernel_nonzero : IsLocalRing.residue _ (⟨_, hqw⟩ : w.valuationSubring) ≠ 0 := (residue_nonzero_iff_val_eq_one w _).2 hw1
  apply mul_right_cancel₀ kernel_nonzero
  calc ι ⟨x, h⟩ * IsLocalRing.residue _ ⟨_, hqw⟩ = ι (⟨x, h⟩ * ⟨_, hqv⟩) := by rw [map_mul ι, eq]
    _ = IsLocalRing.residue _ (⟨z, h'⟩ * ⟨_, hqw⟩) := by rw [ev, poly_range_in_domain, embed_torsion]
    _ = _ := map_mul _ _ _

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.polynomial_evaluation_injectivity

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual Polynomial polynomial_evaluation_injectivity
open scoped NNReal

public theorem implication_chain_4_as_public_theorem : implication_chain_with_localization := by
  intro _ h_taylor_eq cone_element_from_finset F _ _ s v g Ω _ _ _ w ι ⟨T, hch⟩ hw dual_alg_hom h_extra_69
  have hT : ∀ i, v (T i) ≤ 1 := hch.frame.mem
  have hind : AlgebraicIndependent dual_algebraic_closure_Q T := hch.frame.basis.1
  have hvw : valuation_extends_value_group s v := (cone_element_from_finset F s v).1 hch.place
  choose t' ht' using fun i => IsLocalRing.residue_surjective (ι ⟨T i, hT i⟩)
  let t : Fin g → Ω := fun i => (t' i : Ω)
  have D : compatible_valuation_data s v w ι T t :=
    { h_val_compat := hch.place.const
      w_alg_map_eq := hw.1
      valuation_bound_9 := hT
      h_val_bound_2 := fun i => (t' i).2
      res_const := h_extra_69
      residue_eq := fun i _ _ => (ht' i).symm
      zero_iff := dual_alg_hom
      gauss_norm := hch.gauss_norm }
  have alg_indep_2 : AlgebraicIndependent dual_algebraic_closure_Q t := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP0
    by_contra hP
    obtain ⟨c, -, co_intertwining, hv1⟩ := loc_scale D.gauss_norm P hP
    have h := (D.mem_and_inv_mem_implies_reduction_nonzero _ co_intertwining hv1).1
    rw [map_mul, MvPolynomial.aeval_C, hP0, mul_zero, map_zero] at h
    exact zero_ne_one h
  have injective_t := algebraicIndependent_iff_injective_aeval.1 hind
  have h_injective_22 := algebraicIndependent_iff_injective_aeval.1 alg_indep_2
  set K := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range T)
  let a₀ : K →ₐ[dual_algebraic_closure_Q] Ω :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin g) dual_algebraic_closure_Q)) h_injective_22).comp hind.reprField
  have hK : ∀ k : K, v (k : F) ≤ 1 →
      w (a₀ k) ≤ 1 ∧ ∀ h h', ι ⟨(k : F), h⟩ = IsLocalRing.residue _ ⟨a₀ k, h'⟩ := by
    intro k hk
    obtain ⟨p, q, hq, hf⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) dual_algebraic_closure_Q) (hind.reprField k)
    have zero_character_bounded_denominator : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have h_norm_ne_zero : (k : F) = MvPolynomial.aeval T p / MvPolynomial.aeval T q := by
      have hk' : k = hind.aevalEquivField (hind.reprField k) := (hind.aevalEquivField.apply_symm_apply k).symm
      rw [hk', AlgebraicIndependent.aevalEquivField_apply_coe, ← hf, map_div₀]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    have h_ae_ratio : a₀ k = MvPolynomial.aeval t p / MvPolynomial.aeval t q := by
      show IsFractionRing.liftAlgHom h_injective_22 (hind.reprField k) = _
      rw [← hf, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_apply]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    refine D.lift_fraction_ring p q zero_character_bounded_denominator ?_ hk ?_
    · rw [h_norm_ne_zero]
      exact div_mul_cancel₀ _ fun h => zero_character_bounded_denominator (injective_t (h.trans (map_zero _).symm))
    · rw [h_ae_ratio]
      exact div_mul_cancel₀ _ fun h => zero_character_bounded_denominator (h_injective_22 (h.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := hch.etale
  obtain ⟨h_decomp_2, hy_coeff, h_third_component_11, -⟩ := id hy
  have hqm : (minpoly K y).Monic := minpoly.monic h_decomp_2
  have inverse_in_a_prime : (minpoly K y).map (algebraMap K F) ∈ Polynomial.lifts (algebraMap v.valuationSubring F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (h_third_component_11 n)⟩, rfl⟩
  obtain ⟨bounding_function_computation_height_and_lattice_definitions, h_coeff_bounded, -, h_lift_cond⟩ := Polynomial.lifts_and_natDegree_eq_and_monic inverse_in_a_prime (hqm.map _)
  have h_place_attained : v y ≤ 1 := by
    have hint : IsIntegral v.valuationSubring y := ⟨bounding_function_computation_height_and_lattice_definitions, h_lift_cond, by
      rw [← Polynomial.eval_map, h_coeff_bounded, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
    obtain ⟨y_coord, hyA⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hyA]
    exact y_coord.2
  let x_var_high : v.valuationSubring := ⟨y, h_place_attained⟩
  have h_eval_zero_2 : bounding_function_computation_height_and_lattice_definitions.eval x_var_high = 0 := by
    apply Subtype.ext
    change algebraMap v.valuationSubring F (bounding_function_computation_height_and_lattice_definitions.eval x_var_high) = 0
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_coeff_bounded, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval K y
  have valuation_bound_13 : (minpoly K y).map (a₀ : K →+* Ω) ∈ Polynomial.lifts (algebraMap w.valuationSubring Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (h_third_component_11 n)).1⟩, rfl⟩
  obtain ⟨bounded_set_by_valuation, q_diagonal_mul_b, -, h_monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic valuation_bound_13 (hqm.map _)
  obtain ⟨e, he⟩ := IsLocalRing.residue_surjective (ι x_var_high)
  have h_deg : bounded_set_by_valuation.map (IsLocalRing.residue w.valuationSubring) = bounding_function_computation_height_and_lattice_definitions.map ι := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have h1 := congrArg (fun p => p.coeff n) q_diagonal_mul_b
    have h2 := congrArg (fun p => p.coeff n) h_coeff_bounded
    simp only [Polynomial.coeff_map] at h1 h2
    have e1 : bounded_set_by_valuation.coeff n = ⟨a₀ ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (h_third_component_11 n)).1⟩ := Subtype.ext h1
    have e2 : bounding_function_computation_height_and_lattice_definitions.coeff n = ⟨algebraMap K F ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (h_third_component_11 n)⟩ := Subtype.ext h2
    rw [e1, e2]
    exact ((hK _ (h_third_component_11 n)).2 _ _).symm
  have bounded_integral_power_and_root : IsLocalRing.residue _ (bounded_set_by_valuation.eval e) = 0 := by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_deg, he, Polynomial.eval_map, Polynomial.eval₂_hom, h_eval_zero_2,
      map_zero]
  obtain ⟨z, norm_nonneg_z, hzr⟩ :=
    lift_root_preserving_residue w.valuationSubring bounded_set_by_valuation (by rw [h_monic.leadingCoeff]; exact isUnit_one) e bounded_integral_power_and_root
  have minpoly_eval_zero_2 : (minpoly K y).eval₂ (a₀ : K →+* Ω) (z : Ω) = 0 := by
    rw [← Polynomial.eval_map, ← q_diagonal_mul_b, Polynomial.eval_map]
    change bounded_set_by_valuation.eval₂ (algebraMap w.valuationSubring Ω) (algebraMap w.valuationSubring Ω z) = 0
    rw [Polynomial.eval₂_hom, norm_nonneg_z, map_zero]
  letI : Algebra K Ω := (a₀ : K →+* Ω).toAlgebra
  let pb := IntermediateField.adjoin.powerBasis h_decomp_2
  have hgen : Polynomial.aeval (z : Ω) (minpoly K pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, Polynomial.aeval_def]
    exact minpoly_eval_zero_2
  let lift_upper_half_plane : F ≃ₐ[K] IntermediateField.adjoin K {y} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hy_coeff.symm)
  let bind1_commutes_with_map_commutation_under_algebra_map : F →ₐ[K] Ω := (pb.lift _ hgen).comp lift_upper_half_plane.toAlgHom
  have h_derivative_bound_2 : ∀ k : K, bind1_commutes_with_map_commutation_under_algebra_map (algebraMap K F k) = a₀ k := fun k => bind1_commutes_with_map_commutation_under_algebra_map.commutes k
  have hby : bind1_commutes_with_map_commutation_under_algebra_map y = z := by
    have h : lift_upper_half_plane y = pb.gen := by
      apply Subtype.ext
      simp [lift_upper_half_plane, pb]
    show pb.lift _ hgen (lift_upper_half_plane y) = z
    rw [h, PowerBasis.lift_gen]
  let a : F →ₐ[dual_algebraic_closure_Q] Ω :=
    { bind1_commutes_with_map_commutation_under_algebra_map.toRingHom with
      commutes' := fun c => by
        show bind1_commutes_with_map_commutation_under_algebra_map (algebraMap dual_algebraic_closure_Q F c) = algebraMap dual_algebraic_closure_Q Ω c
        rw [IsScalarTower.algebraMap_apply dual_algebraic_closure_Q K F c, h_derivative_bound_2]
        exact a₀.commutes c }
  have haK : ∀ k : K, a (algebraMap K F k) = a₀ k := h_derivative_bound_2
  have hay : a y = z := hby
  have mv_poly_bounded : ∀ x ∈ Subring.closure (insert y {x ∈ Set.range (algebraMap K F) | v x ≤ 1}),
      ∃ (a2_2 : v.valuationSubring) (scaled_card_term : w.valuationSubring), (a2_2 : F) = x ∧ (scaled_card_term : Ω) = a x ∧
        ι a2_2 = IsLocalRing.residue _ scaled_card_term := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hxy | ⟨⟨k, rfl⟩, hk⟩
      · rw [hxy]
        exact ⟨x_var_high, z, rfl, hay.symm, by rw [hzr, he]⟩
      · exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 hk⟩,
          ⟨a₀ k, (Valuation.mem_valuationSubring_iff _ _).2 (hK k hk).1⟩, rfl, (haK k).symm, (hK k hk).2 _ _⟩
    | zero => exact ⟨0, 0, by simp, by simp, by rw [map_zero, map_zero]⟩
    | one => exact ⟨1, 1, by simp, by simp, by rw [map_one, map_one]⟩
    | add x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ + v₂, w₁ + w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_add, map_add, e₁, e₂]⟩
    | neg x₁ _ h₁ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      exact ⟨-v₁, -w₁, by simp [hv₁], by simp [hw₁], by rw [map_neg, map_neg, e₁]⟩
    | mul x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ * v₂, w₁ * w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_mul, map_mul, e₁, e₂]⟩
  have hF : ∀ x, v x ≤ 1 → w (a x) ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩ := by
    intro x hx
    obtain ⟨p, hp, d, hd, moller_column_decomposition, hxd⟩ := h_taylor_eq K F v y hy x hx
    obtain ⟨option_elim_selector, power_sum_product_bound, h_selector_def, h_submodule_pow_le, poly_range_in_domain⟩ := mv_poly_bounded p hp
    obtain ⟨adjugate_times_eval, downward_map, h_forall_k_j, diagonal_neg_x, finset_product_norm_ratio⟩ := mv_poly_bounded d hd
    have kernel_nonzero : ι adjugate_times_eval ≠ 0 := fun h0 => (ne_of_lt ((dual_alg_hom _).1 h0)) (by rw [h_forall_k_j]; exact moller_column_decomposition)
    rw [finset_product_norm_ratio] at kernel_nonzero
    have h_wd_eq : w (downward_map : Ω) = 1 := (residue_nonzero_iff_val_eq_one w _).1 kernel_nonzero
    have hax : a x * (downward_map : Ω) = power_sum_product_bound := by rw [diagonal_neg_x, h_submodule_pow_le, ← map_mul, hxd]
    have hwx : w (a x) ≤ 1 := by
      have h := congrArg w hax
      rw [map_mul, h_wd_eq, mul_one] at h
      rw [h]
      exact power_sum_product_bound.2
    refine ⟨hwx, fun h h' => ?_⟩
    have ev : (⟨x, h⟩ : v.valuationSubring) * adjugate_times_eval = option_elim_selector := Subtype.ext (by simp [h_forall_k_j, h_selector_def, hxd])
    have embed_torsion : (⟨a x, h'⟩ : w.valuationSubring) * downward_map = power_sum_product_bound := Subtype.ext (by simp [hax])
    apply mul_right_cancel₀ kernel_nonzero
    calc ι ⟨x, h⟩ * IsLocalRing.residue _ downward_map = ι (⟨x, h⟩ * adjugate_times_eval) := by rw [map_mul ι, finset_product_norm_ratio]
      _ = IsLocalRing.residue _ (⟨a x, h'⟩ * downward_map) := by rw [ev, poly_range_in_domain, embed_torsion]
      _ = _ := map_mul _ _ _
  refine ⟨a, ?_, fun x h h' => (hF x h).2 h h'⟩
  refine Valuation.ext fun x => ?_
  change w (a x) = v x
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero, map_zero]
  obtain ⟨c, hc⟩ := hvw.2 x
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx0
  have hc0 : c ≠ 0 := fun h => hvx (by rw [hc, h, map_zero])
  have hcF : algebraMap dual_algebraic_closure_Q F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : s.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hu1 : v (x / algebraMap dual_algebraic_closure_Q F c) = 1 := by rw [map_div₀, hc, D.h_val_compat, div_self aeval_homogeneous_scalar_mul_polynomial_kernel_quotient]
  obtain ⟨hwu, hres⟩ := hF _ (le_of_eq hu1)
  have kernel_nonzero : ι ⟨x / algebraMap dual_algebraic_closure_Q F c, (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq hu1)⟩ ≠ 0 := fun h0 => (ne_of_lt ((dual_alg_hom _).1 h0)) hu1
  rw [hres _ hwu] at kernel_nonzero
  have residue_nonzero : w (a (x / algebraMap dual_algebraic_closure_Q F c)) = 1 := (residue_nonzero_iff_val_eq_one w _).1 kernel_nonzero
  calc w (a x) = w (a (x / algebraMap dual_algebraic_closure_Q F c * algebraMap dual_algebraic_closure_Q F c)) := by rw [div_mul_cancel₀ x hcF]
    _ = v x := by rw [map_mul, map_mul, residue_nonzero, a.commutes, D.w_alg_map_eq, one_mul,    ← hc]

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
