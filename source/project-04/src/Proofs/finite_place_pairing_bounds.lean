import Mathlib
import Proofs.poly_eval_span_filtration
import Proofs.finite_place_valuation_3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open NumberField Module

variable {L : Type} [Field L] [NumberField L]

namespace P

theorem pairing_symmetry_finite_place_valuation_bounds_2 (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) :
    place_log_bound D w p u u' = place_log_bound D w p u' u := by
  unfold place_log_bound; rw [pair_ratio_valuation_symmetric]

theorem pairing_self_vanishes_finite_place_valuation_bounds_2 (D : ℕ) (hD : 1 ≤ D) (w : FinitePlace L) (p : ℕ) (x : L) :
    place_log_bound D w p ![x, 1] ![x, 1] = 0 := by
  unfold place_log_bound
  rw [cross_ratio_explicit_formula, sub_self, map_zero, zero_div, zero_pow (by omega), zero_div,
    max_eq_left zero_le_one, Real.log_one]

omit [NumberField L] in
theorem pair_s_one_ne_zero (x : L) : (![x, 1] : Fin 2 → L) ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp at h1

theorem max_one_inv_eq_max_one_div {a : ℝ} (ha : 0 < a) : max 1 a⁻¹ = max 1 a / a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right ((one_le_inv₀ ha).mpr h), max_eq_left h, one_div]
  · rw [max_eq_left (inv_le_one_of_one_le₀ h), max_eq_right h, div_self ha.ne']

theorem pairing_inversion_invariance (w : FinitePlace L) {x x' : L} (hx : x ≠ 0) (hx' : x' ≠ 0) :
    place_ratio_pair w ![x⁻¹, 1] ![x'⁻¹, 1] = place_ratio_pair w ![x, 1] ![x', 1] := by
  have ha : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hb : 0 < w x' := FinitePlace.pos_iff.mpr hx'
  have integrality_from_condition : 0 < max 1 (w x) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmb : 0 < max 1 (w x') := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hsub : x⁻¹ - x'⁻¹ = (x' - x) / (x * x') := by field_simp
  rw [cross_ratio_explicit_formula, cross_ratio_explicit_formula, hsub, map_div₀, map_mul, ← neg_sub x x', map_neg_eq_map, map_inv₀, map_inv₀,
    max_one_inv_eq_max_one_div ha, max_one_inv_eq_max_one_div hb]
  field_simp

variable {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ}

theorem weight_positive_finite_place_valuation_bounds_2 (Λ : approximation_data_height_comparison_framework s s' p₀) {w : FinitePlace L} (hw : w ∈ Λ.S) : 0 < Λ.fst_2 w := by
  unfold approximation_data_height_comparison_framework.fst_2
  have hp0 : ((Λ.p w : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Λ.prime w hw).ne_zero
  have h1 := (FinitePlace.pos_iff (w := w)).mpr hp0
  have h2 := Real.log_neg h1 (Λ.small w hw)
  linarith

theorem difference_bound_under_valuation (Λ : approximation_data_height_comparison_framework s s' p₀) {w : FinitePlace L} (hw : w ∈ Λ.S) (a : K)
    (ha : w (s' a) ≤ 1) : w (s a - s' a) < 1 := by
  by_cases h : w (s a) ≤ 1
  · rw [← neg_sub, map_neg_eq_map]; exact Λ.law w hw a h
  · exfalso
    push Not at h
    have ha0 : a ≠ 0 := by rintro rfl; norm_num at h
    have h1 : w (s a⁻¹) < 1 := by rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have h2 := Λ.law w hw a⁻¹ h1.le
    have h3 : w (s' a⁻¹) < 1 := by
      have h4 := w.add_le (s a⁻¹) (s' a⁻¹ - s a⁻¹)
      have e : s a⁻¹ + (s' a⁻¹ - s a⁻¹) = s' a⁻¹ := by ring
      rw [e] at h4
      exact lt_of_le_of_lt h4 (max_lt h1 h2)
    rw [map_inv₀, map_inv₀] at h3
    have place_pos : 0 < w (s' a) := FinitePlace.pos_iff.mpr ((map_ne_zero s').mpr ha0)
    have h5 := (inv_lt_one₀ place_pos).mp h3
    linarith

theorem field_embedding_preserves_rank [NumberField K] (f : K →+* L) :
    finrank ℚ f.toRatAlgHom.fieldRange = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq.symm

theorem pairing_power_bound_by_prime [NumberField K] (Λ : approximation_data_height_comparison_framework s s' p₀) {D : ℕ} (hD : finrank ℚ K ^ 2 ≤ D)
    {w : FinitePlace L} (hw : w ∈ Λ.S) (t : K) :
    place_ratio_pair w ![s t, 1] ![s' t, 1] ^ D ≤ w ((Λ.p w : ℕ) : L) := by
  set E : IntermediateField ℚ L := s.toRatAlgHom.fieldRange ⊔ s'.toRatAlgHom.fieldRange with hE
  have hEfin : finrank ℚ E ≤ D := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    rw [field_embedding_preserves_rank, field_embedding_preserves_rank, ← sq]
    exact hD
  have hmem : ∀ y : K, s' y - s y ∈ E := by
    intro y
    have h1 : s y ∈ E := (le_sup_left : s.toRatAlgHom.fieldRange ≤ E) ⟨y, rfl⟩
    have h2 : s' y ∈ E := (le_sup_right : s'.toRatAlgHom.fieldRange ≤ E) ⟨y, rfl⟩
    exact sub_mem h2 h1
  have key : ∀ y : K, w (s y) ≤ 1 → place_ratio_pair w ![s y, 1] ![s' y, 1] ^ D ≤ w ((Λ.p w : ℕ) : L) := by
    intro y hy
    have h1 := Λ.law w hw y hy
    have h2 : w (s' y) ≤ 1 := by
      have h3 := w.add_le (s y) (s' y - s y)
      have e : s y + (s' y - s y) = s' y := by ring
      rw [e] at h3
      exact h3.trans (max_le hy h1.le)
    rw [cross_ratio_explicit_formula, max_eq_left hy, max_eq_left h2, mul_one, div_one, ← neg_sub, map_neg_eq_map]
    exact intermediate_field_valuation_power_bound w (Λ.prime w hw) (Λ.small w hw) E hEfin (hmem y) h1
  by_cases ht : w (s t) ≤ 1
  · exact key t ht
  · push Not at ht
    have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; norm_num at ht
    have h := key t⁻¹ (by rw [map_inv₀, map_inv₀]; exact (inv_lt_one_of_one_lt₀ ht).le)
    rwa [map_inv₀, map_inv₀, pairing_inversion_invariance w ((map_ne_zero s).mpr height_of_finite_family_nonneg) ((map_ne_zero s').mpr height_of_finite_family_nonneg)] at h

end P

theorem place_weight_properties {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ} (D : ℕ) (Λ : approximation_data_height_comparison_framework s s' p₀)
    (a b c : FinitePlace L → L) :
    (∀ w ∈ Λ.S, 0 < Λ.fst_2 w) ∧ Λ.dist_preserved D a b = Λ.dist_preserved D b a ∧
      Λ.dist_preserved D a c ≤ Λ.dist_preserved D a b + Λ.dist_preserved D b c ∧ (1 ≤ D → Λ.dist_preserved D a a = 0) ∧
      ∑ w ∈ Λ.S.filter (fun w => ¬ place_ratio_pair w ![a w, 1] ![b w, 1] < 1), Λ.fst_2 w ≤ Λ.dist_preserved D a b := by
  refine ⟨fun w hw => P.weight_positive_finite_place_valuation_bounds_2 Λ hw, ?_, ?_, ?_, ?_⟩
  · unfold approximation_data_height_comparison_framework.dist_preserved; exact Finset.sum_congr rfl fun w _ => P.pairing_symmetry_finite_place_valuation_bounds_2 _ _ _ _ _
  · unfold approximation_data_height_comparison_framework.dist_preserved
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ => P.weighted_pair_ratio_subadditive _ _ _ _ _ _ (P.pair_s_one_ne_zero _)
  · intro hD; unfold approximation_data_height_comparison_framework.dist_preserved; exact Finset.sum_eq_zero fun w _ => P.pairing_self_vanishes_finite_place_valuation_bounds_2 D hD w _ _
  · unfold approximation_data_height_comparison_framework.dist_preserved
    calc ∑ w ∈ Λ.S.filter (fun w => ¬ place_ratio_pair w ![a w, 1] ![b w, 1] < 1), Λ.fst_2 w
        = ∑ w ∈ Λ.S.filter (fun w => ¬ place_ratio_pair w ![a w, 1] ![b w, 1] < 1),
            place_log_bound D w (Λ.p w) ![a w, 1] ![b w, 1] := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [Finset.mem_filter] at hw
          have h1 : place_ratio_pair w ![a w, 1] ![b w, 1] = 1 := le_antisymm (P.pair_ratio_valuation_le_one _ _ _) (not_lt.mp hw.2)
          unfold approximation_data_height_comparison_framework.fst_2
          rw [P.unit_cross_ratio_gives_place_log_bound _ _ _ _ _ h1]
      _ ≤ ∑ w ∈ Λ.S, place_log_bound D w (Λ.p w) ![a w, 1] ![b w, 1] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun w _ _ => P.weighted_pair_ratio_nonneg _ _ _ _ _

theorem place_weight_symmetry {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ} (Λ : approximation_data_height_comparison_framework s s' p₀) :
    ∃ Λ' : approximation_data_height_comparison_framework s' s p₀, Λ'.wt = Λ.wt :=
  ⟨{ S := Λ.S, p := Λ.p, prime := Λ.prime, sigma_tendsto_at_top := Λ.sigma_tendsto_at_top, small := Λ.small,
     law := fun _ hw a ha => P.difference_bound_under_valuation Λ hw a ha }, rfl⟩

theorem place_cokernel_vanishes_on_number_field {K : Type} [Field K] [NumberField K] (S : mirror_pair_structure K L) (τ : mobius_data K L) (x : K) :
    S.weight_of_pair τ (S.sup_value x) = 0 := by
  unfold mirror_pair_structure.weight_of_pair approximation_data_height_comparison_framework.dist_preserved
  refine Finset.sum_eq_zero fun w hw => ?_
  have hst : τ.u S.s (S.sup_value x).1 w = S.s ((x - τ.a w) / τ.c w) := by
    simp [mobius_data.u, mirror_pair_structure.sup_value, map_div₀, map_sub]
  have h_digit_weighted_eq : τ.u S.s' (S.sup_value x).2 w = S.s' ((x - τ.a w) / τ.c w) := by
    simp [mobius_data.u, mirror_pair_structure.sup_value, map_div₀, map_sub]
  rw [hst, h_digit_weighted_eq]
  have h := P.pairing_power_bound_by_prime S.Λ S.hD hw ((x - τ.a w) / τ.c w)
  have hp0 : 0 < w ((S.Λ.p w : ℕ) : L) :=
    FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (S.Λ.prime w hw).ne_zero)
  unfold place_log_bound
  rw [max_eq_left ((div_le_one hp0).mpr h), Real.log_one]

end height_comparison_framework
