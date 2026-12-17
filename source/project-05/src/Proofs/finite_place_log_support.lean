module
public import Proofs.gluing_data_height_bound
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Module IsDedekindDomain

namespace algebraic_independence_bounding

variable {F : Type} [Field F] [NumberField F]

theorem support_poslog_finite_2.finite_place_value_bound_extension_existence_and_growth_bounds (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  have hN : (1 : NNReal) < Ideal.absNorm w.maximalIdeal.asIdeal :=
    HeightOneSpectrum.one_lt_absNorm_nnreal _
  have hm : w.maximalIdeal.valuation F x ≠ 0 := by simpa using hx
  rw [← FinitePlace.norm_embedding_eq w, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hm] at h ⊢
  set k := (WithZero.unzero hm).toAdd
  have hk : k < 0 := by
    by_contra hk
    have : (1 : NNReal) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) ^ k :=
      one_le_zpow₀ hN.le (not_lt.mp hk)
    exact absurd h (not_lt.mpr (by exact_mod_cast this))
  have hle : (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) ^ k ≤
      (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ hN.le (by omega)
  rw [zpow_neg_one] at hle
  exact_mod_cast hle

theorem support_poslog_finite_2.finite_place_log_bound_below (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x < 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w x) := by
  have hpos : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hl := Real.log_le_log hpos (support_poslog_finite_2.finite_place_value_bound_extension_existence_and_growth_bounds w hx h)
  rw [Real.log_inv] at hl
  linarith

theorem support_poslog_finite_2.finite_place_log_bound_above (w : FinitePlace F) {x : F} (h : 1 < w x) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.log (w x) := by
  have hx : x ≠ 0 := fun h0 => by rw [h0, map_zero] at h; linarith
  have h' : w x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  have := support_poslog_finite_2.finite_place_log_bound_below w (inv_ne_zero hx) h'
  rwa [map_inv₀, Real.log_inv, neg_neg] at this

theorem support_poslog_finite_2.finite_place_log_support_finite_extension_existence_and_growth_bounds (x : F) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h1 => hw ?_
  simp [show w x = 1 from h1]

theorem support_poslog_finite_2.support_poslog_finite (x : F) :
    (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h1 => hw ?_
  simp [show w x = 1 from h1]

theorem support_finite_indexed_finite {ι : Type} [Finite ι] (I : FinitePlace F → ι)
    (h : ι → FinitePlace F → ℝ) (hh : ∀ w₀, (Function.support (h (I w₀))).Finite) :
    (Function.support fun w => h (I w) w).Finite := by
  refine (Set.toFinite (Set.range I)).biUnion (t := fun i => Function.support (h i))
    (fun i hi => ?_) |>.subset ?_
  · obtain ⟨w₀, rfl⟩ := hi
    exact hh w₀
  · intro w hw
    exact Set.mem_biUnion (Set.mem_range_self w) hw

theorem support_log_sup_finite_extension_existence_and_growth_bounds {α : Type} (s : Finset α) (y : α → F) (hs : ∃ a ∈ s, y a ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (⨆ a : s, w (y a))).Finite := by
  classical
  obtain ⟨a₀, ha₀, hy₀⟩ := hs
  have : Nonempty s := ⟨⟨a₀, ha₀⟩⟩
  have hfin : (⋃ a ∈ s.filter (fun a => y a ≠ 0),
      Function.mulSupport fun w : FinitePlace F => w (y a)).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun a ha =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp ha).2
  refine hfin.subset fun w hw => ?_
  by_contra hout
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
  have house_one_le_one_house_function_and_theta_polynomials : ∀ a ∈ s, y a ≠ 0 → w (y a) = 1 := fun a ha h0 =>
    hout a (Finset.mem_filter.mpr ⟨ha, h0⟩)
  apply hw
  have hle : ∀ a : s, w (y a) ≤ 1 := fun a => by
    by_cases h0 : y a = 0
    · simp [h0]
    · exact (house_one_le_one_house_function_and_theta_polynomials a a.2 h0).le
  have h1 : (⨆ a : s, w (y a)) = 1 :=
    le_antisymm (ciSup_le hle) (Finite.le_ciSup_of_le ⟨a₀, ha₀⟩ (house_one_le_one_house_function_and_theta_polynomials a₀ ha₀ hy₀).ge)
  simp [h1]

private theorem finite_place_mk_pow (v : HeightOneSpectrum (𝓞 F)) (c : F) (d : ℕ) :
    FinitePlace.mk v c ^ d = FinitePlace.mk v (c ^ d) := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, map_pow, norm_pow]

private theorem finite_place_mk_lt_iff_valuation_lt_finite_place_norm_bounds_2 (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

open Classical in
theorem eq_sum_log_norm {r : ℕ} (z : Fin (r + 1) → F) (t : F) (e : ℕ) :
    aux_h_list_length_sum z t e = ∑ᶠ w : FinitePlace F,
      if ∃ b, w t < w (z b) ^ e then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  let E : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal,
      FinitePlace.maximalIdeal_mk⟩
  unfold aux_h_list_length_sum
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (E w) = w := FinitePlace.mk_maximalIdeal w
  have hc : (∃ b, (E w).valuation F t < (E w).valuation F (z b) ^ e) ↔
      ∃ b, w t < w (z b) ^ e := by
    refine exists_congr fun b => ?_
    rw [← map_pow, ← finite_place_mk_lt_iff_valuation_lt_finite_place_norm_bounds_2, ← finite_place_mk_pow, hw]
  rw [finsum_eq_if]
  simp only [hc]
  rfl

open Classical in
theorem support_conditional_log_norm_finite {r : ℕ} (z : Fin (r + 1) → F) {t : F} (ht : t ≠ 0) (e : ℕ) :
    (Function.support fun w : FinitePlace F =>
      if ∃ b, w t < w (z b) ^ e then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      else 0).Finite := by
  have hy : ∀ b, {w : FinitePlace F | 1 < w (z b)}.Finite := by
    intro b
    by_cases hb : z b = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (z b) := hw
      rw [hb, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hb).subset fun w hw => ne_of_gt hw
  refine ((FinitePlace.hasFiniteMulSupport ht).union (Set.finite_iUnion hy)).subset
    fun w hw => ?_
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
    not_exists, not_lt, not_not] at hn
  apply hw
  dsimp only
  rw [ite_eq_right_iff]
  rintro ⟨b, hb⟩
  rw [hn.1] at hb
  exact absurd hb (pow_le_one₀ (by positivity) (hn.2 b)).not_gt

open Classical in
theorem conditional_sum_bound_by_height {r : ℕ} (z : Fin (r + 1) → F) {t : F} (ht : t ≠ 0) (e : ℕ) (θ : F)
    (T : FinitePlace F → Prop) (hT : ∀ w, T w → w θ ≤ 1 → ∃ b, w t < w (z b) ^ e) :
    ∑ᶠ w : FinitePlace F, (if T w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      aux_h_list_length_sum z t e + ∑ᶠ w : FinitePlace F, Real.posLog (w θ) := by
  have log_bound_3 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_nonneg <| by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have coeff_complex_height_bound := discriminant_form_nonneg z t e
  have intertwining_structured_decomposition_partition_3 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w θ) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  by_cases hfin : (Function.support fun w : FinitePlace F =>
      if T w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite
  · rw [eq_sum_log_norm, ← finsum_add_distrib (support_conditional_log_norm_finite z ht e)
      (support_poslog_finite_2.support_poslog_finite θ)]
    refine finsum_le_finsum hfin ((support_conditional_log_norm_finite z ht e).union
      (support_poslog_finite_2.support_poslog_finite θ) |>.subset (Function.support_add _ _))
      fun w => ?_
    have hp : 0 ≤ Real.posLog (w θ) := Real.posLog_nonneg
    by_cases hw : T w
    · rw [ite_eq_left hw]
      rcases le_or_gt (w θ) 1 with h1 | h1
      · rw [ite_eq_left (hT w hw h1)]
        linarith
      · have := support_poslog_finite_2.finite_place_log_bound_above w h1
        rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact h1.le)]
        split_ifs <;> linarith [log_bound_3 w]
    · rw [ite_eq_right hw]
      split_ifs <;> linarith [log_bound_3 w]
  · rw [finsum_of_infinite_support hfin]
    linarith

end algebraic_independence_bounding

end valuation_height_bounds_4.derivations_and_power_series_independence
