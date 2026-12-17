module
public import Proofs.collinear_cospherical_decomposition_2

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.collinear_cospherical_decomposition.finite_place_height_lemmas

open NumberField Height IsDedekindDomain Real valuation_height_bounds_3.mordell_heights_and_laurent_derivatives

variable {K : Type} [Field K] [NumberField K]

lemma fin_mod_three_distinct {M : ℕ} [NeZero M] (hM : 3 ≤ M) (k : Fin M) :
    k ≠ k + 1 ∧ k ≠ k + 2 ∧ k + 1 ≠ k + 2 := by
  have h1 : ((1 : Fin M) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1 < M by omega)]
  have h2 : ((2 : Fin M) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (show 2 < M by omega)]
  have hk := k.isLt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have := congrArg Fin.val h
    simp only [Fin.val_add_eq_ite, h1, h2] at this
    split_ifs at this <;> omega

private lemma height_one_ideal_abs_norm_gt_one_finite_place_height_lemmas (Q : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ) < Ideal.absNorm Q.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm Q

private lemma finite_place_mk_formula_finite_place_height_lemmas (Q : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk Q y = (Ideal.absNorm Q.asIdeal : ℝ) ^ WithZero.log (Q.valuation K y) := by
  have h0 : Q.valuation K y ≠ 0 := by simpa using hy
  have hn : Q.valuation K y = WithZero.exp (WithZero.log (Q.valuation K y)) :=
    (WithZero.exp_log h0).symm
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hn,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp]
  simp [WithZero.exp]

private lemma finite_place_unit_valuation_gives_one (Q : HeightOneSpectrum (𝓞 K)) {y : K}
    (hy : Q.valuation K y = 1) : FinitePlace.mk Q y = 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hy, map_one, NNReal.coe_one]

private lemma finite_place_nonunit_valuation_ne_one (Q : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : Q.valuation K y ≠ 1) : FinitePlace.mk Q y ≠ 1 := by
  rw [finite_place_mk_formula_finite_place_height_lemmas Q hy]
  intro h1
  rw [zpow_eq_one_iff_right₀ (by positivity) (height_one_ideal_abs_norm_gt_one_finite_place_height_lemmas Q).ne'] at h1
  apply h
  rw [← WithZero.exp_log (by simpa using hy : Q.valuation K y ≠ 0), h1, WithZero.exp_zero]

omit [NumberField K] in
lemma inverse_difference_identity_finite_place_height_lemmas {x a b : K} (ha : x ≠ a) (hb : x ≠ b) :
    (x - a)⁻¹ - (x - b)⁻¹ = (a - b) * (x - a)⁻¹ * (x - b)⁻¹ := by
  have ha' : x - a ≠ 0 := sub_ne_zero.mpr ha
  have hb' : x - b ≠ 0 := sub_ne_zero.mpr hb
  field_simp
  ring

lemma finite_place_sup_finite_support {ι : Type} [Finite ι] {y : ι → K}
    (hy : y ≠ 0) : (fun v : FinitePlace K ↦ ⨆ i, v (y i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy
  have : Nonempty {j // y j ≠ 0} := ⟨⟨i, hi⟩⟩
  have : Nonempty ι := ⟨i⟩
  have H : (fun v : FinitePlace K ↦ ⨆ j : {j // y j ≠ 0}, v (y j)).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.iSup fun j ↦ FinitePlace.hasFiniteMulSupport j.2
  convert H using 2 with v
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun j ↦ Finite.le_ciSup_of_le j.1 le_rfl)
  rcases eq_or_ne (y j) 0 with h | h
  · rw [h, map_zero]
    exact le_trans (apply_nonneg v (y i))
      (Finite.le_ciSup_of_le (⟨i, hi⟩ : {j // y j ≠ 0}) le_rfl)
  · exact Finite.le_ciSup_of_le (⟨j, h⟩ : {j // y j ≠ 0}) le_rfl

def pairwise_difference_vector {M : ℕ} [NeZero M] (e : Fin M → K) (x : K) (k : Fin M) : Fin 2 → K :=
  ![inverse_differences e x k - inverse_differences e x (k + 2), inverse_differences e x k - inverse_differences e x (k + 1)]

def both_saturated_and_x_close {M : ℕ} (e e' : Fin M → K) (x : K) (Q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  unit_valuation_at_e e Q ∧ unit_valuation_at_e e' Q ∧ (1 < Q.valuation K x ∨ ∃ a, Q.valuation K (x - e a) < 1)

def both_saturated_and_x_exactly_close {M : ℕ} (e e' : Fin M → K) (x : K) (Q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  unit_valuation_at_e e Q ∧ unit_valuation_at_e e' Q ∧ ∃ a, Q.valuation K (x - e a) = WithZero.exp (-1 : ℤ)

def indicator_weighted_abs_norm (p : HeightOneSpectrum (𝓞 K) → Prop) (Q : HeightOneSpectrum (𝓞 K)) : ℝ :=
  {Q | p Q}.mulIndicator (fun Q ↦ (Ideal.absNorm Q.asIdeal : ℝ)) Q

private lemma indicator_weighted_abs_norm_on {p : HeightOneSpectrum (𝓞 K) → Prop} {Q : HeightOneSpectrum (𝓞 K)}
    (h : p Q) : indicator_weighted_abs_norm p Q = Ideal.absNorm Q.asIdeal :=
  Set.mulIndicator_of_mem (s := {Q | p Q}) h _

private lemma indicator_weighted_abs_norm_off {p : HeightOneSpectrum (𝓞 K) → Prop}
    {Q : HeightOneSpectrum (𝓞 K)} (h : ¬ p Q) : indicator_weighted_abs_norm p Q = 1 :=
  Set.mulIndicator_of_notMem (s := {Q | p Q}) h _

lemma indicator_weighted_abs_norm_ge_one (p : HeightOneSpectrum (𝓞 K) → Prop)
    (Q : HeightOneSpectrum (𝓞 K)) : 1 ≤ indicator_weighted_abs_norm p Q := by
  by_cases h : p Q
  · rw [indicator_weighted_abs_norm_on h]
    exact (height_one_ideal_abs_norm_gt_one_finite_place_height_lemmas Q).le
  · rw [indicator_weighted_abs_norm_off h]

lemma sum_log_eq_log_finite_product (p : HeightOneSpectrum (𝓞 K) → Prop) :
    (∑ᶠ (Q : HeightOneSpectrum (𝓞 K)) (_ : p Q), log (Ideal.absNorm Q.asIdeal)) =
      log (∏ᶠ v : FinitePlace K, indicator_weighted_abs_norm p (FinitePlace.maximalIdeal v)) := by
  classical
  rw [log_finprod fun v ↦ zero_lt_one.trans_le (indicator_weighted_abs_norm_ge_one p _),
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_congr fun Q ↦ ?_
  rw [finsum_eq_if]
  have hQ : FinitePlace.maximalIdeal (FinitePlace.equivHeightOneSpectrum.symm Q) = Q :=
    FinitePlace.maximalIdeal_mk Q
  rw [hQ]
  by_cases h : p Q
  · simp only [h, ↓reduceIte, indicator_weighted_abs_norm_on h]
  · simp only [h, ↓reduceIte, indicator_weighted_abs_norm_off h, log_one]

lemma finite_mul_support_of_indicator {M : ℕ} {e : Fin M → K} {x : K}
    (hx : ∀ a, x ≠ e a) (p : HeightOneSpectrum (𝓞 K) → Prop)
    (hp : ∀ Q, p Q → ∃ a, Q.valuation K (x - e a) ≠ 1) :
    (fun v : FinitePlace K ↦ indicator_weighted_abs_norm p (FinitePlace.maximalIdeal v)).HasFiniteMulSupport := by
  refine (Set.finite_iUnion fun a ↦
    FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hx a))).subset fun v boolean_component_weight ↦ ?_
  have h : p (FinitePlace.maximalIdeal v) := by
    by_contra h
    exact boolean_component_weight (indicator_weighted_abs_norm_off h)
  obtain ⟨a, ha⟩ := hp _ h
  have kernel_nonzero := finite_place_nonunit_valuation_ne_one _ (sub_ne_zero.mpr (hx a)) ha
  rw [FinitePlace.mk_maximalIdeal] at kernel_nonzero
  exact Set.mem_iUnion.mpr ⟨a, kernel_nonzero⟩

omit [NumberField K] in
lemma infinite_place_sup_bound {M : ℕ} [NeZero M] (e : Fin M → K) (x : K)
    (v : InfinitePlace K) (k : Fin M) :
    ⨆ j, v (pairwise_difference_vector e x k j) ≤ 2 * ⨆ a, v (inverse_differences e x a) := by
  have hsub : ∀ a b, v (inverse_differences e x a - inverse_differences e x b) ≤
      2 * ⨆ a, v (inverse_differences e x a) := by
    intro a b
    have h1 : v (inverse_differences e x a) ≤ ⨆ a, v (inverse_differences e x a) :=
      Finite.le_ciSup_of_le a le_rfl
    have h2 : v (inverse_differences e x b) ≤ ⨆ a, v (inverse_differences e x a) :=
      Finite.le_ciSup_of_le b le_rfl
    have h3 : v (inverse_differences e x a - inverse_differences e x b) ≤
        v (inverse_differences e x a) + v (inverse_differences e x b) := by
      rw [InfinitePlace.coe_apply, InfinitePlace.coe_apply, InfinitePlace.coe_apply]
      have h := v.1.sub_le (inverse_differences e x a) 0 (inverse_differences e x b)
      rwa [sub_zero, zero_sub, AbsoluteValue.map_neg] at h
    linarith
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact hsub _ _
  · exact hsub _ _

private lemma finite_place_sup_bound_finite_place_height_lemmas {M : ℕ} [NeZero M] (e : Fin M → K) (x : K)
    (v : FinitePlace K) (k : Fin M) :
    ⨆ j, v (pairwise_difference_vector e x k j) ≤ max (v (inverse_differences e x k))
      (max (v (inverse_differences e x (k + 1))) (v (inverse_differences e x (k + 2)))) := by
  have hsub : ∀ y z : K, v (y - z) ≤ max (v y) (v z) := fun y z ↦ by
    rw [sub_eq_add_neg]
    simpa using v.add_le y (-z)
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact (hsub _ _).trans (max_le_max le_rfl (le_max_right _ _))
  · exact (hsub _ _).trans (max_le_max le_rfl (le_max_left _ _))


private lemma finite_place_mk_times_abs_norm_le_one {M : ℕ} {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    (Q : HeightOneSpectrum (𝓞 K)) (cone_satisfaction_2 : unit_valuation_at_e e Q) (degree_bound_eq_2 : 1 < Q.valuation K x)
    (a : Fin M) : FinitePlace.mk Q (inverse_differences e x a) * Ideal.absNorm Q.asIdeal ≤ 1 := by
  have complex_sign_to_zmod2 : Q.valuation K (x - e a) = Q.valuation K x :=
    Valuation.map_sub_eq_of_lt_left _ (by rw [(cone_satisfaction_2 a).1]; exact degree_bound_eq_2)
  have hn : 0 < WithZero.log (Q.valuation K (x - e a)) := by
    rw [complex_sign_to_zmod2, WithZero.lt_log_iff_exp_lt (zero_lt_one.trans degree_bound_eq_2).ne', WithZero.exp_zero]
    exact degree_bound_eq_2
  have hN : (Ideal.absNorm Q.asIdeal : ℝ) ≠ 0 := (zero_lt_one.trans (height_one_ideal_abs_norm_gt_one_finite_place_height_lemmas Q)).ne'
  change FinitePlace.mk Q (x - e a)⁻¹ * _ ≤ 1
  rw [map_inv₀, finite_place_mk_formula_finite_place_height_lemmas Q (sub_ne_zero.mpr (hx a)), ← zpow_neg, ← zpow_add_one₀ hN]
  exact zpow_le_one_of_nonpos₀ (height_one_ideal_abs_norm_gt_one_finite_place_height_lemmas Q).le (by omega)

private lemma finite_place_mk_difference_product {M : ℕ} {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    (Q : HeightOneSpectrum (𝓞 K)) (cone_satisfaction_2 : unit_valuation_at_e e Q) {a c : Fin M} (hac : a ≠ c) :
    FinitePlace.mk Q (inverse_differences e x a - inverse_differences e x c) =
      FinitePlace.mk Q (inverse_differences e x a) * FinitePlace.mk Q (inverse_differences e x c) := by
  rw [show inverse_differences e x a - inverse_differences e x c =
      (e a - e c) * inverse_differences e x a * inverse_differences e x c from inverse_difference_identity_finite_place_height_lemmas (hx a) (hx c),
    map_mul, map_mul, finite_place_unit_valuation_gives_one Q ((cone_satisfaction_2 a).2 c hac), one_mul]

private lemma sup_times_abs_norm_le_sup {M : ℕ} [NeZero M] (hM : 3 ≤ M) {e : Fin M → K}
    {x : K} (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) (cone_satisfaction_2 : unit_valuation_at_e e Q)
    (degree_bound_eq_2 : 1 < Q.valuation K x) (k : Fin M) :
    (⨆ j, FinitePlace.mk Q (pairwise_difference_vector e x k j)) * Ideal.absNorm Q.asIdeal ≤
      ⨆ a, FinitePlace.mk Q (inverse_differences e x a) := by
  have hbound : ∀ c, k ≠ c → FinitePlace.mk Q (inverse_differences e x k - inverse_differences e x c) *
      Ideal.absNorm Q.asIdeal ≤ ⨆ a, FinitePlace.mk Q (inverse_differences e x a) := by
    intro c hc
    rw [finite_place_mk_difference_product hx Q cone_satisfaction_2 hc, mul_assoc]
    calc _ ≤ FinitePlace.mk Q (inverse_differences e x k) * 1 :=
          mul_le_mul_of_nonneg_left (finite_place_mk_times_abs_norm_le_one hx Q cone_satisfaction_2 degree_bound_eq_2 c)
            (apply_nonneg _ _)
      _ ≤ _ := by rw [mul_one]; exact Finite.le_ciSup_of_le k le_rfl
  obtain ⟨from_membership, transfer_prop_a, -⟩ := fin_mod_three_distinct hM k
  rw [Real.iSup_mul_of_nonneg (Nat.cast_nonneg _)]
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact hbound _ transfer_prop_a
  · exact hbound _ from_membership

private lemma dominant_term_and_cubic_bound {M : ℕ} [NeZero M] {e : Fin M → K} {x : K}
    (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) (cone_satisfaction_2 : unit_valuation_at_e e Q) {i : Fin M}
    (hi : Q.valuation K (x - e i) < 1) :
    (∀ a, FinitePlace.mk Q (inverse_differences e x a) ≤ FinitePlace.mk Q (inverse_differences e x i)) ∧
      ∏ k, ⨆ j, FinitePlace.mk Q (pairwise_difference_vector e x k j) ≤
        FinitePlace.mk Q (inverse_differences e x i) ^ 3 := by
  classical
  set R := FinitePlace.mk Q (inverse_differences e x i)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ a, a ≠ i → FinitePlace.mk Q (inverse_differences e x a) = 1 := by
    intro a ha
    have complex_sign_to_zmod2 : Q.valuation K (x - e a) = 1 := by
      rw [show x - e a = (e i - e a) + (x - e i) by ring,
        Valuation.map_add_eq_of_lt_left _ (by rw [(cone_satisfaction_2 i).2 a (Ne.symm ha)]; exact hi),
        (cone_satisfaction_2 i).2 a (Ne.symm ha)]
    change FinitePlace.mk Q (x - e a)⁻¹ = 1
    rw [map_inv₀, finite_place_unit_valuation_gives_one Q complex_sign_to_zmod2, inv_one]
  have hR : 1 ≤ R := by
    have hlt : FinitePlace.mk Q (x - e i) < 1 := by
      rw [finite_place_mk_formula_finite_place_height_lemmas Q (sub_ne_zero.mpr (hx i))]
      refine zpow_lt_one_of_neg₀ (height_one_ideal_abs_norm_gt_one_finite_place_height_lemmas Q) ?_
      rw [WithZero.log_lt_iff_lt_exp (by simpa using sub_ne_zero.mpr (hx i)), WithZero.exp_zero]
      exact hi
    change 1 ≤ FinitePlace.mk Q (x - e i)⁻¹
    rw [map_inv₀]
    exact one_le_inv₀ (FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (hx i))) |>.mpr hlt.le
  have hle : ∀ a, FinitePlace.mk Q (inverse_differences e x a) ≤ R := fun a ↦ by
    rcases eq_or_ne a i with rfl | ha
    · exact le_rfl
    · rw [house_one_le_one_house_function_and_theta_polynomials a ha]
      exact hR
  refine ⟨hle, ?_⟩
  set T : Finset (Fin M) := {i, i - 1, i - 2}
  calc ∏ k, ⨆ j, FinitePlace.mk Q (pairwise_difference_vector e x k j) ≤ ∏ k, if k ∈ T then R else 1 := by
        refine Finset.prod_le_prod₀ (fun k _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
          fun k _ ↦ (finite_place_sup_bound_finite_place_height_lemmas e x _ k).trans ?_
        split_ifs with hk
        · exact max_le (hle _) (max_le (hle _) (hle _))
        · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          obtain ⟨h0, h1, h2⟩ := hk
          rw [house_one_le_one_house_function_and_theta_polynomials k h0, house_one_le_one_house_function_and_theta_polynomials (k + 1) fun h ↦ h1 (eq_sub_of_add_eq h),
            house_one_le_one_house_function_and_theta_polynomials (k + 2) fun h ↦ h2 (eq_sub_of_add_eq h), max_self, max_self]
    _ = R ^ T.card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ ≤ R ^ 3 := pow_le_pow_right₀ hR Finset.card_le_three


lemma main_inequality_M_ge_six {M : ℕ} [NeZero M] (hM : 6 ≤ M)
    {e e' : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) :
    (∏ k, ⨆ j, FinitePlace.mk Q (pairwise_difference_vector e x k j)) * indicator_weighted_abs_norm (both_saturated_and_x_close e e' x) Q ^ M ≤
      (⨆ a, FinitePlace.mk Q (inverse_differences e x a)) ^ M *
        indicator_weighted_abs_norm (both_saturated_and_x_exactly_close e e' x) Q ^ 3 := by
  set value_group_s := ⨆ a, FinitePlace.mk Q (inverse_differences e x a)
  set N : ℝ := (Ideal.absNorm Q.asIdeal : ℝ)
  have hN : 1 < N := height_one_ideal_abs_norm_gt_one_finite_place_height_lemmas Q
  have sup_norm_nonneg : ∀ k, 0 ≤ ⨆ j, FinitePlace.mk Q (pairwise_difference_vector e x k j) :=
    fun k ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have h_comap_exists : 0 ≤ value_group_s := Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hle : ∀ a, FinitePlace.mk Q (inverse_differences e x a) ≤ value_group_s :=
    fun a ↦ Finite.le_ciSup_of_le a le_rfl
  have hS : value_group_s ^ M ≤ value_group_s ^ M * indicator_weighted_abs_norm (both_saturated_and_x_exactly_close e e' x) Q ^ 3 :=
    le_mul_of_one_le_right (pow_nonneg h_comap_exists _) (one_le_pow₀ (indicator_weighted_abs_norm_ge_one _ _))
  by_cases hG : both_saturated_and_x_close e e' x Q
  swap
  · rw [indicator_weighted_abs_norm_off hG, one_pow, mul_one]
    refine le_trans ?_ hS
    calc ∏ k, ⨆ j, FinitePlace.mk Q (pairwise_difference_vector e x k j) ≤ ∏ _k : Fin M, value_group_s :=
          Finset.prod_le_prod₀ (fun k _ ↦ sup_norm_nonneg k) fun k _ ↦ (finite_place_sup_bound_finite_place_height_lemmas e x _ k).trans
            (max_le (hle _) (max_le (hle _) (hle _)))
      _ = value_group_s ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [indicator_weighted_abs_norm_on hG]
  obtain ⟨cone_satisfaction_2, degree_preservation, degree_bound_eq_2 | ⟨i, hi⟩⟩ := hG
  · refine le_trans ?_ hS
    calc (∏ k, ⨆ j, FinitePlace.mk Q (pairwise_difference_vector e x k j)) * N ^ M =
          ∏ k, (⨆ j, FinitePlace.mk Q (pairwise_difference_vector e x k j)) * N := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ _k : Fin M, value_group_s :=
          Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (sup_norm_nonneg k) (by positivity)) fun k _ ↦
            sup_times_abs_norm_le_sup (by omega) hx Q cone_satisfaction_2 degree_bound_eq_2 k
      _ = value_group_s ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨h_ev_eq_2, H_product_rule⟩ := dominant_term_and_cubic_bound hx Q cone_satisfaction_2 hi
  set R := FinitePlace.mk Q (inverse_differences e x i)
  have h0 : Q.valuation K (x - e i) ≠ 0 := by simpa using sub_ne_zero.mpr (hx i)
  set n := WithZero.log (Q.valuation K (x - e i)) with n_def
  have hn : n < 0 := by
    rw [n_def, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hi
  have h_integrally_closed : R = N ^ (-n) := by
    change FinitePlace.mk Q (x - e i)⁻¹ = _
    rw [map_inv₀, finite_place_mk_formula_finite_place_height_lemmas Q (sub_ne_zero.mpr (hx i)), zpow_neg]
  have r_nonneg : 0 ≤ R := apply_nonneg _ _
  have h_intro_31 : R ^ M ≤ value_group_s ^ M := pow_le_pow_left₀ r_nonneg (hle i) M
  have factorization_eq : (∏ k, ⨆ j, FinitePlace.mk Q (pairwise_difference_vector e x k j)) * N ^ M ≤ R ^ 3 * N ^ M :=
    mul_le_mul_of_nonneg_right H_product_rule (by positivity)
  by_cases h1 : n = -1
  · have hs : both_saturated_and_x_exactly_close e e' x Q :=
      ⟨cone_satisfaction_2, degree_preservation, i, (WithZero.exp_log h0).symm.trans (congrArg WithZero.exp h1)⟩
    have h_s_eq : R = N := by rw [h_integrally_closed, h1, neg_neg, zpow_one]
    rw [indicator_weighted_abs_norm_on hs]
    calc _ ≤ R ^ 3 * N ^ M := factorization_eq
      _ = R ^ M * N ^ 3 := by rw [h_s_eq, mul_comm]
      _ ≤ value_group_s ^ M * N ^ 3 := mul_le_mul_of_nonneg_right h_intro_31 (by positivity)
  · have h_n2_le_r : N ^ 2 ≤ R := by
      rw [h_integrally_closed, ← zpow_natCast]
      exact zpow_le_zpow_right₀ hN.le (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 6 := ⟨M - 6, by omega⟩
    refine le_trans ?_ hS
    calc _ ≤ R ^ 3 * N ^ (m + 6) := factorization_eq
      _ ≤ R ^ 3 * (N ^ 2) ^ (m + 3) := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN.le (by omega)) (by positivity)
      _ ≤ R ^ 3 * R ^ (m + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_n2_le_r _) (by positivity)
      _ = R ^ (m + 6) := by ring
      _ ≤ value_group_s ^ (m + 6) := h_intro_31

end valuation_height_bounds_3.collinear_cospherical_decomposition.finite_place_height_lemmas
