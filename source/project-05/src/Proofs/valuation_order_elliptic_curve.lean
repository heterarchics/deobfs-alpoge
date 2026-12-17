module
public import Proofs.faltings_height_weierstrass
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField Real Module Height diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

section Local

variable (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_as_exp_of_negative_order {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-local_deficiency v x) := by
  rw [local_deficiency, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma order_mul_additive_valuation_height_bounds_5 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency v (x * y) = local_deficiency v x + local_deficiency v y := by
  simp only [local_deficiency, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma order_pow_homogeneous_valuation_height_bounds_5 (x : F) (k : ℕ) : local_deficiency v (x ^ k) = k * local_deficiency v x := by
  simp only [local_deficiency, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma valuation_of_inverse_valuation_height_bounds_5 (x : F) : local_deficiency v x⁻¹ = -local_deficiency v x := by
  simp only [local_deficiency, map_inv₀, WithZero.log_inv]

private lemma valuation_one_implies_w_zero {x : F} (hx : x ≠ 0) (h : v.valuation F x = 1) : local_deficiency v x = 0 := by
  rw [valuation_as_exp_of_negative_order v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero] at h
  exact h

private lemma valuation_sub_le_min {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) :
    min (local_deficiency v a) (local_deficiency v b) ≤ local_deficiency v (a - b) := by
  have h := Valuation.map_sub (v.valuation F) a b
  rw [valuation_as_exp_of_negative_order v hab, valuation_as_exp_of_negative_order v ha, valuation_as_exp_of_negative_order v hb] at h
  rcases le_total (-local_deficiency v a) (-local_deficiency v b) with h' | h'
  · rw [max_eq_right (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega
  · rw [max_eq_left (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega

private lemma valuation_of_j_terms {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (h_c_sq_bound : W.c₄ ≠ 0) :
    local_deficiency v (j_invariant_variant W / 1728) = 3 * local_deficiency v W.c₄ - local_deficiency v W.Δ - local_deficiency v (1728 : F) := by
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have e : j_invariant_variant W / 1728 = W.c₄ ^ 3 * (W.Δ⁻¹ * (1728 : F)⁻¹) := by
    rw [j_invariant_variant]
    ring
  rw [e, order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero 3 h_c_sq_bound) (mul_ne_zero (inv_ne_zero hΔ) (inv_ne_zero h_1728_ne_zero)),
    order_mul_additive_valuation_height_bounds_5 v (inv_ne_zero hΔ) (inv_ne_zero h_1728_ne_zero), order_pow_homogeneous_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5]
  push_cast
  ring

private lemma height_one_bound_inequality {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (h_c_sq_bound : W.c₄ ≠ 0)
    (h_c6_eq : W.c₆ ≠ 0) :
    (reduction_level v W : ℤ) + local_deficiency v (1728 : F) ≤
      max 0 (-local_deficiency v (j_invariant_variant W / 1728)) + local_height_bound_valuation_height_bounds_5 v W := by
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
  have reduction_coordinate_height_dichotomy : min (local_deficiency v (W.c₄ ^ 3)) (local_deficiency v (1728 * W.Δ)) ≤ local_deficiency v (W.c₆ ^ 2) := by
    rw [hrel]
    exact valuation_sub_le_min v (pow_ne_zero 3 h_c_sq_bound) (mul_ne_zero h_1728_ne_zero hΔ)
      (hrel ▸ pow_ne_zero 2 h_c6_eq)
  rw [order_pow_homogeneous_valuation_height_bounds_5, order_pow_homogeneous_valuation_height_bounds_5, order_mul_additive_valuation_height_bounds_5 v h_1728_ne_zero hΔ] at reduction_coordinate_height_dichotomy
  rw [valuation_of_j_terms v hΔ h_c_sq_bound]
  simp only [local_height_bound_valuation_height_bounds_5, adjusted_c4_valuation, adjusted_c6_valuation, normalized_valuation_delta]
  push_cast at reduction_coordinate_height_dichotomy ⊢
  omega

end Local

section Finite

private lemma log_absNorm_pos (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma with_zero_exp_to_nnreal_pow {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma finite_place_mk_formula_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    FinitePlace.mk v y = (Ideal.absNorm v.asIdeal : ℝ) ^ (-local_deficiency v y) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', valuation_as_exp_of_negative_order v hy, with_zero_exp_to_nnreal_pow]
  push_cast
  rfl

private lemma log_finite_place_mk_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    log (FinitePlace.mk v y) = -(local_deficiency v y : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finite_place_mk_formula_valuation_height_bounds_5 v hy, Real.log_zpow]
  push_cast
  ring

private lemma pos_log_finite_place_mk (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    posLog (FinitePlace.mk v y) =
      ((max 0 (-local_deficiency v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [posLog, log_finite_place_mk_valuation_height_bounds_5 v hy]
  have hL := log_absNorm_pos v
  rcases le_total 0 (-local_deficiency v y) with h | h
  · rw [max_eq_right h, max_eq_right]
    · push_cast
      ring
    · have : (0 : ℝ) ≤ -(local_deficiency v y : ℝ) := by exact_mod_cast h
      nlinarith
  · rw [max_eq_left h, max_eq_left]
    · simp
    · have : -(local_deficiency v y : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith

private lemma posLog_finite_place_support_finite_local_density_root_counting (y : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace F ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 F) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v boolean_component_weight ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at boolean_component_weight ⊢
  intro h1
  exact boolean_component_weight (by rw [h1, Real.posLog_one])

private lemma nonunit_height_one_finite {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((posLog_finite_place_support_finite_local_density_root_counting y).union (posLog_finite_place_support_finite_local_density_root_counting y⁻¹)).subset fun v boolean_component_weight ↦ ?_
  have hv' : local_deficiency v y ≠ 0 := by
    intro h
    apply boolean_component_weight
    rw [valuation_as_exp_of_negative_order v hy, h, neg_zero, WithZero.exp_zero]
  have hL := log_absNorm_pos v
  simp only [Set.mem_union, Function.mem_support]
  rw [pos_log_finite_place_mk v hy, pos_log_finite_place_mk v (inv_ne_zero hy), valuation_of_inverse_valuation_height_bounds_5]
  rcases lt_or_gt_of_ne hv' with h | h
  · left
    have : (0 : ℝ) < ((max 0 (-local_deficiency v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity
  · right
    have : (0 : ℝ) < ((max 0 (- -local_deficiency v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity

private lemma bad_reduction_set_finite (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ valuation_le_exp_neg_n v y 0}.Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [valuation_le_exp_neg_n, hy]
  refine (nonunit_height_one_finite hy).subset fun v boolean_component_weight h ↦ boolean_component_weight ?_
  simp [valuation_le_exp_neg_n, h]

private lemma good_reduction_w_zero {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hW : minimal_at_v v W) (hΔ : v.valuation F W.Δ = 1) : reduction_level v W = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hW⟩, ?_⟩)
  simp only [valuation_le_exp_neg_n, hΔ, zero_add, Nat.cast_one]
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private def bad_set_of_curve (W : WeierstrassCurve F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | ¬ minimal_at_v v W} ∪ {v | v.valuation F W.Δ ≠ 1} ∪ {v | v.valuation F W.c₄ ≠ 1} ∪
    {v | v.valuation F W.c₆ ≠ 1} ∪ {v | v.valuation F (1728 : F) ≠ 1}

private lemma bad_set_finite_valuation_height_bounds_5 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (h_c_sq_bound : W.c₄ ≠ 0)
    (h_c6_eq : W.c₆ ≠ 0) : (bad_set_of_curve W).Finite := by
  refine ((((?_ : Set.Finite _).union (nonunit_height_one_finite hΔ)).union
    (nonunit_height_one_finite h_c_sq_bound)).union (nonunit_height_one_finite h_c6_eq)).union
    (nonunit_height_one_finite (by norm_num))
  refine ((((bad_reduction_set_finite W.a₁).union (bad_reduction_set_finite W.a₂)).union
    (bad_reduction_set_finite W.a₃)).union ((bad_reduction_set_finite W.a₄).union
    (bad_reduction_set_finite W.a₆))).subset fun v boolean_component_weight ↦ ?_
  simp only [Set.mem_ofPred_eq, minimal_at_v, not_and_or] at boolean_component_weight
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

private lemma good_place_invariants_zero {W : WeierstrassCurve F} {v : HeightOneSpectrum (𝓞 F)}
    (hΔ : W.Δ ≠ 0) (h_c_sq_bound : W.c₄ ≠ 0) (h_c6_eq : W.c₆ ≠ 0) (boolean_component_weight : v ∉ bad_set_of_curve W) :
    reduction_level v W = 0 ∧ local_deficiency v (1728 : F) = 0 ∧ local_height_bound_valuation_height_bounds_5 v W = 0 := by
  simp only [bad_set_of_curve, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at boolean_component_weight
  obtain ⟨⟨⟨⟨hW, h_valuation_eq_2⟩, h_four_le_v⟩, le_self_pow_six⟩, h_weight_bound_2⟩ := boolean_component_weight
  have hn := good_reduction_w_zero hW h_valuation_eq_2
  have h_1728_ne_zero := valuation_one_implies_w_zero v (by norm_num) h_weight_bound_2
  have h_w_zero := valuation_one_implies_w_zero v hΔ h_valuation_eq_2
  have val_one_implies_zero := valuation_one_implies_w_zero v h_c_sq_bound h_four_le_v
  have h_val_one_implies_w_zero := valuation_one_implies_w_zero v h_c6_eq le_self_pow_six
  refine ⟨hn, h_1728_ne_zero, ?_⟩
  simp only [local_height_bound_valuation_height_bounds_5, adjusted_c4_valuation, adjusted_c6_valuation, normalized_valuation_delta, hn, h_1728_ne_zero, h_w_zero, val_one_implies_zero, h_val_one_implies_w_zero]
  norm_num

private lemma height_one_spectrum_sum_j_invariant :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_deficiency v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 := by
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have H_product_rule := FinitePlace.prod_eq_inv_abs_norm h_1728_ne_zero
  have hnorm : Algebra.norm ℚ (1728 : F) = 1728 ^ finrank ℚ F := by
    rw [show (1728 : F) = algebraMap ℚ F 1728 by norm_num, Algebra.norm_algebraMap]
  rw [hnorm] at H_product_rule
  have nonvanishing_log_representation := congrArg Real.log H_product_rule
  rw [Real.log_finprod (f := fun w : FinitePlace F ↦ w (1728 : F))
    fun w ↦ FinitePlace.pos_iff.2 h_1728_ne_zero] at nonvanishing_log_representation
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk v (1728 : F)) =
      ∑ᶠ w : FinitePlace F, log (w (1728 : F)) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log (w (1728 : F)))
  rw [← h1] at nonvanishing_log_representation
  have h2 : ∀ v : HeightOneSpectrum (𝓞 F), (local_deficiency v (1728 : F) : ℝ) *
      log (Ideal.absNorm v.asIdeal) = -log (FinitePlace.mk v (1728 : F)) := by
    intro v
    rw [log_finite_place_mk_valuation_height_bounds_5 v h_1728_ne_zero]
    ring
  simp_rw [h2]
  rw [finsum_neg_distrib, nonvanishing_log_representation]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_inv, Real.log_pow]
  ring

end Finite

private lemma embeddings_sum_eq_infinite_places_sum (f : ℝ → ℝ) (y : F) :
    ∑ σ : F →+* ℂ, f ‖σ y‖ = ∑ w : InfinitePlace F, (w.mult : ℝ) * f (w y) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun φ ↦ InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ f (w y)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  obtain rfl := (Finset.mem_filter.1 hφ).2
  rfl

private lemma weierstrass_curve_height_bound_valuation_height_bounds_5_2 (W : WeierstrassCurve F) :
    ∑ σ : F →+* ℂ, log (max 1 ‖σ (j_invariant_variant W)‖) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w (j_invariant_variant W / 1728)) +
        finrank ℚ F * log 1728 := by
  rw [← embeddings_sum_eq_infinite_places_sum (fun t ↦ posLog t)]
  have h : ∀ σ : F →+* ℂ, log (max 1 ‖σ (j_invariant_variant W)‖) ≤ log 1728 + posLog ‖σ (j_invariant_variant W / 1728)‖ := by
    intro σ
    have e : j_invariant_variant W = 1728 * (j_invariant_variant W / 1728) := by
      rw [mul_div_cancel₀ _ (by norm_num)]
    rw [← Real.posLog_eq_log_max_one (norm_nonneg _), e, map_mul, norm_mul, map_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (1728 : F) ≠ 0)]
    calc posLog (‖(1728 : ℂ)‖ * ‖σ (j_invariant_variant W / 1728)‖)
        ≤ posLog ‖(1728 : ℂ)‖ + posLog ‖σ (j_invariant_variant W / 1728)‖ := Real.posLog_mul
      _ = log 1728 + posLog ‖σ (j_invariant_variant W / 1728)‖ := by
        rw [Real.posLog_eq_log (by norm_num)]
        norm_num
  calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (j_invariant_variant W)‖)
      ≤ ∑ σ : F →+* ℂ, (log 1728 + posLog ‖σ (j_invariant_variant W / 1728)‖) := Finset.sum_le_sum fun σ _ ↦ h σ
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
        nsmul_eq_mul]
      ring

theorem conjecture_height_spectrum_formula_valuation_height_bounds_5_3 : conjecture_height_spectrum_formula_valuation_height_bounds_5_2 := by
  intro F _ _ W hΔ h_c_sq_bound h_c6_eq
  set x := j_invariant_variant W / 1728 with hx
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hS := bad_set_finite_valuation_height_bounds_5 hΔ h_c_sq_bound h_c6_eq
  have hsub : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v, v ∉ bad_set_of_curve W → f v = 0) →
      (Function.support f).Finite := fun f hf ↦
    hS.subset fun v boolean_component_weight ↦ by_contra fun h ↦ boolean_component_weight (hf v h)
  have group_cobound_existence :
      (Function.support fun v ↦ (reduction_level v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v boolean_component_weight ↦ by simp [(good_place_invariants_zero hΔ h_c_sq_bound h_c6_eq boolean_component_weight).1]
  have h_sqrt_bound :
      (Function.support fun v ↦ (local_deficiency v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v boolean_component_weight ↦ by simp [(good_place_invariants_zero hΔ h_c_sq_bound h_c6_eq boolean_component_weight).2.1]
  have h_main_claim_3 :
      (Function.support fun v ↦ (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v boolean_component_weight ↦ by simp [(good_place_invariants_zero hΔ h_c_sq_bound h_c6_eq boolean_component_weight).2.2]
  have transcendental_implies_finite_dim := posLog_finite_place_support_finite_local_density_root_counting x
  have hloc : ∀ v, (reduction_level v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (local_deficiency v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      posLog (FinitePlace.mk v x) + (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    have hx0 : x ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero 3 h_c_sq_bound) hΔ) (by norm_num)
    rw [pos_log_finite_place_mk v hx0]
    have h := height_one_bound_inequality v hΔ h_c_sq_bound h_c6_eq
    have h_fderiv_dot := log_absNorm_pos v
    have h' : (reduction_level v W : ℝ) + (local_deficiency v (1728 : F) : ℝ) ≤
        ((max 0 (-local_deficiency v x) : ℤ) : ℝ) + (local_height_bound_valuation_height_bounds_5 v W : ℝ) := by
      exact_mod_cast h
    have key := mul_le_mul_of_nonneg_right h' h_fderiv_dot.le
    linarith [key]
  have hfin : ∑ᶠ v, (reduction_level v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ v, (local_deficiency v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ᶠ v, posLog (FinitePlace.mk v x) +
        ∑ᶠ v, (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    rw [← finsum_add_distrib group_cobound_existence h_sqrt_bound, ← finsum_add_distrib transcendental_implies_finite_dim h_main_claim_3]
    exact finsum_le_finsum (group_cobound_existence.union h_sqrt_bound |>.subset (Function.support_add _ _))
      (transcendental_implies_finite_dim.union h_main_claim_3 |>.subset (Function.support_add _ _)) hloc
  have h_1728_ne_zero : ∑ᶠ v, (local_deficiency v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 :=
    height_one_spectrum_sum_j_invariant
  have h_approx_bound_12 : logHeight₁ x = ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w x) +
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), posLog (FinitePlace.mk v x) := by
    rw [NumberField.logHeight₁_eq]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w ↦ posLog (w x))).symm
  have gauss_theta_result := weierstrass_curve_height_bound_valuation_height_bounds_5_2 W
  rw [← hx] at gauss_theta_result
  unfold faltings_height_valuation_height_bounds_5_3 naive_height ht
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [h_approx_bound_12]
  linarith

end valuation_height_bounds_4
