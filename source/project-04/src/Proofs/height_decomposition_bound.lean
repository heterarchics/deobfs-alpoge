import Proofs.cross_ratio_weight_product

set_option autoImplicit false

noncomputable section
namespace height_comparison_framework.extended_scheme_height_properties
open Finset Real NumberField Height Module Filter

variable {F : Type} [Field F] [NumberField F] {r m : ℕ}

open Classical in
def height_correction_term_height_bound_auxiliary (z : Fin (m + 3) → F) (a : InfinitePlace F → Fin m → Fin (m + 3))
    (b : FinitePlace F → Fin m → Fin (m + 3)) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * log (v (∏ k, (z (trdeg_eq_via_adjoin_embedding k) - z (a v k)))⁻¹) +
    ∑ᶠ w : FinitePlace F, (log (w (∏ k, (z (trdeg_eq_via_adjoin_embedding k) - z (b w k)))⁻¹) -
      if ∃ k, w (z (trdeg_eq_via_adjoin_embedding k) - z (b w k)) ≠ 1 then log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

theorem log_absnorm_le_log_abs (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ |log (w x)| := by
  have fatou_component : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  obtain ⟨e, he⟩ : ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ e :=
    ⟨(WithZero.unzero fatou_component).toAdd, by
      rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ fatou_component,
        NNReal.coe_zpow, NNReal.coe_natCast]⟩
  have he0 : e ≠ 0 := fun h0 => h (by rw [he, h0, zpow_zero])
  have h1 : (1 : ℝ) ≤ |(e : ℝ)| := by exact_mod_cast Int.one_le_abs he0
  rw [he, log_zpow, abs_mul, abs_of_nonneg (log_natCast_nonneg _)]
  exact le_mul_of_one_le_left (log_natCast_nonneg _) h1

theorem units_at_almost_all_finite_places {ι : Type} [Finite ι] (x : ι → F) :
    ∀ᶠ w : FinitePlace F in cofinite, ∀ i, x i ≠ 0 → w (x i) = 1 := by
  refine eventually_all.2 fun i => ?_
  by_cases h : x i = 0
  · exact .of_forall fun _ h' => absurd h h'
  · exact (eventually_cofinite.2 (FinitePlace.hasFiniteMulSupport h)).mono fun _ hw _ => hw

theorem logHeight_formula {ι : Type} [Finite ι] [Nonempty ι] {x : ι → F} (hx : ∀ i, x i ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w ∉ S, ∀ i, w (x i) = 1) :
    logHeight x = ∑ v : InfinitePlace F, v.mult * log (⨆ i, v (x i)) + ∑ w ∈ S, log (⨆ i, w (x i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hinf : ∀ v : InfinitePlace F, 0 < ⨆ i, v (x i) := fun v =>
    (v.pos_iff.2 (hx i₀)).trans_le (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i₀)
  have hfin : ∀ w : FinitePlace F, 0 < ⨆ i, w (x i) := fun w =>
    (FinitePlace.pos_iff.2 (hx i₀)).trans_le (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) i₀)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq fun h => hx i₀ (congrFun h i₀),
    finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
    log_mul (prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hinf v).ne') (prod_ne_zero_iff.2 fun w _ => (hfin w).ne'),
    log_prod (fun v _ => pow_ne_zero _ (hinf v).ne'), log_prod (fun w _ => (hfin w).ne')]
  · simp only [log_pow]
  · intro w hw
    by_contra w_in_s
    exact hw (by simp [hS w w_in_s])

variable {y : Fin (m + 3) → F} (hy : Function.Injective y)
include hy

omit [NumberField F] in
theorem local_height_inequality_height_bound_auxiliary (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (v : AbsoluteValue F ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (fatou_component : ∀ a b, v (a + b) ≤ exp κ * max (v a) (v b)) :
    ∃ p : Fin m → Fin (m + 3), (∀ k, p k < trdeg_eq_via_adjoin_embedding k ∧ cross_mul_eq y (trdeg_eq_via_adjoin_embedding k) - cross_mul_eq y (p k) ≠ 0) ∧
      ∀ c : ℝ, (c ≤ 0 ∨ ∃ k, c ≤ |log (v (cross_mul_eq y (trdeg_eq_via_adjoin_embedding k) - cross_mul_eq y (p k)))|) →
        (r - 1) * log (⨆ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), v (paired_difference_product y τ)) ≤
          3 * log (⨆ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), v (ordered_pair_difference_product y τ)) + (r - 1) * log (v (action_2 y)) +
            (r - 1) * (log (v (∏ k, (cross_mul_eq y (trdeg_eq_via_adjoin_embedding k) - cross_mul_eq y (p k)))⁻¹) - c) + 32 * r ^ 4 * κ := by
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  obtain ⟨p, τ₀, hp, h⟩ := main_inequality_bound_height_bound_auxiliary hy hr τ₁ v hκ fatou_component
  have kernel_nonzero : ∀ k, cross_mul_eq y (trdeg_eq_via_adjoin_embedding k) - cross_mul_eq y (p k) ≠ 0 := fun k =>
    weight_difference_nonzero hy (Fin.succ_ne_zero k.succ.succ) (hp k).1 (hp k).2.ne'
  refine ⟨p, fun k => ⟨(hp k).2, kernel_nonzero k⟩, fun c hc => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_eq_ciSup_of_finite (f := fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => v (paired_difference_product y τ))
  have h0 := log_le_log (v.pos (second_discriminant_nonzero hy τ₀))
    (le_ciSup (f := fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => v (ordered_pair_difference_product y τ)) (Finite.bddAbove_range _) τ₀)
  rw [← hτ, map_inv₀, log_inv, map_prod, log_prod fun k _ => v.ne_zero (kernel_nonzero k)]
  linarith [h τ c hc]

theorem global_height_inequality (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) :
    ∃ (a : InfinitePlace F → Fin m → Fin (m + 3)) (b : FinitePlace F → Fin m → Fin (m + 3)),
      (∀ v k, a v k < trdeg_eq_via_adjoin_embedding k ∧ cross_mul_eq y (trdeg_eq_via_adjoin_embedding k) - cross_mul_eq y (a v k) ≠ 0) ∧
      (∀ w k, b w k < trdeg_eq_via_adjoin_embedding k ∧ cross_mul_eq y (trdeg_eq_via_adjoin_embedding k) - cross_mul_eq y (b w k) ≠ 0) ∧
      (r - 1) * logHeight (paired_difference_product (r := r) y) ≤ 3 * logHeight (ordered_pair_difference_product (r := r) y) + (r - 1) * height_correction_term_height_bound_auxiliary (cross_mul_eq y) a b +
        finrank ℚ F * (32 * r ^ 4) := by
  classical
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  choose a ha hA using fun v : InfinitePlace F => local_height_inequality_height_bound_auxiliary hy hr τ₁ v.1 zero_le_one fun s t => by
    have h1 := add_one_le_exp (1 : ℝ)
    have h2 := le_max_left (v.1 s) (v.1 t)
    have h3 := le_max_right (v.1 s) (v.1 t)
    nlinarith [v.1.add_le s t, v.1.nonneg s]
  choose b hb hB using fun w : FinitePlace F => local_height_inequality_height_bound_auxiliary hy hr τ₁ w.1 le_rfl fun s t => by
    rw [exp_zero, one_mul]
    exact w.add_le s t
  refine ⟨a, b, ha, hb, ?_⟩
  have aeval_height_bound_height_valuation_bounds := eventually_cofinite.1 (((units_at_almost_all_finite_places (paired_difference_product (r := r) y)).and (units_at_almost_all_finite_places (ordered_pair_difference_product (r := r) y))).and
    ((units_at_almost_all_finite_places fun _ : Unit => action_2 y).and
      (units_at_almost_all_finite_places fun q : Fin (m + 3) × Fin (m + 3) => cross_mul_eq y q.1 - cross_mul_eq y q.2)))
  set S := aeval_height_bound_height_valuation_bounds.toFinset with h_s_def_3
  have hS := fun w (hw : w ∉ S) => not_not.1 (aeval_height_bound_height_valuation_bounds.mem_toFinset.not.1 hw)
  have hM := logHeight_formula (discriminant_nonzero_height_bound_auxiliary hy (r := r)) S fun w hw τ => (hS w hw).1.1 τ (discriminant_nonzero_height_bound_auxiliary hy τ)
  have hH := logHeight_formula (second_discriminant_nonzero hy (r := r)) S fun w hw τ => (hS w hw).1.2 τ (second_discriminant_nonzero hy τ)
  have hξ := logHeight_formula (x := fun _ : Unit => action_2 y) (fun _ => normalized_weight_product_nonzero hy) S
    fun w hw u => (hS w hw).2.1 u (normalized_weight_product_nonzero hy)
  rw [logHeight_eq_zero_of_subsingleton] at hξ
  simp only [ciSup_const] at hξ
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 := sum_le_sum fun (v : InfinitePlace F) (_ : v ∈ univ) =>
    mul_le_mul_of_nonneg_left (hA v 0 (.inl le_rfl)) (Nat.cast_nonneg v.mult)
  have h2 := sum_le_sum fun (w : FinitePlace F) (_ : w ∈ S) => hB w
    (if ∃ k, w (cross_mul_eq y (trdeg_eq_via_adjoin_embedding k) - cross_mul_eq y (b w k)) ≠ 1 then log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) (by
      split_ifs with h
      · obtain ⟨k, hk⟩ := h
        exact .inr ⟨k, log_absnorm_le_log_abs w (hb w k).2 hk⟩
      · exact .inl le_rfl)
  rw [height_correction_term_height_bound_auxiliary, finsum_eq_sum_of_support_subset _ (s := S) fun w hw => by
    by_contra w_in_s
    have hu := fun k => (hS w w_in_s).2.2 (trdeg_eq_via_adjoin_embedding k, b w k) (hb w k).2
    exact hw (by simp [map_prod, hu]), hM, hH, ← hd]
  simp only [← InfinitePlace.coe_apply, ← FinitePlace.coe_apply, sub_zero, mul_one, mul_zero, add_zero, mul_add,
    mul_left_comm (InfinitePlace.mult _ : ℝ), sum_add_distrib, ← mul_sum, ← sum_mul] at h1 h2
  have h3 := congrArg (((r : ℝ) - 1) * ·) hξ
  simp only [mul_add, mul_zero] at h3 ⊢
  linarith

theorem coordinate_height_le_log_height (hr : 2 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (k : Fin m) :
    logHeight₁ (cross_mul_eq y (trdeg_eq_via_adjoin_embedding k)) ≤ logHeight (paired_difference_product (r := r) y) := by
  obtain ⟨s, t, hst⟩ : ∃ s t : Fin r, s ≠ t := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hf : Function.Injective (![.inl s, .inr s, .inl t, .inr t] : Fin 4 → Fin r ⊕ Fin r) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hg : Function.Injective (![trdeg_eq_via_adjoin_embedding k, 1, 2, 0] : Fin 4 → Fin (m + 3)) := by
    have fatou_component : Fin.val ∘ (![trdeg_eq_via_adjoin_embedding k, 1, 2, 0] : Fin 4 → Fin (m + 3)) = ![k.val + 3, 1, 2, 0] := by
      funext i
      fin_cases i
      exacts [rfl, Fin.val_one _, Fin.val_two, rfl]
    refine .of_comp (f := Fin.val) (fatou_component ▸ fun i j h => ?_)
    fin_cases i <;> fin_cases j <;> first | rfl | simp at h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (τ₁.injective.comp hf) hg
  set τ := τ₁.trans σ with hτ
  have e0 : τ (.inl s) = trdeg_eq_via_adjoin_embedding k := hσ 0
  have e1 : τ (.inr s) = 1 := hσ 1
  have e2 : τ (.inl t) = 2 := hσ 2
  have eval_rename_sum_inr_eq_aeval_map : τ (.inr t) = 0 := hσ 3
  clear_value τ
  set τ' := (Equiv.swap (.inr s) (.inr t)).trans τ with hτ'
  have hq : paired_difference_product y τ / paired_difference_product y τ' = cross_mul_eq y (trdeg_eq_via_adjoin_embedding k) := by
    rw [paired_difference_product, paired_difference_product, ← prod_div_distrib, Fintype.prod_eq_mul s t hst fun x hx => ?_]
    · simp only [hτ', Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr, e0, e1, e2, eval_rename_sum_inr_eq_aeval_map]
      rw [cross_mul_eq, div_mul_div_comm]
    · simp only [hτ', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne hx.1) (Sum.inr_injective.ne hx.2)]
      exact div_self (paired_nodes_differ hy τ x)
  have h : ![paired_difference_product y τ / paired_difference_product y τ', 1] = (paired_difference_product y τ')⁻¹ • (paired_difference_product y ∘ ![τ, τ']) := by
    funext j
    fin_cases j
    · simp [div_eq_inv_mul]
    · simp [discriminant_nonzero_height_bound_auxiliary hy τ']
  rw [← hq, logHeight₁_eq_logHeight, h, logHeight_smul_eq_logHeight _ (inv_ne_zero (discriminant_nonzero_height_bound_auxiliary hy τ'))]
  exact logHeight_comp_le _ _

end height_comparison_framework.extended_scheme_height_properties
