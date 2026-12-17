module
public import Proofs.perturbed_variable_systems
import Proofs.height_finite_place_bounds
import Proofs.absval_poly_eval_bound
import Proofs.finite_place_log_support

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_interpolation_setup.derivation_interpolation_data
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private lemma nonarchimedean_sum_bound_height_bounds_finite_places {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma unit_adjustment_nonarchimedean {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
    (hq : abv q ≤ 1) :
    ∃ β : Bool, (bif β then 1 + q else q) ≠ 0 ∧ abv (bif β then 1 + q else q) ≤ 2 ∧
      (IsNonarchimedean abv → abv (bif β then 1 + q else q) = 1) := by
  by_cases h : abv q = 1
  · refine ⟨false, fun h0 => ?_, by norm_num [h], fun _ => h⟩
    simp only [Bool.cond_false] at h0
    simp [h0] at h
  · have hlt : abv q < 1 := hq.lt_of_ne h
    refine ⟨true, fun h0 => ?_, ?_, fun hna => ?_⟩
    · simp only [Bool.cond_true] at h0
      have integral_valued_implies_bounded_denominator : q = -1 := by linear_combination h0
      simp [integral_valued_implies_bounded_denominator] at h
    · simp only [Bool.cond_true]
      calc abv (1 + q) ≤ abv 1 + abv q := abv.add_le _ _
        _ ≤ 2 := by rw [map_one]; linarith
    · simp only [Bool.cond_true]
      refine le_antisymm ((hna 1 q).trans (by rw [map_one]; exact max_le le_rfl hq)) ?_
      refine le_of_not_gt fun hgt => ?_
      have h1 := hna (1 + q) (-q)
      rw [show 1 + q + -q = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hgt hlt).not_ge h1

private lemma exists_max_with_property {F : Type} [Field F] {r : ℕ} (abv : AbsoluteValue F ℝ) (x : Fin (r + 1) → F)
    (o : Fin (r + 1)) (hxo : x o = 1) : ∃ b, x b ≠ 0 ∧ ∀ l, abv (x l) ≤ abv (x b) := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => abv (x l)) Finset.univ_nonempty
  refine ⟨b, fun h0 => ?_, fun l => hb l (Finset.mem_univ _)⟩
  have h1 := hb o (Finset.mem_univ _)
  rw [hxo, map_one, h0, map_zero] at h1
  linarith

private lemma bounded_by_exp_sum_poslog {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (i : ι) :
    a i ≤ Real.exp (∑ j, Real.posLog (a j)) := by
  have hs : Real.posLog (a i) ≤ ∑ j, Real.posLog (a j) :=
    Finset.single_le_sum (f := fun j => Real.posLog (a j)) (fun j _ => Real.posLog_nonneg) (Finset.mem_univ i)
  rcases (ha i).eq_or_lt with h | h
  · rw [← h]; exact (Real.exp_pos _).le
  · calc a i = Real.exp (Real.log (a i)) := (Real.exp_log h).symm
      _ ≤ Real.exp (∑ j, Real.posLog (a j)) :=
        Real.exp_le_exp.2 ((le_max_right 0 (Real.log (a i))).trans hs)

private lemma log_height_one_decomposition_perturbed_variable_systems {F : Type} [Field F] [NumberField F] (z : F)
    (S : Finset (FinitePlace F)) (h : ∀ w ∉ S, Real.posLog (w z) = 0) :
    logHeight₁ z = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) + ∑ w ∈ S, Real.posLog (w z) := by
  rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset (s := S) _ (fun w hw => by
    by_contra h'
    exact hw (h w h'))]

private lemma log_height_one_nonneg {F : Type} [Field F] [NumberField F] (z : F) : 0 ≤ logHeight₁ z := by
  rw [NumberField.logHeight₁_eq]
  exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
    (finsum_nonneg fun w => Real.posLog_nonneg)

private lemma finite_sum_le_log_height_one {F : Type} [Field F] [NumberField F] (z : F)
    (S : Finset (FinitePlace F)) (h : ∀ w ∉ S, Real.posLog (w z) = 0) :
    ∑ w ∈ S, Real.posLog (w z) ≤ logHeight₁ z := by
  rw [log_height_one_decomposition_perturbed_variable_systems z S h]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private lemma log_height_one_sum_decomposition {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] (c : ι → F)
    (S : Finset (FinitePlace F)) (h : ∀ w ∉ S, ∀ j, Real.posLog (w (c j)) = 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.posLog (v (c j)) + ∑ w ∈ S, ∑ j, Real.posLog (w (c j)) =
      ∑ j, logHeight₁ (c j) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (log_height_one_decomposition_perturbed_variable_systems _ _ fun w hw => h w hw j).symm

private lemma finite_place_log_bound_perturbed_variable_systems {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (c : ι → F) (hc : ∀ j, c j ≠ 0) (V : Finset (FinitePlace F)) (D : FinitePlace F → Prop)
    (inst : DecidablePred D) (hD : ∀ w, D w → w ∈ V ∨ ∃ j, w (c j) ≠ 1) :
    ∑ᶠ w : FinitePlace F, @ite _ (D w) (inst w) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 ≤
      ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + 2 * ∑ j, logHeight₁ (c j) := by
  classical
  have hE : (⋃ j, (Function.support (fun w : FinitePlace F => Real.posLog (w (c j))) ∪
      Function.support (fun w : FinitePlace F => Real.posLog (w (c j)⁻¹)))).Finite :=
    Set.finite_iUnion fun j => (valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.support_poslog_finite _).union
      (valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.support_poslog_finite _)
  set S := V ∪ hE.toFinset
  have hout : ∀ w ∉ S, w ∉ V ∧ ∀ j, Real.posLog (w (c j)) = 0 ∧ Real.posLog (w (c j)⁻¹) = 0 := by
    intro w hw
    refine ⟨fun h => hw (Finset.mem_union_left _ h), fun j => ?_⟩
    have h' : w ∉ hE.toFinset := fun h => hw (Finset.mem_union_right _ h)
    rw [Set.Finite.mem_toFinset] at h'
    simp only [Set.mem_iUnion, Set.mem_union, Function.mem_support, not_exists, not_or, not_not] at h'
    exact h' j
  have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  set G : FinitePlace F → ℝ := fun w => (if w ∈ V then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
    ∑ j, (Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹)) with hG
  have h_height_nonneg : ∀ (j : ι) (w : FinitePlace F), 0 ≤ Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹) := fun _ _ =>
    add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  have existence_special_eigenvector : ∀ w, @ite _ (D w) (inst w) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 ≤ G w := by
    intro w
    have hsum := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h_height_nonneg j w
    by_cases h_denominator_bound : D w
    · rw [if_pos h_denominator_bound]
      rcases hD w h_denominator_bound with hV | ⟨j, hj⟩
      · simp only [hG, if_pos hV]
        linarith
      · have hj' : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
            Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹) := by
          rcases lt_or_gt_of_ne hj with hlt | hgt
          · have h1 : 1 < w (c j)⁻¹ := by
              rw [map_inv₀]
              exact (one_lt_inv₀ ((FinitePlace.pos_iff (w := w)).2 (hc j))).2 hlt
            have h2 := valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.finite_place_log_bound_above w h1
            have h3 : Real.log (w (c j)⁻¹) ≤ Real.posLog (w (c j)⁻¹) := le_max_right _ _
            have h4 : 0 ≤ Real.posLog (w (c j)) := Real.posLog_nonneg
            linarith
          · have h2 := valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.finite_place_log_bound_above w hgt
            have h3 : Real.log (w (c j)) ≤ Real.posLog (w (c j)) := le_max_right _ _
            have h4 : 0 ≤ Real.posLog (w (c j)⁻¹) := Real.posLog_nonneg
            linarith
        have hsj := Finset.single_le_sum (f := fun j => Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹))
          (fun j _ => h_height_nonneg j w) (Finset.mem_univ j)
        have hV0 : 0 ≤ (if w ∈ V then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
          split_ifs
          · exact hN w
          · exact le_rfl
        simp only [hG]
        linarith
    · rw [if_neg h_denominator_bound]
      have hV0 : 0 ≤ (if w ∈ V then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact hN w
        · exact le_rfl
      simp only [hG]
      linarith
  have h_val_eq_one_4 : ∀ w ∉ S, G w = 0 := by
    intro w hw
    obtain ⟨hwV, hj⟩ := hout w hw
    simp only [hG, if_neg hwV, zero_add]
    exact Finset.sum_eq_zero fun j _ => by rw [(hj j).1, (hj j).2, add_zero]
  have hnn : ∀ w, 0 ≤ @ite _ (D w) (inst w) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
    intro w
    split_ifs
    · exact hN w
    · exact le_rfl
  rw [finsum_eq_sum_of_support_subset (s := S) _ (fun w hw => by
    by_contra h'
    have h1 := existence_special_eigenvector w
    rw [h_val_eq_one_4 w h'] at h1
    exact hw (le_antisymm h1 (hnn w)))]
  refine (Finset.sum_le_sum fun w _ => existence_special_eigenvector w).trans ?_
  simp only [hG]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left,
    Finset.sum_comm, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_add_distrib, two_mul]
  refine add_le_add (finite_sum_le_log_height_one _ S fun w hw => (hout w hw).2 j |>.1) ?_
  rw [← logHeight₁_inv (c j)]
  exact finite_sum_le_log_height_one _ S fun w hw => (hout w hw).2 j |>.2

private lemma exp_polynomial_inequality (r g n : ℕ) (hr : r + 1 ≤ g) (S : ℝ) :
    (((r : ℝ) + 1) * 2 ^ (g + 1) * Real.exp S ^ g) ^ n ≤ Real.exp (n * (2 * g + 1) + g * n * S) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2g : (2 : ℝ) ^ (g + 1) ≤ Real.exp ((g : ℝ) + 1) := by
    calc (2 : ℝ) ^ (g + 1) ≤ Real.exp 1 ^ (g + 1) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((g : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hr1 : (r : ℝ) + 1 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have place_log_norm_eq : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr
  have h0 : ((r : ℝ) + 1) * 2 ^ (g + 1) ≤ Real.exp (2 * g + 1) := by
    calc ((r : ℝ) + 1) * 2 ^ (g + 1) ≤ Real.exp r * Real.exp ((g : ℝ) + 1) :=
          mul_le_mul hr1 h2g (by positivity) (Real.exp_pos _).le
      _ = Real.exp (r + (g + 1)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * g + 1) := Real.exp_le_exp.2 (by linarith)
  have hE : Real.exp (n * (2 * g + 1) + g * n * S) = (Real.exp (2 * g + 1) * Real.exp S ^ g) ^ n := by
    rw [← Real.exp_nat_mul S g, ← Real.exp_add, ← Real.exp_nat_mul]
    ring_nf
  rw [hE]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h0 (by positivity)) _

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : derivation_interpolation_data r p γ K)

private theorem auxiliary_bound_with_absolute_value (hq : ∀ i b l, bounded_height_number_field_structure g (X.q i b l)) {F : Type} [Field F]
    (abv : AbsoluteValue F ℝ) (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (hxb : x b ≠ 0)
    (hb : ∀ l, abv (x l) ≤ abv (x b)) (hΛ : ∀ l ∈ X.Λ b, x l ≠ 0) {M : ℝ} (hM : 1 ≤ M)
    (hcM : ∀ j, abv (c j) ≤ M) (y : Option X.T → F) (hy0 : y none ≠ 0)
    (alg_hom_rename : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)) → F)
    (fiber_product_construction : ∀ ε s, y s = ∑ φ : X.T → Fin (r + 1),
      (∏ t, X.generic_coeff_eval c x b (X.J s t) (φ t) * X.generic_masked_perturbed_ratio x b ε (φ t)) * alg_hom_rename (b, ε, φ)) :
    ∃ (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)), alg_hom_rename (b, ε, φ) ≠ 0 ∧ (∀ l, X.generic_perturbed_ratio x b ε l ≠ 0) ∧
      (IsNonarchimedean abv → ∀ l ∉ X.Λ b, abv (X.generic_perturbed_ratio x b ε l) = 1) ∧
      ∀ s, abv (y s) ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T * abv (alg_hom_rename (b, ε, φ)) ∧
        (IsNonarchimedean abv → abv (y s) ≤ M ^ (g * Fintype.card X.T) * abv (alg_hom_rename (b, ε, φ))) := by
  classical
  have omega1_relation : 0 ≤ M := zero_le_one.trans hM
  have h_abv_pos : 0 < abv (x b) := abv.pos hxb
  have h_ratio_in_oval (l) : abv (generic_ratio x b l) ≤ 1 := by
    rw [generic_ratio, map_div₀, div_le_one h_abv_pos]
    exact hb l
  choose ε hε using fun l => unit_adjustment_nonarchimedean abv (h_ratio_in_oval l)
  have tuple_product_eq (l) (hl : l ∉ X.Λ b) :
      X.generic_perturbed_ratio x b ε l = bif ε l then 1 + generic_ratio x b l else generic_ratio x b l := by
    unfold generic_perturbed_ratio
    cases h : ε l <;> simp [hl]
  have h_ratio_nonzero (l) : X.generic_perturbed_ratio x b ε l ≠ 0 := by
    by_cases hl : l ∈ X.Λ b
    · have : X.generic_perturbed_ratio x b ε l = generic_ratio x b l := by simp [generic_perturbed_ratio, hl]
      rw [this, generic_ratio]
      exact div_ne_zero (hΛ l hl) hxb
    · rw [tuple_product_eq l hl]
      exact (hε l).1
  have hwt (l) : abv (X.generic_masked_perturbed_ratio x b ε l) ≤ 2 ∧ (IsNonarchimedean abv → abv (X.generic_masked_perturbed_ratio x b ε l) ≤ 1) := by
    by_cases hl : l ∈ X.Λ b
    · have : X.generic_masked_perturbed_ratio x b ε l = 1 := by simp [generic_masked_perturbed_ratio, hl]
      rw [this, map_one]
      exact ⟨by norm_num, fun _ => le_rfl⟩
    · have : X.generic_masked_perturbed_ratio x b ε l = X.generic_perturbed_ratio x b ε l := by simp [generic_masked_perturbed_ratio, hl]
      rw [this, tuple_product_eq l hl]
      exact ⟨(hε l).2.1, fun hna => ((hε l).2.2 hna).le⟩
  have co_intertwining (i l) : abv (X.generic_coeff_eval c x b i l) ≤ 2 ^ g * M ^ g ∧
      (IsNonarchimedean abv → abv (X.generic_coeff_eval c x b i l) ≤ M ^ g) := by
    have hu : ∀ a, abv (Sum.elim c (generic_ratio x b) a) ≤ M := fun a => by
      rcases a with j | l
      · exact hcM j
      · exact (h_ratio_in_oval l).trans hM
    exact ⟨valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian.aeval_bound_by_degree abv (hq i b l) _ hM hu, fun hna =>
      valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian.absval_mv_poly_eval_bound_nonarch abv hna (hq i b l) _ hM hu⟩
  obtain ⟨φm, -, h_max_ideal_prop⟩ :=
    Finset.exists_max_image Finset.univ (fun φ : X.T → Fin (r + 1) => abv (alg_hom_rename (b, ε, φ))) Finset.univ_nonempty
  have h_poly_coeff_nonneg : 0 ≤ 2 ^ (g + 1) * M ^ g := mul_nonneg (by positivity) (pow_nonneg omega1_relation _)
  have log_height_bound (s : Option X.T) (φ : X.T → Fin (r + 1)) :
      abv (∏ t, X.generic_coeff_eval c x b (X.J s t) (φ t) * X.generic_masked_perturbed_ratio x b ε (φ t)) ≤
          (2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T ∧
        (IsNonarchimedean abv → abv (∏ t, X.generic_coeff_eval c x b (X.J s t) (φ t) * X.generic_masked_perturbed_ratio x b ε (φ t)) ≤
          (M ^ g) ^ Fintype.card X.T) := by
    rw [map_prod]
    refine ⟨?_, fun hna => ?_⟩
    · calc ∏ t, abv (X.generic_coeff_eval c x b (X.J s t) (φ t) * X.generic_masked_perturbed_ratio x b ε (φ t))
            ≤ ∏ _t : X.T, 2 ^ (g + 1) * M ^ g := by
            refine Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) fun t _ => ?_
            rw [map_mul]
            calc _ ≤ 2 ^ g * M ^ g * 2 :=
                  mul_le_mul (co_intertwining _ _).1 (hwt _).1 (abv.nonneg _) (mul_nonneg (by positivity) (pow_nonneg omega1_relation _))
              _ = _ := by ring
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
    · calc ∏ t, abv (X.generic_coeff_eval c x b (X.J s t) (φ t) * X.generic_masked_perturbed_ratio x b ε (φ t))
            ≤ ∏ _t : X.T, M ^ g := by
            refine Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) fun t _ => ?_
            rw [map_mul]
            calc _ ≤ M ^ g * 1 := mul_le_mul ((co_intertwining _ _).2 hna) ((hwt _).2 hna) (abv.nonneg _) (pow_nonneg omega1_relation _)
              _ = _ := mul_one _
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  have hbound (s : Option X.T) :
      abv (y s) ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T * abv (alg_hom_rename (b, ε, φm)) ∧
        (IsNonarchimedean abv → abv (y s) ≤ M ^ (g * Fintype.card X.T) * abv (alg_hom_rename (b, ε, φm))) := by
    rw [fiber_product_construction ε s]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ ∑ φ : X.T → Fin (r + 1),
            abv ((∏ t, X.generic_coeff_eval c x b (X.J s t) (φ t) * X.generic_masked_perturbed_ratio x b ε (φ t)) * alg_hom_rename (b, ε, φ)) :=
            abv.sum_le _ _
        _ ≤ ∑ _φ : X.T → Fin (r + 1), (2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T * abv (alg_hom_rename (b, ε, φm)) := by
          refine Finset.sum_le_sum fun φ _ => ?_
          rw [map_mul]
          exact mul_le_mul (log_height_bound s φ).1 (h_max_ideal_prop φ (Finset.mem_univ _)) (abv.nonneg _) (pow_nonneg h_poly_coeff_nonneg _)
        _ = ((r + 1 : ℕ) : ℝ) ^ Fintype.card X.T * (2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T *
              abv (alg_hom_rename (b, ε, φm)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, mul_assoc]
        _ = _ := by
          push_cast
          simp only [mul_pow]
          ring
    · refine nonarchimedean_sum_bound_height_bounds_finite_places hna _ _ (mul_nonneg (pow_nonneg omega1_relation _) (abv.nonneg _))
        fun φ _ => ?_
      rw [map_mul, pow_mul]
      exact mul_le_mul ((log_height_bound s φ).2 hna) (h_max_ideal_prop φ (Finset.mem_univ _)) (abv.nonneg _)
        (pow_nonneg (pow_nonneg omega1_relation _) _)
  have index_bound : alg_hom_rename (b, ε, φm) ≠ 0 := by
    intro h0
    have h1 := (hbound none).1
    rw [h0, map_zero, mul_zero] at h1
    exact hy0 (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  have h_le_add_eq : IsNonarchimedean abv → ∀ l ∉ X.Λ b, abv (X.generic_perturbed_ratio x b ε l) = 1 := fun hna l hl => by
    rw [tuple_product_eq l hl]
    exact (hε l).2.2 hna
  exact ⟨ε, φm, index_bound, h_ratio_nonzero, h_le_add_eq, hbound⟩

theorem height_bound_main_perturbed_variable_systems {F : Type} [Field F] [NumberField F]
    (hcard : Fintype.card γ + r + p + 1 ≤ g) (hq : ∀ i b l, bounded_height_number_field_structure g (X.q i b l))
    (c : γ → F) (x : Fin (r + 1) → F) (hxo : x X.o = 1) (hΛ : ∀ b, x b ≠ 0 → ∀ l ∈ X.Λ b, x l ≠ 0)
    (hc : ∀ j : X.U, c j ≠ 0) (fs : Option X.T → F) (bilinear_form_sub_left : fs none ≠ 0)
    (alg_hom_rename : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)) → F)
    (fiber_product_construction : ∀ b, x b ≠ 0 → ∀ ε s, fs s = ∑ φ : X.T → Fin (r + 1),
      (∏ t, X.generic_coeff_eval c x b (X.J s t) (φ t) * X.generic_masked_perturbed_ratio x b ε (φ t)) * (∏ j : X.U, c j) * alg_hom_rename (b, ε, φ))
    (V : Finset (FinitePlace F)) (hV : ∀ u ∉ V, dominant_coordinate_at_place X.Λ u x) :
    ∃ (a : InfinitePlace F → Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)))
      (place_log_bound : FinitePlace F → Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1))),
      (∀ v, alg_hom_rename (a v) ≠ 0) ∧ (∀ w, alg_hom_rename (place_log_bound w) ≠ 0) ∧
      logHeight fs ≤ bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 alg_hom_rename (fun β => X.generic_perturbed_map c x β.1 β.2.1 β.2.2) a place_log_bound +
        (g + 3) ^ 3 * (finrank ℚ F : ℝ) + (g + 3) ^ 2 * ∑ j, logHeight₁ (c j) +
        ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) := by
  classical
  have hP : (∏ j : X.U, c j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hc j
  obtain ⟨y, hy⟩ : ∃ y : Option X.T → F, ∀ s, y s = (∏ j : X.U, c j)⁻¹ * fs s := ⟨_, fun _ => rfl⟩
  have h_witness_14 : logHeight y = logHeight fs := by
    have : y = (∏ j : X.U, c j)⁻¹ • fs := funext fun s => by rw [hy]; rfl
    rw [this]
    exact logHeight_smul_eq_logHeight _ (inv_ne_zero hP)
  have hy0 : y none ≠ 0 := by
    rw [hy]
    exact mul_ne_zero (inv_ne_zero hP) bilinear_form_sub_left
  have fiber_product_exists : ∀ b, x b ≠ 0 → ∀ ε s, y s = ∑ φ : X.T → Fin (r + 1),
      (∏ t, X.generic_coeff_eval c x b (X.J s t) (φ t) * X.generic_masked_perturbed_ratio x b ε (φ t)) * alg_hom_rename (b, ε, φ) := by
    intro b hb ε s
    rw [hy, fiber_product_construction b hb ε s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [show ∀ A B C : F, C⁻¹ * (A * C * B) = (C⁻¹ * C) * (A * B) from fun A B C => by ring,
      inv_mul_cancel₀ hP, one_mul]
  set n := Fintype.card X.T with hn
  have hnr : n ≤ r + 1 := by
    rw [hn, Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  have place_log_norm_eq : r + 1 ≤ g := by omega
  have hA : ∀ v : InfinitePlace F, ∃ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      alg_hom_rename β ≠ 0 ∧ ∀ s, v (y s) ≤ Real.exp (n * (2 * g + 1) + g * n * ∑ j, Real.posLog (v (c j))) * v (alg_hom_rename β) := by
    intro v
    obtain ⟨b, hxb, hb⟩ := exists_max_with_property v.1 x X.o hxo
    obtain ⟨ε, φ, hj, -, -, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := auxiliary_bound_with_absolute_value X hq v.1 c x b hxb hb (hΛ b hxb)
      (M := Real.exp (∑ j, Real.posLog (v (c j))))
      (Real.one_le_exp (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
      (fun j => bounded_by_exp_sum_poslog (fun j => v (c j)) (fun _ => apply_nonneg _ _) j) y hy0 alg_hom_rename (fiber_product_exists b hxb)
    refine ⟨(b, ε, φ), hj, fun s => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure s).1.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (exp_polynomial_inequality r g n place_log_norm_eq _) (apply_nonneg _ _)
  have hB : ∀ w : FinitePlace F, ∃ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      alg_hom_rename β ≠ 0 ∧ (∀ i, X.generic_perturbed_map c x β.1 β.2.1 β.2.2 i ≠ 0) ∧
      ((∃ i, w (X.generic_perturbed_map c x β.1 β.2.1 β.2.2 i) ≠ 1) → w ∈ V ∨ ∃ j : X.U, w (c j) ≠ 1) ∧
      ∀ s, w (y s) ≤ Real.exp (∑ j, Real.posLog (w (c j))) ^ (g * n) * w (alg_hom_rename β) := by
    intro w
    have hna : IsNonarchimedean w.1 := fun p q => FinitePlace.add_le w p q
    obtain ⟨b, hxb, hb, le_valuation_subring⟩ : ∃ b, x b ≠ 0 ∧ (∀ l, w (x l) ≤ w (x b)) ∧ (w ∉ V → X.Λ b = ∅) := by
      by_cases hw : w ∈ V
      · obtain ⟨b, hxb, hb⟩ := exists_max_with_property w.1 x X.o hxo
        exact ⟨b, hxb, hb, fun h => (h hw).elim⟩
      · obtain ⟨o', ho', h_witness_exists, hmax⟩ := hV w hw
        exact ⟨o', h_witness_exists, hmax, fun _ => ho'⟩
    obtain ⟨ε, φ, hj, kernel_nonzero, hunit, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := auxiliary_bound_with_absolute_value X hq w.1 c x b hxb hb (hΛ b hxb)
      (M := Real.exp (∑ j, Real.posLog (w (c j))))
      (Real.one_le_exp (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
      (fun j => bounded_by_exp_sum_poslog (fun j => w (c j)) (fun _ => apply_nonneg _ _) j) y hy0 alg_hom_rename (fiber_product_exists b hxb)
    refine ⟨(b, ε, φ), hj, fun i => ?_, fun ⟨i, hi⟩ => ?_, fun s => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure s).2 hna⟩
    · rcases i with j | t
      · exact hc j
      · exact kernel_nonzero (φ t)
    · by_cases hw : w ∈ V
      · exact Or.inl hw
      · right
        rcases i with j | t
        · exact ⟨j, hi⟩
        · exact (hi (hunit hna (φ t) (by rw [le_valuation_subring hw]; exact Finset.notMem_empty _))).elim
  choose a ha using hA
  choose place_log_bound hbw using hB
  have hE : (⋃ j, Function.support (fun w : FinitePlace F => Real.posLog (w (c j)))).Finite :=
    Set.finite_iUnion fun j => valuation_height_bounds_4.derivations_and_power_series_independence.algebraic_independence_bounding.support_poslog_finite_2.support_poslog_finite _
  set S := hE.toFinset
  have hout : ∀ w ∉ S, ∀ j, Real.posLog (w (c j)) = 0 := by
    intro w hw j
    by_contra h
    exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_iUnion.2 ⟨j, h⟩))
  have sum_abs_nonneg : ∀ w ∉ S, ∑ j, Real.posLog (w (c j)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun j _ => hout w hw j
  have h_mul_support : (Function.mulSupport fun w : FinitePlace F =>
      Real.exp (∑ j, Real.posLog (w (c j))) ^ (g * n)).Finite := by
    refine (Set.Finite.subset (s := (S : Set (FinitePlace F))) (Finset.finite_toSet S)) fun w hw => ?_
    by_contra h
    apply hw
    simp only [sum_abs_nonneg w h, Real.exp_zero, one_pow]
  have log_height_sum_nonneg : ∀ (ψ : AbsoluteValue F ℝ), 0 ≤ ∑ j, Real.posLog (ψ (c j)) := fun _ =>
    Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have h_weighted_homog_sum := valuation_height_bounds_4.derivation_height_main.schmidt_bunnell_jacobian.log_height_upper_bound_height_bounds_finite_places y none hy0 alg_hom_rename
    (fun β => X.generic_perturbed_map c x β.1 β.2.1 β.2.2) a place_log_bound (fun v => (ha v).1) (fun w => (hbw w).1)
    (fun w t => (hbw w).2.1 t)
    (fun v : InfinitePlace F => Real.exp (n * (2 * g + 1) + g * n * ∑ j, Real.posLog (v (c j))))
    (fun v => Real.one_le_exp (add_nonneg (by positivity) (mul_nonneg (by positivity) (log_height_sum_nonneg v.1))))
    (fun v i => (ha v).2 i)
    (fun w : FinitePlace F => Real.exp (∑ j, Real.posLog (w (c j))) ^ (g * n))
    (fun w => one_le_pow₀ (Real.one_le_exp (log_height_sum_nonneg w.1))) h_mul_support (fun w i => (hbw w).2.2.2 i)
  beta_reduce at h_weighted_homog_sum
  simp only [Real.log_exp, Real.log_pow] at h_weighted_homog_sum
  have hC := finite_place_log_bound_perturbed_variable_systems (fun j : X.U => c j) hc V
    (fun w => ∃ t, w (X.generic_perturbed_map c x (place_log_bound w).1 (place_log_bound w).2.1 (place_log_bound w).2.2 t) ≠ 1) (fun _ => Classical.propDecidable _)
    (fun w hw => (hbw w).2.2.1 hw)
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_a_exists : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((n : ℝ) * (2 * g + 1) + g * n * ∑ j, Real.posLog (v (c j))) =
      (n : ℝ) * (2 * g + 1) * finrank ℚ F +
        g * n * ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.posLog (v (c j)) := by
    rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have card_eq_sum_dep : ∑ᶠ w : FinitePlace F, ((g * n : ℕ) : ℝ) * ∑ j, Real.posLog (w (c j)) =
      g * n * ∑ w ∈ S, ∑ j, Real.posLog (w (c j)) := by
    rw [finsum_eq_sum_of_support_subset (s := S) _ (fun w hw => by
      by_contra h
      exact hw (by simp only [sum_abs_nonneg w h, mul_zero])), ← Finset.mul_sum]
    push_cast
    ring
  have hX := log_height_one_sum_decomposition c S hout
  have hU : ∑ j : X.U, logHeight₁ (c j) ≤ ∑ j, logHeight₁ (c j) := by
    rw [Finset.sum_coe_sort X.U (fun j => logHeight₁ (c j))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => log_height_one_nonneg _
  have hng : (n : ℝ) ≤ g := by exact_mod_cast hnr.trans (by omega : r + 1 ≤ g)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_alg_indep_apply : 0 ≤ ∑ j, logHeight₁ (c j) := Finset.sum_nonneg fun j _ => log_height_one_nonneg _
  have e1 : (n : ℝ) * (2 * g + 1) * finrank ℚ F ≤ (g + 3) ^ 3 * finrank ℚ F := by
    refine mul_le_mul_of_nonneg_right ?_ moller_character_formula
    have h1 : (n : ℝ) * (2 * g + 1) ≤ g * (2 * g + 1) := mul_le_mul_of_nonneg_right hng (by positivity)
    nlinarith [mul_nonneg hg0 (sq_nonneg (g : ℝ))]
  have e2 : (g : ℝ) * n * ∑ j, logHeight₁ (c j) + 2 * ∑ j, logHeight₁ (c j) ≤
      (g + 3) ^ 2 * ∑ j, logHeight₁ (c j) := by
    have h1 : (g : ℝ) * n ≤ g * g := mul_le_mul_of_nonneg_left hng hg0
    have h2 : (g : ℝ) * n + 2 ≤ (g + 3) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 h_alg_indep_apply
    linarith
  have eval_rename_sum_inr_eq_aeval_map : (g : ℝ) * n * ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.posLog (v (c j)) +
      g * n * ∑ w ∈ S, ∑ j, Real.posLog (w (c j)) = g * n * ∑ j, logHeight₁ (c j) := by
    rw [← hX]
    ring
  rw [← h_witness_14]
  refine ⟨a, place_log_bound, fun v => (ha v).1, fun w => (hbw w).1, ?_⟩
  rw [h_a_exists, card_eq_sum_dep] at h_weighted_homog_sum
  linarith

end valuation_height_bounds_4.derivation_height_main.derivation_interpolation_setup.derivation_interpolation_data
