module
public import Proofs.binary_form_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

private lemma finrank_positive_height_bound_algebraic_independence : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem ht_nonneg_height_degree_bounds_3 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

@[simp] theorem height_zero_height_bound_algebraic_independence : ht (0 : F) = 0 := by
  simp [ht]

@[simp] theorem height_one_height_bound_algebraic_independence : ht (1 : F) = 0 := by
  simp [ht]

@[simp] theorem height_inv_eq_height_bound_algebraic_independence (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, Height.logHeight₁_inv]

@[simp] theorem height_neg_eq_height_bound_algebraic_independence (x : F) : ht (-x) = ht x := by
  rw [ht, ht, Height.logHeight₁_neg]

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem height_mul_le_add_height_bound_algebraic_independence (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← height_inv_eq_height_bound_algebraic_independence y]
  exact height_mul_le_add_height_bound_algebraic_independence x y⁻¹

theorem height_add_le_log2_add_height_bound_algebraic_independence (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd := finrank_positive_height_bound_algebraic_independence (F := F)
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem ht_sub_le (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← height_neg_eq_height_bound_algebraic_independence y]
  exact height_add_le_log2_add_height_bound_algebraic_independence x (-y)

private lemma finite_place_int_le_one_valuation_height_bounds_5 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F _ n

theorem height_int_le_natAbs_mul_log2 (n : ℤ) : ht (n : F) = Real.log (max |(n : ℝ)| 1) := by
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact finite_place_int_le_one_valuation_height_bounds_5 w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = Module.finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  simp only [hfin, finsum_zero, add_zero, InfinitePlace.map_intCast, Int.norm_eq_abs,
    Real.posLog_abs]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ finrank_positive_height_bound_algebraic_independence.ne', ← Real.posLog_abs,
    Real.posLog_eq_log_max_one (abs_nonneg _), max_comm]

theorem nonneg_valuation_height_bounds_5_2 (S : Finset (HeightOneSpectrum (𝓞 F))) : 0 ≤ sum_log_abs_norm_valuation_height_bounds_5 S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem mono_valuation_height_bounds_5 {S T : Finset (HeightOneSpectrum (𝓞 F))} (h : S ⊆ T) :
    sum_log_abs_norm_valuation_height_bounds_5 S ≤ sum_log_abs_norm_valuation_height_bounds_5 T :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

open Classical in
theorem union_le_x (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    sum_log_abs_norm_valuation_height_bounds_5 (S ∪ T) ≤ sum_log_abs_norm_valuation_height_bounds_5 S + sum_log_abs_norm_valuation_height_bounds_5 T := by
  rw [sum_log_abs_norm_valuation_height_bounds_5, sum_log_abs_norm_valuation_height_bounds_5, sum_log_abs_norm_valuation_height_bounds_5, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _)

open Classical in
noncomputable def support_finset (x : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if h : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite then h.toFinset else ∅

private lemma finite_place_mk_eq_abs_norm (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = (WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F x) : ℝ) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']

private lemma finite_place_mk_eq_one_iff (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = 1 ↔ v.valuation F x = 1 := by
  rw [finite_place_mk_eq_abs_norm, NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne']

private lemma finite_place_mk_injective_valuation_height_bounds_5 :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) :=
  fun _ _ h ↦ FinitePlace.mk_eq_iff.mp h

private lemma finite_places_nonunit_finite_valuation_height_bounds_5 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | FinitePlace.mk v x ≠ 1}.Finite :=
  Set.Finite.preimage (f := FinitePlace.mk) finite_place_mk_injective_valuation_height_bounds_5.injOn (FinitePlace.hasFiniteMulSupport hx)

private lemma valuation_nonunit_finite {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  simpa only [ne_eq, finite_place_mk_eq_one_iff] using finite_places_nonunit_finite_valuation_height_bounds_5 hx

theorem mem_support_iff_valuation_ne_one {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ support_finset x ↔ v.valuation F x ≠ 1 := by
  simp only [support_finset, valuation_nonunit_finite hx, ↓reduceDIte,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma exists_finite_place_below_one_at_prime (p : ℕ) (hp : 2 ≤ p) :
    ∃ w : FinitePlace F, w (p : F) < 1 := by
  by_contra! h
  have h1 (w : FinitePlace F) : w (p : F) = 1 :=
    le_antisymm (by simpa using finite_place_int_le_one_valuation_height_bounds_5 w p) (h w)
  have H_product_rule := prod_abs_eq_one (K := F) (x := (p : F)) (by exact_mod_cast (by omega : p ≠ 0))
  rw [finprod_eq_one_of_forall_eq_one h1, mul_one] at H_product_rule
  simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    at H_product_rule
  have : (1 : ℝ) < (p : ℝ) ^ Module.finrank ℚ F :=
    one_lt_pow₀ (by exact_mod_cast hp) Module.finrank_pos.ne'
  linarith

private lemma height_one_spectrum_infinite_valuation_height_bounds_5 : Infinite (HeightOneSpectrum (𝓞 F)) := by
  choose w hw using fun p : Nat.Primes ↦ exists_finite_place_below_one_at_prime (F := F) p p.2.two_le
  refine Infinite.of_injective (fun p ↦ (w p).maximalIdeal) fun p q hpq ↦ ?_
  have hw' : w p = w q := FinitePlace.maximalIdeal_injective hpq
  by_contra kernel_nonzero
  obtain ⟨a, b, hab⟩ : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes p.2 q.2).mpr fun h ↦ kernel_nonzero (Subtype.ext h))
  have h1 : ((a * p + b * q : ℤ) : F) = 1 := by rw [hab, Int.cast_one]
  have key : w p ((a * p + b * q : ℤ) : F) < 1 := by
    push_cast
    refine lt_of_le_of_lt (FinitePlace.add_le _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (finite_place_int_le_one_valuation_height_bounds_5 _ a)).trans_lt
        (hw p)
    · rw [map_mul, hw']
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (finite_place_int_le_one_valuation_height_bounds_5 _ b)).trans_lt
        (hw q)
  rw [h1, map_one] at key
  exact lt_irrefl _ key

private lemma support_of_zero_empty : support_finset (0 : F) = ∅ := by
  have := height_one_spectrum_infinite_valuation_height_bounds_5 (F := F)
  have hinf : ¬ {v : HeightOneSpectrum (𝓞 F) | v.valuation F 0 ≠ 1}.Finite := by
    simpa using Set.infinite_univ (α := HeightOneSpectrum (𝓞 F))
  simp only [support_finset, hinf, ↓reduceDIte]

private lemma with_zero_exp_le_exp_neg_one {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

private lemma to_nnreal_exp_eq_pow {e : NNReal} (he : e ≠ 0) (k : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp k) = e ^ k := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma log_bound_from_valuation {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (boolean_component_weight : v.valuation F x ≤ WithZero.exp (-(m : ℤ))) :
    m * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have ha : 0 < FinitePlace.mk v x := FinitePlace.pos_iff.mpr hx
  have hle : FinitePlace.mk v x ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ m)⁻¹ := by
    rw [finite_place_mk_eq_abs_norm]
    have := (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone boolean_component_weight
    rw [to_nnreal_exp_eq_pow] at this
    have := NNReal.coe_le_coe.mpr this
    simpa [zpow_neg, zpow_natCast] using this
  have mem_adjoin_inverse_eval : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ m := by positivity
  have independent_on_Z : (Ideal.absNorm v.asIdeal : ℝ) ^ m ≤ (FinitePlace.mk v x)⁻¹ :=
    (le_inv_comm₀ ha mem_adjoin_inverse_eval).mp hle
  rw [map_inv₀, ← Real.log_pow]
  exact (Real.log_le_log mem_adjoin_inverse_eval independent_on_Z).trans (le_max_right _ _)

private lemma sum_pos_log_le_log_height_valuation_height_bounds_5 (y : F) (hy : y ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ T, Real.posLog (FinitePlace.mk v y) ≤ Height.logHeight₁ y := by
  classical
  have hfin := finite_places_nonunit_finite_valuation_height_bounds_5 hy
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦ Real.posLog (FinitePlace.mk v y))
      ⊆ ↑(T ∪ hfin.toFinset) := by
    intro v boolean_component_weight
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    intro h1
    exact boolean_component_weight (by simp only [h1, Real.posLog_one])
  have bilinear_form_sub_left : ∑ᶠ w : FinitePlace F, Real.posLog (w y) =
      ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_eq_sum_of_support_subset _ hsupp
  rw [NumberField.logHeight₁_eq]
  calc ∑ v ∈ T, Real.posLog (FinitePlace.mk v y)
      ≤ ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ Real.posLog_nonneg
    _ = ∑ᶠ w : FinitePlace F, Real.posLog (w y) := bilinear_form_sub_left.symm
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

theorem card_support_times_m_le_height {x : F} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ)
    (hT : ∀ v ∈ T, v.valuation F x ≤ WithZero.exp (-(m : ℤ))) : m * sum_log_abs_norm_valuation_height_bounds_5 T ≤ ht x := by
  rw [sum_log_abs_norm_valuation_height_bounds_5, ht, ← Height.logHeight₁_inv, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun v boolean_component_weight ↦ log_bound_from_valuation hx v m (hT v boolean_component_weight)).trans
    (sum_pos_log_le_log_height_valuation_height_bounds_5 x⁻¹ (inv_ne_zero hx) T)

theorem support_sum_le_two_height (x : F) : sum_log_abs_norm_valuation_height_bounds_5 (support_finset x) ≤ 2 * ht x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp [support_of_zero_empty, sum_log_abs_norm_valuation_height_bounds_5]
  set Z := (support_finset x).filter (fun v ↦ v.valuation F x < 1)
  set P := (support_finset x).filter (fun v ↦ ¬ v.valuation F x < 1)
  have morphism_evaluation_at_points : (1 : ℕ) * sum_log_abs_norm_valuation_height_bounds_5 Z ≤ ht x := by
    refine card_support_times_m_le_height hx Z 1 fun v boolean_component_weight ↦ ?_
    exact with_zero_exp_le_exp_neg_one (by simpa using hx) (Finset.mem_filter.mp boolean_component_weight).2
  have hP : (1 : ℕ) * sum_log_abs_norm_valuation_height_bounds_5 P ≤ ht x⁻¹ := by
    refine card_support_times_m_le_height (inv_ne_zero hx) P 1 fun v boolean_component_weight ↦ ?_
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp boolean_component_weight
    have kernel_nonzero := (mem_support_iff_valuation_ne_one hx).mp hs
    have hgt : 1 < v.valuation F x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm kernel_nonzero)
    refine with_zero_exp_le_exp_neg_one (by simpa using hx) ?_
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  rw [height_inv_eq_height_bound_algebraic_independence] at hP
  have hu := union_le_x Z P
  rw [Finset.filter_union_filter_not_eq] at hu
  push_cast at morphism_evaluation_at_points hP
  linarith

theorem integral_outside_set.support_power_descends {S : Finset (HeightOneSpectrum (𝓞 F))} {y : F} {n : ℕ} (hn : 0 < n)
    (h : integral_outside_set S (y ^ n)) : integral_outside_set S y := by
  intro v boolean_component_weight
  have := h v boolean_component_weight
  rw [map_pow] at this
  exact (pow_le_one_iff hn.ne').mp this

end valuation_height_bounds_4
