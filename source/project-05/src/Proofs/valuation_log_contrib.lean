module
public import Proofs.squarefree_bezout_resultant

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset Real NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Height

private lemma coeff_bound_factorial (J k : ℕ) :
    |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| ≤ (J.factorial : ℤ) := by
  induction J generalizing k with
  | zero =>
    simp only [range_zero, prod_empty, Nat.factorial_zero, Nat.cast_one, coeff_one]
    split_ifs <;> simp
  | succ J ih =>
    rw [prod_range_succ, Nat.factorial_succ]
    push_cast
    cases k with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, abs_mul, abs_neg]
      have h1 := ih 0
      have h2 : |((J : ℤ))| = J := abs_of_nonneg (Nat.cast_nonneg J)
      rw [h2]
      nlinarith [abs_nonneg ((∏ i ∈ range J, (X - C (i : ℤ))).coeff 0),
        (Nat.cast_nonneg (J.factorial) : (0 : ℤ) ≤ J.factorial)]
    | succ k =>
      rw [coeff_mul_X_sub_C]
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : |((J : ℤ))| = J := abs_of_nonneg (Nat.cast_nonneg J)
      calc |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k -
            (∏ i ∈ range J, (X - C (i : ℤ))).coeff (k + 1) * (J : ℤ)|
          ≤ |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| +
            |(∏ i ∈ range J, (X - C (i : ℤ))).coeff (k + 1) * (J : ℤ)| := abs_sub _ _
        _ ≤ (J.factorial : ℤ) + (J.factorial : ℤ) * J := by
          rw [abs_mul, h3]
          exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg J))
        _ = ((J : ℤ) + 1) * J.factorial := by ring

private lemma coeff_bound_power (J k : ℕ) :
    |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| ≤ ((J ^ J : ℕ) : ℤ) :=
  (coeff_bound_factorial J k).trans (by exact_mod_cast Nat.factorial_le_pow J)

variable {K : Type} [Field K] [NumberField K]

private def neg_valuation_log_contrib (y : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if v.valuation K y < 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private def pos_valuation_log_contrib (x : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if 1 < v.valuation K x then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private lemma log_absNorm_pos (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma neg_valuation_log_contrib_nonneg (y : K) (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ neg_valuation_log_contrib y v := by
  unfold neg_valuation_log_contrib
  split_ifs
  exacts [(log_absNorm_pos v).le, le_rfl]

private lemma pos_valuation_log_contrib_nonneg (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ pos_valuation_log_contrib x v := by
  unfold pos_valuation_log_contrib
  split_ifs
  exacts [(log_absNorm_pos v).le, le_rfl]

private lemma with_zero_exp_to_nnreal_pow {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma small_valuation_log_bound (v : HeightOneSpectrum (𝓞 K)) (y : K) (k : ℕ)
    (h : WithZero.exp (k : ℤ) ≤ v.valuation K y) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y) := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hmono := (WithZeroMulInt.toNNReal_strictMono hN).monotone h
  rw [with_zero_exp_to_nnreal_pow, zpow_natCast] at hmono
  have complex_sign_to_zmod2 : (Ideal.absNorm v.asIdeal : ℝ) ^ k ≤ FinitePlace.mk v y := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    exact_mod_cast hmono
  have hN1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ k := pow_pos (zero_lt_one.trans hN1) k
  calc (k : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)
      = log ((Ideal.absNorm v.asIdeal : ℝ) ^ k) := (Real.log_pow _ k).symm
    _ ≤ log (FinitePlace.mk v y) := Real.log_le_log hpos complex_sign_to_zmod2
    _ ≤ Real.posLog (FinitePlace.mk v y) := le_max_right _ _

private lemma large_valuation_log_bound (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (k : ℕ) (h : v.valuation K y ≤ WithZero.exp (-(k : ℤ))) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  apply small_valuation_log_bound
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp] at h
  rw [map_inv₀, ← WithZero.exp_log h0, ← WithZero.exp_neg, WithZero.exp_le_exp]
  omega

private lemma neg_val_one_log_le_posLog_inv (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : v.valuation K y < 1) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have key := large_valuation_log_bound v hy 1 (by
    rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma pos_val_one_log_le_posLog (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (h : 1 < v.valuation K x) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x) := by
  have h0 : v.valuation K x ≠ 0 := ne_of_gt (zero_lt_one.trans h)
  have key := small_valuation_log_bound v x 1 (by
    rw [← WithZero.exp_log h0, WithZero.one_lt_exp_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma posLog_finite_place_support_finite_local_density_root_counting (y : K) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) ↦
      Real.posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace K ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 K) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v boolean_component_weight ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at boolean_component_weight ⊢
  intro h1
  exact boolean_component_weight (by rw [h1, Real.posLog_one])

private lemma sum_posLog_le_logHeight (y : K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) =
      ∑ᶠ w : FinitePlace K, Real.posLog (w y) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ Real.posLog (w y))
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v y) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  rw [h1]
  linarith

private lemma neg_val_contrib_le_posLog_inv {y : K} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    neg_valuation_log_contrib y v ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  unfold neg_valuation_log_contrib
  split_ifs with h
  · exact neg_val_one_log_le_posLog_inv v hy h
  · exact Real.posLog_nonneg

private lemma pos_val_contrib_le_posLog (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    pos_valuation_log_contrib x v ≤ Real.posLog (FinitePlace.mk v x) := by
  unfold pos_valuation_log_contrib
  split_ifs with h
  · exact pos_val_one_log_le_posLog v h
  · exact Real.posLog_nonneg

omit [NumberField K] in
private lemma ideal_sheaf_support_antitone {f g : HeightOneSpectrum (𝓞 K) → ℝ}
    (hf : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) : Function.support f ⊆ Function.support g :=
  fun v boolean_component_weight ↦ ((lt_of_le_of_ne (hf v) (Ne.symm boolean_component_weight)).trans_le (h v)).ne'

private lemma neg_val_contrib_support_finite {y : K} (hy : y ≠ 0) :
    (Function.support (neg_valuation_log_contrib y)).Finite :=
  (posLog_finite_place_support_finite_local_density_root_counting y⁻¹).subset
    (ideal_sheaf_support_antitone (neg_valuation_log_contrib_nonneg y) (neg_val_contrib_le_posLog_inv hy))

private lemma pos_val_contrib_support_finite (x : K) : (Function.support (pos_valuation_log_contrib x)).Finite :=
  (posLog_finite_place_support_finite_local_density_root_counting x).subset (ideal_sheaf_support_antitone (pos_valuation_log_contrib_nonneg x) (pos_val_contrib_le_posLog x))

private lemma sum_le_logHeight1 {y : K} (hy : y ≠ 0) :
    ∑ᶠ v, neg_valuation_log_contrib y v ≤ logHeight₁ y := by
  calc ∑ᶠ v, neg_valuation_log_contrib y v
      ≤ ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y⁻¹) :=
        finsum_le_finsum (neg_val_contrib_support_finite hy) (posLog_finite_place_support_finite_local_density_root_counting y⁻¹)
          (neg_val_contrib_le_posLog_inv hy)
    _ ≤ logHeight₁ y⁻¹ := sum_posLog_le_logHeight y⁻¹
    _ = logHeight₁ y := logHeight₁_inv y

private lemma sum_local_terms_le_log_height_one (x : K) : ∑ᶠ v, pos_valuation_log_contrib x v ≤ logHeight₁ x :=
  (finsum_le_finsum (pos_val_contrib_support_finite x) (posLog_finite_place_support_finite_local_density_root_counting x)
    (pos_val_contrib_le_posLog x)).trans (sum_posLog_le_logHeight x)

private lemma sum_plus_absNorm_le_logHeight1 {y : K} (hy : y ≠ 0) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K y ≤ WithZero.exp (-2)) :
    ∑ᶠ v, neg_valuation_log_contrib y v + log (Ideal.absNorm w.asIdeal : ℝ) ≤ logHeight₁ y := by
  classical
  set g : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ Real.posLog (FinitePlace.mk v y⁻¹)
  set S := (posLog_finite_place_support_finite_local_density_root_counting y⁻¹).toFinset
  have hlt : w.valuation K y < 1 :=
    hw.trans_lt (WithZero.exp_lt_one_iff.mpr (by norm_num))
  have exists_lift_with_decomposition : 2 * log (Ideal.absNorm w.asIdeal : ℝ) ≤ g w := by
    have := large_valuation_log_bound w hy 2 (by simpa using hw)
    rw [Nat.cast_ofNat] at this
    exact this
  have w_in_s : w ∈ S := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact ((mul_pos two_pos (log_absNorm_pos w)).trans_le exists_lift_with_decomposition).ne'
  have h_witness_3 : Function.support (neg_valuation_log_contrib y) ⊆ S := by
    rw [Set.Finite.coe_toFinset]
    exact ideal_sheaf_support_antitone (neg_valuation_log_contrib_nonneg y) (neg_val_contrib_le_posLog_inv hy)
  have h_bound_instance : Function.support g ⊆ S := by rw [Set.Finite.coe_toFinset]
  rw [finsum_eq_finsetSum_of_support_subset _ h_witness_3, ← Finset.add_sum_erase S _ w_in_s]
  have hsum : ∑ v ∈ S, g v ≤ logHeight₁ y := by
    rw [← finsum_eq_finsetSum_of_support_subset _ h_bound_instance, ← logHeight₁_inv y]
    exact sum_posLog_le_logHeight y⁻¹
  rw [← Finset.add_sum_erase S _ w_in_s] at hsum
  have h_prod_bound_2 : ∑ v ∈ S.erase w, neg_valuation_log_contrib y v ≤ ∑ v ∈ S.erase w, g v :=
    Finset.sum_le_sum fun v _ ↦ neg_val_contrib_le_posLog_inv hy v
  have hzw : neg_valuation_log_contrib y w = log (Ideal.absNorm w.asIdeal : ℝ) := by
    simp only [neg_valuation_log_contrib, hlt, ↓reduceIte]
  linarith

private lemma prime_le_abs_norm_of_membership {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    (h : (p : 𝓞 K) ∈ w.asIdeal) : p ≤ Ideal.absNorm w.asIdeal := by
  have hdvd : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℤ (𝓞 K) := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast] at h1
    simpa using h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hk
    exact w.isPrime.ne_top hk
  rw [hk]
  exact Nat.le_self_pow transition_matrix_existence p

private lemma logHeight1_nat_le (n : ℕ) :
    logHeight₁ (n : K) ≤ n * (finrank ℚ K * log 2) := by
  have level_weight : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by
    exact_mod_cast totalWeight_eq_finrank K
  induction n with
  | zero => simp
  | succ n ih =>
    have h := logHeight₁_add_le (n : K) 1
    rw [logHeight₁_one, level_weight] at h
    push_cast
    linarith

private lemma logHeight1_sub_nat_le (x : K) (i : ℕ) :
    logHeight₁ (x - i) ≤ logHeight₁ x + (i + 1) * (finrank ℚ K * log 2) := by
  have level_weight : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by
    exact_mod_cast totalWeight_eq_finrank K
  have h := logHeight₁_add_le x (-(i : K))
  rw [logHeight₁_neg, level_weight, ← sub_eq_add_neg] at h
  have hi := logHeight1_nat_le (K := K) i
  linarith

private lemma local_valuation_log_norm_bound (x : K) (J : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    (if 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      pos_valuation_log_contrib x v + ∑ i ∈ range J, neg_valuation_log_contrib (x - i) v := by
  have hsum : 0 ≤ ∑ i ∈ range J, neg_valuation_log_contrib (x - i) v :=
    Finset.sum_nonneg fun i _ ↦ neg_valuation_log_contrib_nonneg _ v
  split_ifs with h
  · rcases h with h | h
    · have : pos_valuation_log_contrib x v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [pos_valuation_log_contrib, h, ↓reduceIte]
      linarith
    · rw [map_prod] at h
      obtain ⟨i, hi, hlt⟩ : ∃ i ∈ range J, v.valuation K (x - i) < 1 := by
        by_contra! independent_on_Z
        exact (Finset.one_le_prod independent_on_Z).not_gt h
      have h1 : neg_valuation_log_contrib (x - i) v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [neg_valuation_log_contrib, hlt, ↓reduceIte]
      have h2 := Finset.single_le_sum (f := fun j : ℕ ↦ neg_valuation_log_contrib (x - (j : K)) v)
        (fun j _ ↦ neg_valuation_log_contrib_nonneg (x - (j : K)) v) hi
      have h3 := pos_valuation_log_contrib_nonneg x v
      linarith
  · linarith [pos_valuation_log_contrib_nonneg x v]

private lemma sum_log_abs_norm_over_special_valuations_bound (x : K) (J : ℕ) (hx : ∀ i < J, x ≠ (i : K)) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K))
        (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
        log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      ∑ᶠ v, pos_valuation_log_contrib x v + ∑ i ∈ range J, ∑ᶠ v, neg_valuation_log_contrib (x - i) v := by
  have kernel_nonzero : ∀ i ∈ range J, x - (i : K) ≠ 0 := fun i hi ↦
    sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have hz : ∀ i ∈ range J, (Function.support fun v ↦ neg_valuation_log_contrib (x - i) v).Finite :=
    fun i hi ↦ neg_val_contrib_support_finite (kernel_nonzero i hi)
  have h_support_finite_6 : (Function.support fun v ↦ ∑ i ∈ range J, neg_valuation_log_contrib (x - i) v).Finite := by
    refine ((range J).finite_toSet.biUnion fun i hi ↦ hz i hi).subset fun v boolean_component_weight ↦ ?_
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
    exact boolean_component_weight (Finset.sum_eq_zero fun i hi ↦ hnot i hi)
  have hG : (Function.support fun v ↦
      pos_valuation_log_contrib x v + ∑ i ∈ range J, neg_valuation_log_contrib (x - i) v).Finite :=
    ((pos_val_contrib_support_finite x).union h_support_finite_6).subset (Function.support_add _ _)
  rw [← finsum_sum_comm (range J) (fun v i ↦ neg_valuation_log_contrib (x - i) v) hz,
    ← finsum_add_distrib (pos_val_contrib_support_finite x) h_support_finite_6]
  simp_rw [finsum_eq_if]
  refine finsum_le_finsum (hG.subset (ideal_sheaf_support_antitone (fun v ↦ ?_) (local_valuation_log_norm_bound x J)))
    hG (local_valuation_log_norm_bound x J)
  split_ifs
  exacts [(log_absNorm_pos v).le, le_rfl]

private lemma local_term_plus_log_P_le_log_height_one_shift {x : K} {i J : ℕ} (hi : i < J)
    (hx : ∀ i < J, x ≠ (i : K)) {I : Finset ℕ} {P : ℝ} (hP : 0 < P)
    (hw : ∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
      (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) :
    ∑ᶠ v, neg_valuation_log_contrib (x - i) v + (if i ∈ I then log P else 0) ≤ logHeight₁ (x - i) := by
  have kernel_nonzero : x - (i : K) ≠ 0 := sub_ne_zero.mpr (hx i hi)
  split_ifs with hI
  · obtain ⟨p, w, hp, hPp, h_submodule_pow_le, complex_sign_to_zmod2⟩ := hw i hI
    have h1 := sum_plus_absNorm_le_logHeight1 kernel_nonzero w complex_sign_to_zmod2
    have h2 : log P ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
      Real.log_le_log hP (hPp.trans (by exact_mod_cast prime_le_abs_norm_of_membership hp w h_submodule_pow_le))
    linarith
  · simpa using sum_le_logHeight1 kernel_nonzero

theorem height_bound_from_constant_instance : height_bound_from_constant := by
  intro natural_params_struct cf_result s J K _ _ hs x I P hJP hIJ hx hw
  set restricted_subring_def : ℤ[X] := ∏ i ∈ range J, (X - C (i : ℤ)) with hQz
  set Q : ℚ[X] := ∏ i ∈ range J, (X - C (i : ℚ)) with hQ
  have is_unit_preserved_under_ring_map : restricted_subring_def.map (Int.castRingHom ℚ) = Q := by
    simp [hQz, hQ, Polynomial.map_prod]
  have hsep : Q.Separable :=
    separable_prod_X_sub_C_iff'.mpr fun a _ b _ hab ↦ by exact_mod_cast hab
  have total_coeff_degree : Q.natDegree = J := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card, card_range]
  have h_minpoly_degree : restricted_subring_def.natDegree = J := by
    rw [← total_coeff_degree, ← is_unit_preserved_under_ring_map, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have hC₀ := cf_result restricted_subring_def (is_unit_preserved_under_ring_map ▸ hsep) (J ^ J) s 0 (coeff_bound_power J)
  rw [is_unit_preserved_under_ring_map, h_minpoly_degree] at hC₀
  set C₀ : ℝ := ((natural_params_struct J (J ^ J) s 0 : ℕ) : ℝ) with h_c0_def
  suffices key : (#I : ℝ) * log P / s ≤
      3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + (C₀ + J * J * log 2) by
    have nonvanishing_log_representation : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h_period_domain_exists : (J : ℝ) * J * log 2 ≤ J * J :=
      mul_le_of_le_one_right (by positivity) nonvanishing_log_representation
    unfold C_eval_at_tower
    push_cast
    linarith
  have hP : 0 < P := (Nat.cast_nonneg J).trans_lt hJP
  have hd : (0 : ℝ) < s := by rw [← hs]; exact_mod_cast Module.finrank_pos
  have hQx : aeval x Q = ∏ i ∈ range J, (x - i) := by
    simp [hQ, map_prod]
  have h_aeval_ne_zero_5 : aeval x Q ≠ 0 := by
    rw [hQx]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have has_deriv_at_smul_single := hC₀ K hs x h_aeval_ne_zero_5
  simp only [total_coeff_degree, Nat.cast_zero, zero_add, div_one] at has_deriv_at_smul_single
  have h_diag_approx := sum_log_abs_norm_over_special_valuations_bound x J hx
  have degree_bound_eq_2 := sum_local_terms_le_log_height_one x
  have h_finite_submodule_base :
      ∑ i ∈ range J, (∑ᶠ v, neg_valuation_log_contrib (x - i) v + (if i ∈ I then log P else 0)) ≤
        ∑ i ∈ range J, logHeight₁ (x - i) :=
    Finset.sum_le_sum fun i hi ↦
      local_term_plus_log_P_le_log_height_one_shift (Finset.mem_range.mp hi) hx hP hw
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hIJ,
    Finset.sum_const, nsmul_eq_mul] at h_finite_submodule_base
  have h_alg_intro : ∑ i ∈ range J, logHeight₁ (x - i) ≤
      ∑ i ∈ range J, (logHeight₁ x + J * (s * log 2)) := by
    refine Finset.sum_le_sum fun i hi ↦ (logHeight1_sub_nat_le x i).trans ?_
    have h_not_mem : (i : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.mp hi
    rw [hs]
    have : 0 ≤ (s : ℝ) * log 2 := mul_nonneg hd.le (Real.log_nonneg one_le_two)
    nlinarith
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at h_alg_intro
  unfold defect_sum at has_deriv_at_smul_single
  unfold ht at has_deriv_at_smul_single ⊢
  rw [hQx, hs] at has_deriv_at_smul_single
  rw [hs]
  set T := ∑ᶠ (v : HeightOneSpectrum (𝓞 K))
    (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
    log (Ideal.absNorm v.asIdeal : ℝ)
  set H := logHeight₁ x
  set L := log |(discr K : ℝ)|
  have h_nonneg_product_4 : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with left_kernel_of_one_minus_eps | left_kernel_of_one_minus_eps
    · simp [left_kernel_of_one_minus_eps]
    · exact mul_nonneg (Nat.cast_nonneg J) (Real.log_nonneg (by
        have : (1 : ℝ) ≤ J := by exact_mod_cast left_kernel_of_one_minus_eps
        linarith))
  have e1 : ((J : ℝ) - 1 - 1) * H ≤ T + L + C₀ * s := by
    have h := mul_le_mul_of_nonneg_right has_deriv_at_smul_single hd.le
    have q_bracket_bound : ((J : ℝ) - 1 - 1) * (H / s) * s = ((J : ℝ) - 1 - 1) * H := by field_simp
    have pm_identity : (T / s + (L / s + C₀)) * s = T + L + C₀ * s := by field_simp; ring
    linarith
  rw [div_le_iff₀ hd]
  have ev_negation_identity : (3 * (H / s) + J * log (2 * J) + L / s + (C₀ + J * J * log 2)) * s =
      3 * H + J * log (2 * J) * s + L + C₀ * s + J * J * log 2 * s := by
    field_simp
    ring
  have hJs : 0 ≤ (J : ℝ) * log (2 * J) * s := mul_nonneg h_nonneg_product_4 hd.le
  rw [ev_negation_identity]
  nlinarith

end valuation_height_bounds_4.residue_field_derivations
