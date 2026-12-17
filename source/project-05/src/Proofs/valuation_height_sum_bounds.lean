module

public import Proofs.algebraic_height_bounds_lift
public import Proofs.valuation_log_height_bound
public import Proofs.valuation_log_height_bounds_2

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

variable {F : Type} [Field F] [NumberField F]

private theorem finite_large_valuations (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem finite_small_valuations {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (finite_large_valuations y⁻¹).subset fun v boolean_component_weight => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at boolean_component_weight ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 boolean_component_weight

private theorem valuation_lt_one_of_nonzero {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : valuation_log_neg_valuation_log_height_conjectures v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [valuation_log_neg_valuation_log_height_conjectures, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold valuation_log_neg_valuation_log_height_conjectures at h
  omega

private theorem valuation_gt_one_iff_nonzero {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : valuation_log_valuation_log_height_conjectures v y ≠ 0) : 1 < v.valuation F y := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [valuation_log_valuation_log_height_conjectures, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold valuation_log_valuation_log_height_conjectures at h
  omega

private theorem sum_valuation_log_equals_degree {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (valuation_log_neg_valuation_log_height_conjectures v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * neg_valuation_log_contrib y := by
  rw [neg_valuation_log_contrib, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v boolean_component_weight => hT v ?_).symm
  exact valuation_lt_one_of_nonzero (Nat.cast_ne_zero.1 (left_ne_zero_of_mul boolean_component_weight))

private theorem sum_valuation_log_equals_degree_times_height {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (valuation_log_valuation_log_height_conjectures v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * pos_valuation_log_contrib y := by
  rw [pos_valuation_log_contrib, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v boolean_component_weight => hT v ?_).symm
  exact valuation_gt_one_iff_nonzero (Nat.cast_ne_zero.1 (left_ne_zero_of_mul boolean_component_weight))

private noncomputable def local_contribution_sum_algebraic_height_bounds_2 {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F)
    (z w : F) : ℕ :=
  ∑ i, valuation_log_neg_valuation_log_height_conjectures v (z - p i) + valuation_log_valuation_log_height_conjectures v z + ∑ i, valuation_log_neg_valuation_log_height_conjectures v (w - q i) + valuation_log_valuation_log_height_conjectures v w

open scoped Classical in
private theorem height_bound_with_exceptional_set_algebraic_height_bounds_2 {M : ℕ} {p q : Fin M → F} (hM : 1 ≤ M)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (cone_satisfaction : ∀ v ∉ S, valuation_separated_families v p q) {z w : F}
    (h_z_pow_eq : ∀ i, z ≠ p i) (hwq : ∀ i, w ≠ q i) (hsq : ∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) :
    binomial_bounds_conjunction (Finset.univ.image p) (Finset.univ.image q) z w ≤
      ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + sum_log_abs_norm_valuation_height_bounds_5 S := by
  have hz (i : Fin M) : z - p i ≠ 0 := sub_ne_zero.2 (h_z_pow_eq i)
  have hw (i : Fin M) : w - q i ≠ 0 := sub_ne_zero.2 (hwq i)
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have morphism_evaluation_at_points : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1}.Finite := by
    simp only [Set.ofPred_or, Set.ofPred_exists]
    exact (finite_large_valuations z).union ((finite_large_valuations w).union
      ((Set.finite_iUnion fun i => finite_small_valuations (hz i)).union
        (Set.finite_iUnion fun i => finite_small_valuations (hw i))))
  set T := morphism_evaluation_at_points.toFinset
  have main_result_component : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ Finset.univ.image p, v.valuation F (z - a) < 1) ∨
        ∃ b ∈ Finset.univ.image q, v.valuation F (w - b) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
        (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1} := by
    intro v boolean_component_weight
    simpa only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and] using boolean_component_weight
  have hK := morphism_evaluation_at_points.subset main_result_component
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S →
      Real.log (Ideal.absNorm v.asIdeal) ≤
        (local_contribution_sum_algebraic_height_bounds_2 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) / 2 := by
    intro v nat_abs_bound h_mem_set_4
    have h2 : (2 : ℝ) ≤ local_contribution_sum_algebraic_height_bounds_2 v p q z w := by
      exact_mod_cast local_height_inequality_valuation_log_height_conjectures_3 F M p q v z w hM (cone_satisfaction v h_mem_set_4) h_z_pow_eq hwq hsq
        (main_result_component (hK.mem_toFinset.1 nat_abs_bound))
    nlinarith [hL v]
  have h_factorization_7 : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (∑ v ∈ T, (local_contribution_sum_algebraic_height_bounds_2 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) / 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S), Finset.sum_div]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v boolean_component_weight => (Finset.mem_filter.1 boolean_component_weight).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v boolean_component_weight => hlocal v (Finset.mem_filter.1 boolean_component_weight).1
      (Finset.mem_filter.1 boolean_component_weight).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL v)) zero_le_two)
    intro v boolean_component_weight
    exact morphism_evaluation_at_points.mem_toFinset.2 (main_result_component (hK.mem_toFinset.1 (Finset.mem_filter.1 boolean_component_weight).1))
  have hsplit : ∑ v ∈ T, (local_contribution_sum_algebraic_height_bounds_2 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (∑ i, neg_valuation_log_contrib (z - p i) + pos_valuation_log_contrib z + ∑ i, neg_valuation_log_contrib (w - q i) +
        pos_valuation_log_contrib w) := by
    simp only [local_contribution_sum_algebraic_height_bounds_2, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T), mul_add, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => sum_valuation_log_equals_degree fun v h => ?_)
      (sum_valuation_log_equals_degree_times_height fun v h => ?_))
      (Finset.sum_congr rfl fun i _ => sum_valuation_log_equals_degree fun v h => ?_))
      (sum_valuation_log_equals_degree_times_height fun v h => ?_)
    exacts [morphism_evaluation_at_points.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨i, h⟩))), morphism_evaluation_at_points.mem_toFinset.2 (Or.inl h),
      morphism_evaluation_at_points.mem_toFinset.2 (Or.inr (Or.inr (Or.inr ⟨i, h⟩))), morphism_evaluation_at_points.mem_toFinset.2 (Or.inr (Or.inl h))]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ i, neg_valuation_log_contrib (z - p i) + pos_valuation_log_contrib z + ∑ i, neg_valuation_log_contrib (w - q i) +
      pos_valuation_log_contrib w ≤ ∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w := by
    gcongr with i _ i _
    exacts [(height_bound_conjecture_valuation_log_height_conjectures_3 F _).2 (hz i), (height_bound_conjecture_valuation_log_height_conjectures_3 F z).1,
      (height_bound_conjecture_valuation_log_height_conjectures_3 F _).2 (hw i), (height_bound_conjecture_valuation_log_height_conjectures_3 F w).1]
  have hmul := mul_le_mul_of_nonneg_left house_zero_eq_zero_house_function_and_theta_polynomials hd.le
  calc binomial_bounds_conjunction (Finset.univ.image p) (Finset.univ.image q) z w
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (finrank ℚ F * ((∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w) / 2) +
          ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        gcongr
        linarith
    _ = _ := by
        rw [add_div, mul_div_cancel_left₀ _ hd.ne', sum_log_abs_norm_valuation_height_bounds_5]

private theorem polynomial_inequality_cubic_bound (g : ℕ) :
    2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ 1000 * g * g * g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · nlinarith [Nat.mul_le_mul hg hg]

open scoped Classical in
theorem lift_preserves_height_bound_main : lift_preserves_height_bound_algebraic_height_bounds_2_3 := by
  intro G G' hG volume_zero g F _ _ M p q hM hMg hp hq hpg denominator_exists z w h_z_pow_eq hwq hsq
  set Y : Finset F := Finset.univ.image p ∪ Finset.univ.image q ∪
    Finset.univ.image (fun nat_log_eval : Fin M × Fin M => p nat_log_eval.1 - p nat_log_eval.2) ∪
    Finset.univ.image (fun nat_log_eval : Fin M × Fin M => q nat_log_eval.1 - q nat_log_eval.2) with hY
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have h_approx_bound_12 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists] at hy
    rcases hy with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
    · linarith [hpg i, height_elem_nonneg (p i)]
    · linarith [denominator_exists i, height_elem_nonneg (q i)]
    · linarith [ht_sub_le (p i) (p j), hpg i, hpg j]
    · linarith [ht_sub_le (q i) (q j), denominator_exists i, denominator_exists j]
  obtain ⟨S, hS, hunit⟩ := volume_zero F Y (2 * g + 1) h_approx_bound_12
  have complex_sign_to_zmod2 {y : F} (hy : y ∈ Y) {v : HeightOneSpectrum (𝓞 F)} (boolean_component_weight : v ∉ S) :
      v.valuation F y ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · exact (hunit v boolean_component_weight y hy hy0).le
  have hsep : ∀ v ∉ S, valuation_separated_families v p q := fun v boolean_component_weight =>
    ⟨fun i => complex_sign_to_zmod2 (by simp [hY]) boolean_component_weight, fun i => complex_sign_to_zmod2 (by simp [hY]) boolean_component_weight,
      fun i j hij => hunit v boolean_component_weight _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
                    Finset.mem_univ, true_and, Prod.exists]; exact Or.inl (Or.inr ⟨i, j, rfl⟩))
        (sub_ne_zero.2 (hp.ne hij)),
      fun i j hij => hunit v boolean_component_weight _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
                    Finset.mem_univ, true_and, Prod.exists]; exact Or.inr ⟨i, j, rfl⟩)
        (sub_ne_zero.2 (hq.ne hij))⟩
  have hcard : Y.card ≤ 2 * g + 2 * g ^ 2 := by
    have h1 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q ∪
      Finset.univ.image (fun nat_log_eval : Fin M × Fin M => p nat_log_eval.1 - p nat_log_eval.2))
      (Finset.univ.image (fun nat_log_eval : Fin M × Fin M => q nat_log_eval.1 - q nat_log_eval.2))
    have h2 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q)
      (Finset.univ.image (fun nat_log_eval : Fin M × Fin M => p nat_log_eval.1 - p nat_log_eval.2))
    have h3 := Finset.card_union_le (Finset.univ.image p) (Finset.univ.image q)
    have hp' := (Finset.card_image_le (s := Finset.univ) (f := p)).trans_eq (Finset.card_fin M)
    have hq' := (Finset.card_image_le (s := Finset.univ) (f := q)).trans_eq (Finset.card_fin M)
    have hpp : (Finset.univ.image fun nat_log_eval : Fin M × Fin M => p nat_log_eval.1 - p nat_log_eval.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have h_eq_q : (Finset.univ.image fun nat_log_eval : Fin M × Fin M => q nat_log_eval.1 - q nat_log_eval.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have m_le_m_sq : M * M ≤ g ^ 2 := by nlinarith
    rw [hY]
    omega
  have hG' : 2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ G' g := by
    have h2 := hG.1.thousand_le_double_iterate g
    have hg2 : g ≤ G^[2] g := hG.1.le_iterate_self 2 g
    have h3 := hG.1.entropy_subadditive h2 hg2
    have h4 := hG.1.entropy_subadditive h3 (hG.1.le_iterate_self 3 g)
    have h5 := hG.1.entropy_subadditive h4 (hG.1.le_iterate_self 4 g)
    exact (polynomial_inequality_cubic_bound g).trans (hG.le h5 (by norm_num))
  have h_s_upper_bound : sum_log_abs_norm_valuation_height_bounds_5 S ≤ G' g := by
    refine hS.trans (le_trans ?_ (Nat.cast_le.2 hG'))
    push_cast
    gcongr
    exact_mod_cast hcard
  exact (height_bound_with_exceptional_set_algebraic_height_bounds_2 hM S hsep h_z_pow_eq hwq hsq).trans (by linarith)

end valuation_height_bounds_4.algebraic_height_bounds
