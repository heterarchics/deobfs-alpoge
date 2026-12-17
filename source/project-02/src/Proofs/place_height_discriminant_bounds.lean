import Proofs.flat_approximation

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private theorem place_bounded_by_house (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem house_le_uniform_bound_flat_one_log_place_bounds {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem height_bound_from_places_flat_main_constructions {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : log_house x ≤ c := by
  unfold log_house
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (house_le_uniform_bound_flat_one_log_place_bounds h)

private theorem integral_element_exponential_bound {x : 𝓞 F} {c : ℝ} (h : log_house x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold log_house at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (place_bounded_by_house v _).trans ((le_max_right _ _).trans h)

private theorem element_in_differentiable_set (hT : kahler_zero_implies_two_div) (hL : kahler_differential_ideal_bound) {x : 𝓞 F} (hx : x ∈ different_radical_ideal F) :
    approximation_by_surjective_eval 2 x := by
  refine hT _ x (hL F x fun v e hd _ => ?_)
  have frame_derivative_formula : v.asIdeal ^ (e - 1) ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have hN : 0 < Ideal.absNorm (v.asIdeal ^ (e - 1)) := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 frame_derivative_formula)
  refine ⟨0, Ideal.absNorm (v.asIdeal ^ (e - 1)), Ideal.absNorm_mem _, hN, ?_⟩
  rw [zero_pow hN.ne', sub_zero]
  exact Ideal.le_of_dvd hd hx

private theorem discriminant_abs_at_least_one_flat_main_constructions : 1 ≤ |(discr F : ℝ)| := by
  have := Int.one_le_abs (discr_ne_zero F); exact_mod_cast this

private theorem abs_norm_le_disc_sq : (Ideal.absNorm (different_radical_ideal F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := by
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs := absNorm_differentIdeal F (𝓞 F)
  have kernel_nonzero : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [hD]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have delta_bound_hypothesis : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero kernel_nonzero) (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h : Ideal.absNorm (different_radical_ideal F) ≤ (discr F).natAbs ^ 2 := by
    rw [different_radical_ideal, map_mul, ← hD, sq]; exact Nat.mul_le_mul_left _ delta_bound_hypothesis
  calc (Ideal.absNorm (different_radical_ideal F) : ℝ) ≤ (((discr F).natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ = |(discr F : ℝ)| ^ 2 := by push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl

private theorem flat_element_nonzero : different_radical_ideal F ≠ ⊥ := by
  intro h
  have := abs_norm_le_disc_sq (F := F)
  have h0 : Ideal.absNorm (different_radical_ideal F) = 0 := Ideal.absNorm_eq_zero_iff.2 h
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [absNorm_differentIdeal F (𝓞 F)]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h' =>
    hD (Ideal.absNorm_eq_zero_iff.2 (le_bot_iff.1 (h' ▸ Ideal.le_radical)))
  have hD' : differentIdeal ℤ (𝓞 F) ≠ ⊥ := fun h' => hD (Ideal.absNorm_eq_zero_iff.2 h')
  exact mul_ne_zero hD' hR h

private theorem lemma_nat_inequality {θ : ℝ} (hθ : m3_bound_coefficient 2 F ≤ θ) :
    2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * approximation_constant F) ≤ finrank ℚ F * (θ / 2) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have log_le_id_2 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg moller_column_decomposition
  have hR : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (Real.log_nonneg discriminant_abs_at_least_one_flat_main_constructions) hd.le
  have hc : Real.log (3 * approximation_constant F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold approximation_constant
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) =
        6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_exp]
    push_cast; ring
  have reduction_coordinate_height_dichotomy : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
  have nonvanishing_log_representation : Real.log |(discr F : ℝ)| = finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski; field_simp
  unfold m3_bound_coefficient at hθ
  push_cast at hθ
  have key : 3 * normalized_log_discriminant_algebraic_number_theory_minkowski F + Real.log 6 + 2 * Real.log (finrank ℚ F) ≤ θ / 2 := by nlinarith
  rw [hc, nonvanishing_log_representation]
  nlinarith [mul_le_mul_of_nonneg_left key hd.le]

private theorem sorted_perm_weighted_bound (hB : bounded_approximation_property_algebraic_number_theory_minkowski) (T : InfinitePlace F → ℝ) (hT : ∀ v, 0 < T v)
    (hsum : 2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * approximation_constant F) ≤
      ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, u ∈ different_radical_ideal F ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < approximation_constant F := by unfold approximation_constant; positivity
  have h3μ : (0 : ℝ) < 3 * approximation_constant F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * approximation_constant F) with card_def_2
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have h_nonzero_conductor : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have H_product_rule : ((Ideal.absNorm (different_radical_ideal F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * approximation_constant F) := by
      simp only [card_def_2, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor]
    push_cast
    calc (Ideal.absNorm (different_radical_ideal F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := abs_norm_le_disc_sq
      _ ≤ _ := by
        rw [h1, h2, ← Real.exp_log (pow_pos (one_pos.trans_le discriminant_abs_at_least_one_flat_main_constructions) 2), Real.log_pow]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((different_radical_ideal F : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 flat_element_nonzero) hN (by rw [FractionalIdeal.coeIdeal_absNorm]; exact H_product_rule)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have frame_derivative_formula := hw v
    have e1 : approximation_constant F * N v = T v / 3 := by simp only [card_def_2]; field_simp
    have e2 : 3 * approximation_constant F * N v = T v := by simp only [card_def_2]; field_simp
    exact ⟨e1 ▸ frame_derivative_formula.1, e2 ▸ frame_derivative_formula.2⟩
  refine ⟨y, hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

private theorem nonzero_image_implies_nonzero {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by exact_mod_cast hx

private theorem nonzero_integral_element_positive {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (nonzero_image_implies_nonzero hx)

private theorem log_height_bound_from_places {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : log_house x ≤ c :=
  height_bound_from_places_flat_main_constructions hc fun v => (Real.log_le_iff_le_exp (nonzero_integral_element_positive hx v)).1 (h v)

private theorem log_multiplicative_at_place (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (nonzero_integral_element_positive hx v).ne' (nonzero_integral_element_positive hy v).ne']

private theorem log_power_at_place (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem log_exp_ratio_bounds {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

private theorem vector_inr_first_component (r : ℕ) (j : Fin 3) : combinatorial_data_structure.masked_perturbed_ratio_flat_main_constructions (.inr j : combinatorial_data_structure r) = ![1, 2, r + 2, 7, 7] := rfl

private theorem vector_inr_second_component (r : ℕ) (j : Fin 3) :
    combinatorial_data_structure.weight_tuple (.inr j : combinatorial_data_structure r) = ![1, 1, 1, 1, 2, r + 2] := by
  ext s; fin_cases s <;> rfl

private theorem aeval_on_inr_components (a b : 𝓞 F) (r : ℕ) (j : Fin 3) (t : Fin 5 → 𝓞 F) :
    (∀ s, aeval (flat_vector_construction a b t) (combinatorial_data_structure.submodule_2 (.inr j : combinatorial_data_structure r) s) =
      ![![a, b, a + b] j, ![b, a, a] j, ![a, b, a + b] j, t 0, t 1, t 2] s) ∧
    aeval (flat_vector_construction a b t) (combinatorial_data_structure.constraint_vector (.inr j : combinatorial_data_structure r)) = t 2 * ![a, b, a + b] j - t 0 ^ r * (t 1 * ![b, a, a] j) := by
  constructor
  · intro s
    fin_cases s <;> fin_cases j <;>
      simp [combinatorial_data_structure.submodule_2, combinatorial_data_structure.fst_3, combinatorial_data_structure.snd, combinatorial_data_structure.top, combinatorial_data_structure.shift, combinatorial_data_structure.build_frame, combinatorial_data_structure.var_inr, flat_vector_construction]
  · fin_cases j <;> simp [combinatorial_data_structure.constraint_vector, combinatorial_data_structure.fst_3, combinatorial_data_structure.snd, combinatorial_data_structure.top, combinatorial_data_structure.stdBasis_x, combinatorial_data_structure.shift, combinatorial_data_structure.build_frame,
      combinatorial_data_structure.var_inr, combinatorial_data_structure.e, combinatorial_data_structure.k, flat_vector_construction]

private theorem approximation_properties_of_triple {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : transcendental_extension_setup x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ log_house (![a, b, a + b] j) ≤ θ ∧ log_house (![b, a, a] j) ≤ θ ∧
    ![a, b, a + b] j ∈ different_radical_ideal F ∧ ![b, a, a] j ∈ different_radical_ideal F ∧
    ∀ v : InfinitePlace F, (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
      v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![b, a, a] j : 𝓞 F) : F) ∧
      Real.exp (θ - 4) ≤ v ((![b, a, a] j : 𝓞 F) : F) := by
  obtain ⟨⟨_, kernel_nonzero⟩, ⟨ha, hb'⟩, ⟨hla, hlb, almost_every, _⟩, independent_on_Z⟩ := hb
  have ha0 : a ≠ 0 := fun h => kernel_nonzero (by rw [h]; ring)
  have corollary_Q : b ≠ 0 := fun h => kernel_nonzero (by rw [h]; ring)
  have h_mul_eq_one : a + b ≠ 0 := fun h => kernel_nonzero (by rw [h]; ring)
  have h_add_mem_ideal : a + b ∈ different_radical_ideal F := Ideal.add_mem _ ha hb'
  have eval_one_neg_three_sum_twelve : Real.exp (θ - 4) ≤ Real.exp (θ - 3) := Real.exp_le_exp.2 (by linarith)
  fin_cases j
  · refine ⟨ha0, corollary_Q, hla, hlb, ha, hb', fun v frame_derivative_formula => ?_⟩
    have h1 : v (a : F) ≤ v (b : F) := frame_derivative_formula 1
    exact ⟨h1, eval_one_neg_three_sum_twelve.trans ((independent_on_Z v).trans (max_eq_right h1).le)⟩
  · refine ⟨corollary_Q, ha0, hlb, hla, hb', ha, fun v frame_derivative_formula => ?_⟩
    have h1 : v (b : F) ≤ v (a : F) := frame_derivative_formula 0
    exact ⟨h1, eval_one_neg_three_sum_twelve.trans ((independent_on_Z v).trans (max_eq_left h1).le)⟩
  · refine ⟨h_mul_eq_one, ha0, almost_every, hla, h_add_mem_ideal, ha, fun v frame_derivative_formula => ?_⟩
    have h0 : v ((a + b : 𝓞 F) : F) ≤ v (a : F) := frame_derivative_formula 0
    have distance_triangle_ineq : v (b : F) ≤ v ((a + b : 𝓞 F) : F) + v (a : F) := by
      have h := v.1.add_le ((a + b : 𝓞 F) : F) (-(a : F))
      have e : ((a + b : 𝓞 F) : F) + -(a : F) = (b : F) := by push_cast; ring
      rw [e, AbsoluteValue.map_neg] at h
      exact h
    have he : 2 * Real.exp (θ - 4) ≤ Real.exp (θ - 3) := by
      rw [show θ - 3 = (θ - 4) + 1 by ring, Real.exp_add]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos (θ - 4)]
    have hmax : max (v (a : F)) (v (b : F)) ≤ 2 * v (a : F) := max_le (by linarith [apply_nonneg v (a : F)])
      (by linarith)
    refine ⟨h0, ?_⟩
    have := (independent_on_Z v).trans hmax
    show Real.exp (θ - 4) ≤ v (a : F)
    linarith

private theorem sum_log_places_nonneg {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (nonzero_integral_element_positive hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

theorem flat_prop_chain_main_result : flat_prop_chain_to_flat_main_constructions_3 := by
  intro hR hT hL hB F _ _ x θ a b r j hr h_theta_eq hb
  obtain ⟨h_last_bound, generator_difference, hll, hll', hlm, h_alg_indep, exists_orthogonal_nilpotent_element⟩ := approximation_properties_of_triple hb j
  have coeff_bound_5 : m3_bound_coefficient 2 F ≤ θ := hb.le.2.2.2
  have group_convolution_form := fun t => (aeval_on_inr_components (F := F) a b r j t).1
  have hrel := fun t => (aeval_on_inr_components (F := F) a b r j t).2
  set l : 𝓞 F := ![a, b, a + b] j
  set l' : 𝓞 F := ![b, a, a] j
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have norm_inv_two_real_le_one : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_siegel_exists : 0 ≤ θ := by linarith
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_nonzero_conductor : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∀ v : InfinitePlace F, Real.log (v (l : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (nonzero_integral_element_positive h_last_bound v)).2 (integral_element_exponential_bound hll v)
  have hA' : ∀ v : InfinitePlace F, Real.log (v (l' : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (nonzero_integral_element_positive generator_difference v)).2 (integral_element_exponential_bound hll' v)
  have theta_div_r_le_theta_div_two : θ / r ≤ θ / 2 := div_le_div_of_nonneg_left h_siegel_exists (by norm_num) norm_inv_two_real_le_one
  have finsum_eq_sum_eval_bound : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (θ - (θ - Real.log (v (l : F))) / r)) := by
    simp only [Real.log_exp]
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - (θ - Real.log (v (l : F))) / r) =
        finrank ℚ F * (θ - θ / r) + (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r := by
      rw [Finset.sum_div, ← h_nonzero_conductor, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      field_simp
      ring
    rw [e]
    have h2 : 0 ≤ (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r :=
      div_nonneg (sum_log_places_nonneg h_last_bound) hr0.le
    have h3 := mul_le_mul_of_nonneg_left (show θ / 2 ≤ θ - θ / r by linarith) hd.le
    linarith
  have h_finrank_bound_4 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (2 * θ - Real.log (v (l : F)))) := by
    simp only [Real.log_exp]
    calc finrank ℚ F * (θ / 2) ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * θ := by
          rw [← Finset.sum_mul, h_nonzero_conductor]; nlinarith
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (by linarith [hA v]) (Nat.cast_nonneg _)
  obtain ⟨t0, t0_bound, h_sorted_bound, height_of_finite_family_nonneg⟩ := sorted_perm_weighted_bound hB (fun v => Real.exp (θ - (θ - Real.log (v (l : F))) / r))
    (fun v => Real.exp_pos _) ((lemma_nat_inequality coeff_bound_5).trans finsum_eq_sum_eval_bound)
  obtain ⟨μ, hμm, h_map_ne_zero_6, hμ⟩ := sorted_perm_weighted_bound hB (fun v => Real.exp (2 * θ - Real.log (v (l : F))))
    (fun v => Real.exp_pos _) ((lemma_nat_inequality coeff_bound_5).trans h_finrank_bound_4)
  have hτ : ∀ v : InfinitePlace F, θ - (θ - Real.log (v (l : F))) / r - Real.log 3 ≤ Real.log (v (t0 : F)) ∧
      Real.log (v (t0 : F)) ≤ θ - (θ - Real.log (v (l : F))) / r := fun v =>
    log_exp_ratio_bounds (nonzero_integral_element_positive h_sorted_bound v) (height_of_finite_family_nonneg v)
  have hm : ∀ v : InfinitePlace F, 2 * θ - Real.log (v (l : F)) - Real.log 3 ≤ Real.log (v (μ : F)) ∧
      Real.log (v (μ : F)) ≤ 2 * θ - Real.log (v (l : F)) := fun v => log_exp_ratio_bounds (nonzero_integral_element_positive h_map_ne_zero_6 v) (hμ v)
  have hq : ∀ v : InfinitePlace F, 0 ≤ (θ - Real.log (v (l : F))) / r := fun v =>
    div_nonneg (by linarith [hA v]) hr0.le
  have hqr : ∀ v : InfinitePlace F, (r : ℝ) * ((θ - Real.log (v (l : F))) / r) = θ - Real.log (v (l : F)) :=
    fun v => mul_div_cancel₀ _ hr0.ne'
  have h_e_eq_zero : μ * l ≠ 0 := mul_ne_zero h_map_ne_zero_6 h_last_bound
  have quadratic_form_real_part_nonnegativity : μ * t0 ^ r * l' ≠ 0 := mul_ne_zero (mul_ne_zero h_map_ne_zero_6 (pow_ne_zero _ h_sorted_bound)) generator_difference
  have log_e_eq_bx : ∀ v : InfinitePlace F,
      Real.log (v ((μ * l : 𝓞 F) : F)) = Real.log (v (μ : F)) + Real.log (v (l : F)) := fun v =>
    log_multiplicative_at_place v h_map_ne_zero_6 h_last_bound
  have log_le_log_height : ∀ v : InfinitePlace F, Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
      Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)) := fun v => by
    rw [log_multiplicative_at_place v (mul_ne_zero h_map_ne_zero_6 (pow_ne_zero _ h_sorted_bound)) generator_difference, log_multiplicative_at_place v h_map_ne_zero_6 (pow_ne_zero _ h_sorted_bound),
      log_power_at_place]
  have closure_bound_2 : ∀ v : InfinitePlace F, (r : ℝ) * Real.log (v (t0 : F)) ≤ r * θ - (θ - Real.log (v (l : F))) ∧
      r * θ - (θ - Real.log (v (l : F))) - r * Real.log 3 ≤ r * Real.log (v (t0 : F)) := by
    intro v
    have h1 := mul_le_mul_of_nonneg_left (hτ v).2 hr0.le
    have h2 := mul_le_mul_of_nonneg_left (hτ v).1 hr0.le
    rw [mul_sub, hqr v] at h1
    rw [mul_sub, mul_sub, hqr v] at h2
    exact ⟨h1, h2⟩
  have h_finite_family : log_house t0 ≤ θ := log_height_bound_from_places h_sorted_bound h_siegel_exists fun v => by linarith [(hτ v).2, hq v]
  have h_log_bound_5 : log_house (μ * l) ≤ 2 * θ := log_height_bound_from_places h_e_eq_zero (by linarith) fun v => by
    rw [log_e_eq_bx]; linarith [(hm v).2]
  have hln : log_house (μ * t0 ^ r * l') ≤ (r + 2) * θ := log_height_bound_from_places quadratic_form_real_part_nonnegativity (mul_nonneg (by positivity) h_siegel_exists) fun v => by
    rw [log_le_log_height]; nlinarith [(hm v).2, (closure_bound_2 v).1, hA' v]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ v : InfinitePlace F, v ((1 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((1 : 𝓞 F) : F) = 1 := by norm_cast
    rw [e, map_one]; exact Real.one_le_exp (by positivity)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ v : InfinitePlace F, v ((0 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((0 : 𝓞 F) : F) = 0 := by norm_cast
    rw [e, map_zero]; exact (Real.exp_pos _).le
  refine ⟨![t0, μ * l, μ * t0 ^ r * l', 1, 0], ⟨⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [vector_inr_first_component]
    fin_cases i
    · show approximation_by_surjective_eval 2 t0 ∧ log_house t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨element_in_differentiable_set hT hL t0_bound, by rw [Nat.cast_one, one_mul]; exact h_finite_family⟩
    · show approximation_by_surjective_eval 2 (μ * l) ∧ log_house (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨element_in_differentiable_set hT hL (Ideal.mul_mem_left _ _ hlm), by push_cast; exact h_log_bound_5⟩
    · show approximation_by_surjective_eval 2 (μ * t0 ^ r * l') ∧ log_house (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨element_in_differentiable_set hT hL (Ideal.mul_mem_left _ _ h_alg_indep), by push_cast; exact hln⟩
    · show approximation_by_surjective_eval 2 (1 : 𝓞 F) ∧ log_house (1 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨by simpa using (hR (𝓞 F) 2).1 1, height_bound_from_places_flat_main_constructions (by positivity) house_one_le_one_house_function_and_theta_polynomials⟩
    · show approximation_by_surjective_eval 2 (0 : 𝓞 F) ∧ log_house (0 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨element_in_differentiable_set hT hL (Ideal.zero_mem _), height_bound_from_places_flat_main_constructions (by positivity) house_zero_eq_zero_house_function_and_theta_polynomials⟩
  · rw [hrel]
    show μ * t0 ^ r * l' * l - t0 ^ r * (μ * l * l') = 0
    ring
  · intro s
    rw [group_convolution_form, vector_inr_second_component]
    fin_cases s
    · show l ≠ 0 ∧ log_house l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_last_bound, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show l' ≠ 0 ∧ log_house l' ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨generator_difference, by rw [Nat.cast_one, one_mul]; exact hll'⟩
    · show l ≠ 0 ∧ log_house l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_last_bound, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show t0 ≠ 0 ∧ log_house t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_sorted_bound, by rw [Nat.cast_one, one_mul]; exact h_finite_family⟩
    · show μ * l ≠ 0 ∧ log_house (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨h_e_eq_zero, by push_cast; exact h_log_bound_5⟩
    · show μ * t0 ^ r * l' ≠ 0 ∧ log_house (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨quadratic_form_real_part_nonnegativity, by push_cast; exact hln⟩
  · intro v frame_derivative_formula o
    obtain ⟨orthogonal_nilpotent_2, h_four_le_v⟩ := exists_orthogonal_nilpotent_element v frame_derivative_formula
    have hAB : Real.log (v (l : F)) ≤ Real.log (v (l' : F)) := Real.log_le_log (nonzero_integral_element_positive h_last_bound v) orthogonal_nilpotent_2
    have integrality_adjoint_kernel_2 : θ - 4 ≤ Real.log (v (l' : F)) := (Real.le_log_iff_exp_le (nonzero_integral_element_positive generator_difference v)).2 h_four_le_v
    have h_constants_bound : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have h_log3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have lead_neq_r : (r : ℝ) * Real.log 3 ≤ 2 * r := by nlinarith
    have h_prime_le_3 : (θ - Real.log (v (l : F))) / r ≤ θ - Real.log (v (l : F)) := by
      nlinarith [hqr v, hq v, mul_nonneg (show (0 : ℝ) ≤ r - 1 by linarith) (hq v)]
    have ho : ∀ s, o s = ![θ - Real.log (v (l : F)), θ - Real.log (v (l' : F)), θ - Real.log (v (l : F)),
        θ - Real.log (v (t0 : F)), 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))),
        (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))] s := by
      intro s
      show flat_infinite_place_defect (.inr j : combinatorial_data_structure r) θ a b ![t0, μ * l, μ * t0 ^ r * l', 1, 0] v s = _
      unfold flat_infinite_place_defect
      rw [group_convolution_form, vector_inr_second_component]
      fin_cases s
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l' : F)) = θ - Real.log (v (l' : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (t0 : F)) = θ - Real.log (v (t0 : F)); push_cast; ring
      · show ((2 : ℕ) : ℝ) * θ - Real.log (v ((μ * l : 𝓞 F) : F)) =
          2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F)))
        rw [log_e_eq_bx]; push_cast; ring
      · show ((r + 2 : ℕ) : ℝ) * θ - Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
          (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))
        rw [log_le_log_height]; push_cast; ring
    have h0 : o 0 = θ - Real.log (v (l : F)) := ho 0
    have h1 : o 1 = θ - Real.log (v (l' : F)) := ho 1
    have h2 : o 2 = θ - Real.log (v (l : F)) := ho 2
    have h3 : o 3 = θ - Real.log (v (t0 : F)) := ho 3
    have h4 : o 4 = 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))) := ho 4
    have h5 : o 5 = (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F))) := ho 5
    have h_val_eq_shift := hτ v
    have alg_hom_result := hm v
    have h_v_image := closure_bound_2 v
    have hqv := hq v
    have hAv := hA v
    have h_endo_preserves_filtration := hA' v
    refine ⟨⟨fun s => ?_, ⟨?_, ?_, fun _ => ?_⟩, ?_, ⟨?_, ?_, ?_, fun h => (Bool.false_ne_true h).elim⟩⟩, ?_, ?_⟩
    · fin_cases s
      · show 0 ≤ o 0; rw [h0]; linarith
      · show 0 ≤ o 1; rw [h1]; linarith
      · show 0 ≤ o 2; rw [h2]; linarith
      · show 0 ≤ o 3; rw [h3]; linarith
      · show 0 ≤ o 4; rw [h4]; linarith
      · show 0 ≤ o 5; rw [h5]; linarith
    · rw [h0, h1]; linarith
    · rw [h1, h2]; linarith
    · rw [h0, h2]
    · show ((1 : ℕ) : ℝ) * (o 5 + o 2) = ((r : ℕ) : ℝ) * o 3 + ((1 : ℕ) : ℝ) * (o 4 + o 1)
      rw [h5, h2, h3, h4, h1]; push_cast; ring
    · rw [h0, h1, h2, h3]; linarith
    · rw [h0, h1, h2, h4]; linarith
    · rw [h0, h1, h2, h5]; linarith
    · rw [h1]; linarith
    · rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; linarith

end bounded_height_framework.Flat.paired_orthogonality
