module
public import Proofs.counting_bound_height
public import Proofs.eval_height_fiber_bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer

open NumberField Height Real Module Polynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_conjectures valuation_height_bounds_4.heights_valuations_kahler

namespace height_and_cardinality_bounds

def eval_ratio_height_and_cardinality_bounds {k : Type} [Field k] (A : k[X][X]) (B : k[X]) (z : ℚ × ℚ) : k :=
  A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)

variable {F : Type} [Field F] [NumberField F]

theorem log_height_bound_rational_height_and_cardinality_bounds (q : ℚ) : logHeight₁ (q : F) ≤ 2 * finrank ℚ F * logHeight₁ q := by
  have hR : (1 : ℝ) ≤ (max q.num.natAbs q.den : ℕ) := by exact_mod_cast le_max_of_le_right q.den_pos
  have hnum : logHeight₁ (q.num : F) ≤ finrank ℚ F * log (max q.num.natAbs q.den : ℕ) := by
    refine bounded_height_framework.elliptic_curve_height_bounds_2.elliptic_torsion_height_bounds.logHeight_bound_by_abs q.num hR ?_
    have h1 : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast le_max_left _ _
  have hden : logHeight₁ (q.den : F) ≤ finrank ℚ F * log (max q.num.natAbs q.den : ℕ) := by
    refine (bounded_height_framework.elliptic_curve_height_bounds_2.elliptic_torsion_height_bounds.logHeight_of_nat_bound (F := F) q.den).trans ?_
    gcongr
    exact_mod_cast le_max_right _ _
  rw [Rat.cast_def, div_eq_mul_inv, Rat.logHeight₁_eq_log_max]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  linarith

theorem condition_monotone_in_degree_degree_bounds_and_monotonicity {d n : ℕ} {J J' : ℝ} {A : F[X][X]} {B : F[X]}
    (h : bounded_degree_poly_pair (fun c : F => logHeight₁ c ≤ J) d n A B) (left_kernel_of_one_minus_eps : J ≤ J') :
    bounded_degree_poly_pair (fun c : F => logHeight₁ c ≤ J') d n A B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i j => (h.2.2.2.2.1 i j).trans left_kernel_of_one_minus_eps, fun j => (h.2.2.2.2.2 j).trans left_kernel_of_one_minus_eps⟩

variable {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)}

open scoped Classical in
theorem zero_set_card_bound {k : Type} [Field k] [CharZero k] (common : common_zeros_bound) (hP : P.Monic)
    (hirr : Irreducible P) (total_coeff_degree : bounded_bivariate_polynomial P n) (hT : bounded_height_rational_points P J T) {H : k[X][X]} (hH : H ≠ 0)
    (hlt : H.natDegree < P.natDegree) (hc : ∀ i, (H.coeff i).natDegree ≤ n) :
    (T.filter fun z : ℚ × ℚ => H.evalEval (z.1 : k) (z.2 : k) = 0).card ≤ 16 * n ^ 3 := by
  have h := common k n P H hP hirr total_coeff_degree hH hlt hc
  have hsub : ((T.filter fun z : ℚ × ℚ => H.evalEval (z.1 : k) (z.2 : k) = 0 : Finset _) : Set (ℚ × ℚ)) ⊆
      {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0} := by
    intro z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨(hT z hz.1).2.2, hz.2⟩
  have := (Set.encard_le_encard hsub).trans h
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

theorem fiber_card_bound_evaluation_height_bounds (common : common_zeros_bound) (hP : P.Monic) (hirr : Irreducible P) (total_coeff_degree : bounded_bivariate_polynomial P n)
    (hT : bounded_height_rational_points P J T) (hpos : 0 < P.natDegree) (c : ℚ) :
    (T.filter fun z => z.1 = c).card ≤ 16 * n ^ 3 := by
  have hn : 1 ≤ n := hpos.trans_le total_coeff_degree.1
  refine le_trans (Finset.card_le_card ?_) (zero_set_card_bound (k := ℚ) common hP hirr total_coeff_degree hT
    (H := C (X - C c)) (C_ne_zero.mpr (X_sub_C_ne_zero _)) (by rw [natDegree_C]; exact hpos) ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rw [evalEval_C]
    simp [hz.2]
  · intro i
    rw [coeff_C]
    split_ifs
    · rw [natDegree_X_sub_C]; exact hn
    · simp

open scoped Classical in
theorem level_set_card_bound (common : common_zeros_bound) (hP : P.Monic) (hirr : Irreducible P) (total_coeff_degree : bounded_bivariate_polynomial P n)
    (hT : bounded_height_rational_points P J T) {S : F → Prop} {A : F[X][X]} {B : F[X]} (hAB : bounded_degree_poly_pair S P.natDegree n A B)
    (hnc : ∀ c, A ≠ C (C c * B)) {s : Finset (ℚ × ℚ)} (hs : s ⊆ T)
    (hB : ∀ z ∈ s, B.eval (z.1 : F) ≠ 0) (c : F) :
    (s.filter fun z => eval_ratio_height_and_cardinality_bounds A B z = c).card ≤ 16 * n ^ 3 := by
  obtain ⟨normalized_cross_term, h_chart_def, -, h_l1_norm_height, -, -⟩ := hAB
  refine le_trans (Finset.card_le_card ?_) (zero_set_card_bound common hP hirr total_coeff_degree hT
    (H := A - C (C c * B)) (sub_ne_zero.mpr (hnc c)) ?_ ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hs hz.1, ?_⟩
    have h := hz.2
    rw [eval_ratio_height_and_cardinality_bounds, div_eq_iff (hB z hz.1)] at h
    rw [evalEval_sub, evalEval_C, h]
    simp
  · refine (natDegree_sub_le _ _).trans_lt ?_
    rw [natDegree_C]
    exact max_lt normalized_cross_term (by omega)
  · intro i
    rw [coeff_sub, coeff_C]
    refine (natDegree_sub_le _ _).trans (max_le (h_chart_def i) ?_)
    split_ifs
    · exact (natDegree_C_mul_le c B).trans h_l1_norm_height
    · simp

end height_and_cardinality_bounds

open height_and_cardinality_bounds in
theorem lift_preserves_zero_set_cardinality_bound_monic_lift_counting_bound (common : common_zeros_bound) (meet : cardinality_bound_conjecture_height_bound_conjectures_2) (G G' : ℕ → ℕ) (hG : Lift G G')
    (line : line_counting_bound G) : height_and_cardinality_bounds G' := by
  classical
  intro n J P T F _ _ left_kernel_of_one_minus_eps hP hirr total_coeff_degree hT hF hD
  obtain ⟨A, A', B, e, E, hA, -, hnc, he, bilinear_form_action_on_e_j, hE, h_17⟩ := hD
  have hpos : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hA.1
  have hfin : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF.1
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_log_two_nonneg : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_ne_2 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    simpa using mul_le_mul hfin h_log_two_nonneg (log_nonneg (by norm_num)) hn
  have hq : ∀ q : ℚ, logHeight₁ q ≤ J → logHeight₁ (q : F) ≤ n * (2 * J) := fun q hq' => by
    have h := log_height_bound_rational_height_and_cardinality_bounds (F := F) q
    nlinarith [mul_le_mul hfin hq' (zero_le_logHeight₁ q) hn]
  have moller_character_formula : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr (he.ne (by decide))
  have log_height_bound : ∀ x a, logHeight₁ (x - e a) ≤ n + logHeight₁ x + J := fun x a => by
    have := logHeight₁_sub_le x (e a)
    rw [totalWeight_eq_finrank] at this
    linarith [bilinear_form_action_on_e_j a]
  have diagram_ideal_equality : ∀ x y : F, logHeight₁ (x / y) ≤ logHeight₁ x + logHeight₁ y := fun x y => by
    rw [div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  obtain ⟨J', hJ'⟩ : ∃ J', J' = 20 * ((n : ℝ) + 1) ^ 4 * J := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = 20 * (n + 1) ^ 5 := ⟨_, rfl⟩
  have imaginary_part_inequality : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  have disjoint_not_mem : (n : ℝ) + J ≤ ((n : ℝ) + 1) ^ 4 * J := by
    have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have h_period_domain_exists : J ≤ ((n : ℝ) + 1) ^ 4 * J := le_mul_of_one_le_left j_squared_eq_neg_one imaginary_part_inequality
  have hφ : ∀ z ∈ T, logHeight₁ ((eval_ratio_height_and_cardinality_bounds A B z - e 0) / (e 1 - e 0)) ≤ J' := by
    intro z hz
    have hu : logHeight₁ (eval_ratio_height_and_cardinality_bounds A B z) ≤ 8 * ((n : ℝ) + 1) ^ 4 * (2 * J) :=
      evaluation_height_bounds.evalEval_div_logHeight_bound (condition_monotone_in_degree_degree_bounds_and_monotonicity hA (J' := 2 * J) (by linarith)) total_coeff_degree.1 hfin
        (by linarith) (hq _ (hT z hz).1) (hq _ (hT z hz).2.1)
    have h1 := log_height_bound (eval_ratio_height_and_cardinality_bounds A B z) 0
    have h2 := log_height_bound (e 1) 0
    have h3 := diagram_ideal_equality (eval_ratio_height_and_cardinality_bounds A B z - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [bilinear_form_action_on_e_j 1]
  have is_homogeneous_2 : logHeight₁ ((e 2 - e 0) / (e 1 - e 0)) ≤ J' := by
    have h1 := log_height_bound (e 2) 0
    have h2 := log_height_bound (e 1) 0
    have h3 := diagram_ideal_equality (e 2 - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [bilinear_form_action_on_e_j 1, bilinear_form_action_on_e_j 2]
  obtain ⟨T₁, hT₁⟩ : ∃ s, s = T.filter fun z => z.1 ∉ E := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ s, s = T₁.filter fun z => ∏ a, (eval_ratio_height_and_cardinality_bounds A B z - e a) ≠ 0 := ⟨_, rfl⟩
  have hm₁ : ∀ z, z ∈ T₁ ↔ z ∈ T ∧ z.1 ∉ E := fun z => by rw [hT₁, Finset.mem_filter]
  have hm₂ : ∀ z, z ∈ T₂ ↔ z ∈ T₁ ∧ ∏ a, (eval_ratio_height_and_cardinality_bounds A B z - e a) ≠ 0 := fun z => by rw [hT₂, Finset.mem_filter]
  have hsq : ∀ z ∈ T₁, eval_ratio_height_and_cardinality_bounds A' B z ^ 2 = ∏ a, (eval_ratio_height_and_cardinality_bounds A B z - e a) := fun z hz =>
    (h_17 z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).2
  have hB₁ : ∀ z ∈ T₁, B.eval (z.1 : F) ≠ 0 := fun z hz => (h_17 z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).1
  have bounded_integral_power_and_root : ∀ z ∈ T₂, prod_x_minus_elements ![1, (e 2 - e 0) / (e 1 - e 0)] ((eval_ratio_height_and_cardinality_bounds A B z - e 0) / (e 1 - e 0)) =
      eval_ratio_height_and_cardinality_bounds A' B z ^ 2 / (e 1 - e 0) ^ 3 := fun z hz => by
    rw [evaluation_height_bounds.three_point_lagrange_identity e moller_character_formula, hsq z ((hm₂ z).1 hz).1]
  have boolean_component_weight : ∀ z ∈ T₂, eval_ratio_height_and_cardinality_bounds A' B z ≠ 0 := fun z hz h0 => by
    apply ((hm₂ z).1 hz).2
    rw [← hsq z ((hm₂ z).1 hz).1, h0]
    simp
  have hrn : ∀ z ∈ T₂, prod_x_minus_elements ![1, (e 2 - e 0) / (e 1 - e 0)] ((eval_ratio_height_and_cardinality_bounds A B z - e 0) / (e 1 - e 0)) ≠ 0 :=
    fun z hz => by rw [bounded_integral_power_and_root z hz]; exact div_ne_zero (pow_ne_zero _ (boolean_component_weight z hz)) (pow_ne_zero _ moller_character_formula)
  have hnn' : n + 1 ≤ n' := by
    have : n + 1 ≤ (n + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have h_analytic_at_2 : ((T₂.image fun z => (eval_ratio_height_and_cardinality_bounds A B z - e 0) / (e 1 - e 0)).card : ℝ) ≤ G n' * exp (J' / (n' + 1)) := by
    refine line 1 n' J' F ![1, (e 2 - e 0) / (e 1 - e 0)] (fun _ => 0) _ (by omega) ⟨hF.1.trans (by omega), ?_⟩
      ?_ (evaluation_height_bounds.three_point_injective_property e he) ?_ ?_ ?_
    · rw [hJ']; linarith [hF.2]
    · rw [hJ']; nlinarith
    · intro j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, logHeight₁_one]
        rw [hJ']; positivity
      · simpa using is_homogeneous_2
    · intro _
      rw [logHeight₁_zero, hJ']
      positivity
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hrn z hz, hφ z ((hm₁ z).1 ((hm₂ z).1 hz).1).1, fun x₀ hx₀ => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx₀
      have hm := meet F 2 1 _ _ _ (eval_ratio_height_and_cardinality_bounds A' B z / eval_ratio_height_and_cardinality_bounds A' B w) (evaluation_height_bounds.three_point_injective_property e he) (hrn z hz)
        (hrn w hw) (by rw [bounded_integral_power_and_root z hz, bounded_integral_power_and_root w hw]; field_simp [boolean_component_weight w hw, moller_character_formula])
      norm_num [Nat.choose] at hm
      refine (bounded_height_framework.height_bound_conjectures.inner_product_norm.height_one_measure_subset_monotone
        ((bounded_height_framework.height_bound_conjectures.inner_product_norm.nonvanishing_locus_finite bounded_height_framework.height_valuation_decomposition.height_one_spectrum_main_finiteness _ (hrn z hz)).subset
          Set.sdiff_subset) (Set.sdiff_subset_sdiff_right Set.subset_union_left)).trans ?_
      have : (n : ℝ) ≤ n' := by exact_mod_cast (Nat.le_succ n).trans hnn'
      linarith
  have exp_nilpotent_intertiner : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    rw [exp_le_exp, hJ', hn', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hc1 : (T.filter fun z => z.1 ∈ E).card ≤ 16 * n ^ 3 * n := by
    refine (Finset.card_le_mul_card_image (f := fun z : ℚ × ℚ => z.1) _ (16 * n ^ 3)
      fun c _ => ?_).trans ?_
    · refine le_trans (Finset.card_le_card ?_) (fiber_card_bound_evaluation_height_bounds common hP hirr total_coeff_degree hT hpos c)
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1.1, hz.2⟩
    · gcongr
      refine (Finset.card_le_card ?_).trans hE
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hz).2
  have norm_inv_two_complex_le_one : (T₁.filter fun z => ¬∏ a, (eval_ratio_height_and_cardinality_bounds A B z - e a) ≠ 0).card ≤ 16 * n ^ 3 * 3 := by
    refine (Finset.card_le_mul_card_image (f := fun z => eval_ratio_height_and_cardinality_bounds A B z) _ (16 * n ^ 3) fun c _ => ?_).trans ?_
    · refine level_set_card_bound common hP hirr total_coeff_degree hT hA hnc ?_ ?_ c
      · intro z hz
        exact ((hm₁ z).1 (Finset.mem_filter.mp hz).1).1
      · intro z hz
        exact hB₁ z (Finset.mem_filter.mp hz).1
    · gcongr
      refine (Finset.card_le_card (t := Finset.univ.image e) ?_).trans (Finset.card_image_le.trans (by simp))
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      have h := (Finset.mem_filter.mp hz).2
      obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp (not_not.mp h)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (sub_eq_zero.mp ha).symm⟩
  have hc3 : T₂.card ≤ 16 * n ^ 3 * (T₂.image fun z => (eval_ratio_height_and_cardinality_bounds A B z - e 0) / (e 1 - e 0)).card := by
    refine Finset.card_le_mul_card_image _ _ fun x hx => ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    refine le_trans (Finset.card_le_card ?_) (level_set_card_bound common hP hirr total_coeff_degree hT hA hnc
      (s := T₁) (fun z hz => ((hm₁ z).1 hz).1) hB₁ (eval_ratio_height_and_cardinality_bounds A B w))
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨((hm₂ z).1 hz.1).1, ?_⟩
    have h := hz.2
    rwa [div_left_inj' moller_character_formula, sub_left_inj] at h
  have hs1 : (T.filter fun z => z.1 ∈ E).card + T₁.card = T.card := by
    rw [hT₁]; exact Finset.card_filter_add_card_filter_not _
  have pfaffian_as_determinant_of_submatrix : (T₁.filter fun z => ¬∏ a, (eval_ratio_height_and_cardinality_bounds A B z - e a) ≠ 0).card + T₂.card = T₁.card := by
    rw [hT₂, add_comm]; exact Finset.card_filter_add_card_filter_not _
  have hN : (T.card : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
      16 * n ^ 3 * (T₂.image fun z => (eval_ratio_height_and_cardinality_bounds A B z - e 0) / (e 1 - e 0)).card := by
    have : T.card ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
        16 * n ^ 3 * (T₂.image fun z => (eval_ratio_height_and_cardinality_bounds A B z - e 0) / (e 1 - e 0)).card := by linarith
    exact_mod_cast this
  have h_gap_strict : ((16 * n ^ 3 * n + 16 * n ^ 3 * 3 + 16 * n ^ 3 * G (20 * (n + 1) ^ 5) : ℕ) : ℝ) ≤ G' n := by
    exact_mod_cast evaluation_height_bounds.support_size_decreases hG n
  push_cast at h_gap_strict
  rw [hn'] at h_analytic_at_2
  have fourier_parity : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have hX := h_analytic_at_2.trans (mul_le_mul_of_nonneg_left (hn' ▸ exp_nilpotent_intertiner) (Nat.cast_nonneg _))
  have hc : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hX hc, mul_le_mul_of_nonneg_right h_gap_strict (exp_pos (J / (n + 1))).le,
    mul_le_mul_of_nonneg_left fourier_parity (by positivity : (0 : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3)]

end valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
