module
public import Proofs.derivative_height_bound
public import Proofs.place_bound_existence
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms.weak_weight_structure bounded_height_framework_2.V.primcodable_structure
  bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (mv_polynomial_coefficient_sum_abs mv_polynomial_l1_norm_add_le mv_polynomial_l1_norm_neg mv_polynomial_l1_norm_monomial mv_polynomial_l1_norm_finset_sum_le max_coeff_prod_le_prod_polynomial_l1_norm_height
  mv_polynomial_l1_norm_mul_le max_coeff_pow_le_pow_polynomial_l1_norm_height max_coeff_one_polynomial_l1_norm_height finsupp_apply_le_sum)

section approximation_condition_weighted_triple_approximation

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : bounded_height_number_field_conditions g p)
    (hgh : g ≤ h) : bounded_height_number_field_conditions h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem coeff_bound_zero_coefficient_bound_shift {σ : Type} (h : ℕ) : bounded_height_number_field_conditions h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem one_has_property {σ : Type} (h : ℕ) : bounded_height_number_field_conditions h (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change mv_polynomial_coefficient_sum_abs (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
  rw [max_coeff_one_polynomial_l1_norm_height]
  exact Nat.one_le_two_pow

private theorem coeff_bound_variable_coefficient_bound_shift {σ : Type} (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X _).le, ?_⟩
  change mv_polynomial_coefficient_sum_abs (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, mv_polynomial_l1_norm_monomial, Int.natAbs_one]
  norm_num

private theorem weight_rename_le {σ τ : Type} (e : σ → τ) (p : MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (rename e p) ≤ mv_polynomial_coefficient_sum_abs p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, mv_polynomial_l1_norm_monomial]

private theorem height_rename_height_degree_bounds_2 {σ τ : Type} (e : σ → τ) {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : bounded_height_number_field_conditions g p) : bounded_height_number_field_conditions g (rename e p) :=
  ⟨(totalDegree_rename_le e p).trans hp.1, (weight_rename_le e p).trans hp.2⟩

private theorem evaluation_bound_by_degree {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1) (p : MvPolynomial σ ℤ) :
    w (aeval ξ p) ≤ mv_polynomial_coefficient_sum_abs p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w.1.sum_le _ _).trans ?_
  rw [mv_polynomial_coefficient_sum_abs, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  change w (aeval ξ (monomial s (p.coeff s))) ≤ _
  rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, infinite_place_int_eq_abs,
    Nat.cast_natAbs, Int.cast_abs]
  have H_product_rule : w (s.prod fun i k => ξ i ^ k) ≤ 1 := by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ i)
  exact (mul_le_mul_of_nonneg_left H_product_rule (abs_nonneg _)).trans (mul_one _).le

end approximation_condition_weighted_triple_approximation

section Quotients
variable {K τ : Type} [Field K] {y : τ → K}

private theorem approx_monotone_in_bound_v2 {x : K} {g h : ℕ} (hx : bounded_rational_expression g y x) (hgh : g ≤ h) :
    bounded_rational_expression h y x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding ha hgh, poly_degree_monotone_algebraic_independence_bounding hb hgh, h0, he⟩

private theorem aeval_preserves_approximation {h : ℕ} {p : MvPolynomial τ ℤ} (hp : bounded_height_number_field_conditions h p) :
    bounded_rational_expression h y (aeval y p) :=
  ⟨p, 1, hp, one_has_property h, by simp, by simp⟩

private theorem valuation_bound_inverse {h : ℕ} {x : K} (hx : bounded_rational_expression h y x) : bounded_rational_expression h y x⁻¹ := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  by_cases h0 : x = 0
  · exact ⟨0, 1, coeff_bound_zero_coefficient_bound_shift h, one_has_property h, by simp, by simp [h0]⟩
  · refine ⟨b, a, hb, ha, ?_, ?_⟩
    · rw [← hab]; exact mul_ne_zero corollary_Q h0
    · rw [← hab, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private theorem polynomial_lift_with_degree {ι : Type} [Fintype ι] {h' : ℕ} (a b : ι → MvPolynomial τ ℤ)
    (ha : ∀ l, bounded_height_number_field_conditions h' (a l)) (hb : ∀ l, bounded_height_number_field_conditions h' (b l)) {w : ι → K}
    (hw : ∀ l, aeval y (b l) * w l = aeval y (a l)) {h : ℕ} (p : MvPolynomial ι ℤ)
    (hp : bounded_height_number_field_conditions h p) : ∃ q : MvPolynomial τ ℤ, bounded_height_number_field_conditions (h + Fintype.card ι * h * h') q ∧
      aeval y q = aeval w p * aeval y (∏ l, b l ^ h) := by
  classical
  have hs : ∀ s ∈ p.support, ∀ l, s l ≤ h := fun s hs l =>
    (finsupp_apply_le_sum s l).trans ((le_totalDegree hs).trans hp.1)
  have hfac : ∀ s ∈ p.support, ∀ l, bounded_height_number_field_conditions (h * h') (a l ^ s l * b l ^ (h - s l)) := by
    intro s homogeneous_submodule_as_span l
    have group_action_jet_smoothness : s l + (h - s l) = h := by have := hs s homogeneous_submodule_as_span l; omega
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · calc (a l ^ s l).totalDegree + (b l ^ (h - s l)).totalDegree
          ≤ s l * h' + (h - s l) * h' :=
            add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (ha l).1))
              ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hb l).1))
        _ = h * h' := by rw [← add_mul, group_action_jet_smoothness]
    · change mv_polynomial_coefficient_sum_abs _ ≤ _
      refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
      calc mv_polynomial_coefficient_sum_abs (a l ^ s l) * mv_polynomial_coefficient_sum_abs (b l ^ (h - s l))
          ≤ (2 ^ h') ^ s l * (2 ^ h') ^ (h - s l) :=
            Nat.mul_le_mul ((max_coeff_pow_le_pow_polynomial_l1_norm_height _ _).trans (Nat.pow_le_pow_left (ha l).2 _))
              ((max_coeff_pow_le_pow_polynomial_l1_norm_height _ _).trans (Nat.pow_le_pow_left (hb l).2 _))
        _ = 2 ^ (h * h') := by rw [← pow_add, ← pow_mul, group_action_jet_smoothness, mul_comm]
  have H_product_rule : ∀ s ∈ p.support,
      bounded_height_number_field_conditions (Fintype.card ι * (h * h')) (∏ l, (a l ^ s l * b l ^ (h - s l))) := by
    intro s homogeneous_submodule_as_span
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, ?_⟩
    · refine (Finset.sum_le_sum fun l _ => (hfac s homogeneous_submodule_as_span l).1).trans ?_
      simp
    · change mv_polynomial_coefficient_sum_abs _ ≤ _
      refine (max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans ?_
      refine (Finset.prod_le_prod fun l _ => (hfac s homogeneous_submodule_as_span l).2).trans ?_
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨∑ s ∈ p.support, C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s homogeneous_submodule_as_span => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (H_product_rule s homogeneous_submodule_as_span).1.trans (by rw [mul_assoc]; omega)
  · change mv_polynomial_coefficient_sum_abs _ ≤ _
    refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    calc ∑ s ∈ p.support, mv_polynomial_coefficient_sum_abs (C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)))
        ≤ ∑ s ∈ p.support, (p.coeff s).natAbs * 2 ^ (Fintype.card ι * (h * h')) := by
          refine Finset.sum_le_sum fun s homogeneous_submodule_as_span => (mv_polynomial_l1_norm_mul_le _ _).trans ?_
          rw [C_apply, mv_polynomial_l1_norm_monomial]
          exact Nat.mul_le_mul_left _ (H_product_rule s homogeneous_submodule_as_span).2
      _ = (∑ s ∈ p.support, (p.coeff s).natAbs) * 2 ^ (Fintype.card ι * (h * h')) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ h * 2 ^ (Fintype.card ι * (h * h')) := Nat.mul_le_mul_right _ hp.2
      _ = 2 ^ (h + Fintype.card ι * h * h') := by rw [← pow_add, mul_assoc]
  · have aeval_homogeneous_scaling_independence_valuation : aeval w p = ∑ s ∈ p.support, algebraMap ℤ K (p.coeff s) * ∏ l, w l ^ s l := by
      rw [aeval_def]
      exact eval₂_eq' _ _ _
    rw [aeval_homogeneous_scaling_independence_valuation, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun s homogeneous_submodule_as_span => ?_
    simp only [map_mul, aeval_C, map_prod, map_pow]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    have group_action_jet_smoothness : s l + (h - s l) = h := by have := hs s homogeneous_submodule_as_span l; omega
    rw [← hw l, show aeval y (b l) ^ h = aeval y (b l) ^ s l * aeval y (b l) ^ (h - s l) by
      rw [← pow_add, group_action_jet_smoothness]]
    ring

private theorem integral_composition {ι : Type} [Fintype ι] {w : ι → K} {h h' : ℕ}
    (hw : ∀ l, bounded_rational_expression h' y (w l)) {x : K} (hx : bounded_rational_expression h w x) :
    bounded_rational_expression (h + Fintype.card ι * h * h') y x := by
  choose a b ha hb corollary_Q hab using hw
  obtain ⟨p, q, hp, hq, zero_character_bounded_denominator, hpq⟩ := hx
  obtain ⟨p', hp', hpe⟩ := polynomial_lift_with_degree a b ha hb hab p hp
  obtain ⟨q', hq', h_approx_3⟩ := polynomial_lift_with_degree a b ha hb hab q hq
  have hB : aeval y (∏ l, b l ^ h) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [map_pow]; exact pow_ne_zero _ (corollary_Q l)
  refine ⟨p', q', hp', hq', by rw [h_approx_3]; exact mul_ne_zero zero_character_bounded_denominator hB, ?_⟩
  rw [h_approx_3, hpe, ← hpq]
  ring

end Quotients

section Pair
variable (P : Pair)

private theorem coordinate_is_integral (b : Fin (P.M + 1)) : bounded_rational_expression 1 P.x (P.x b) :=
  ⟨X b, 1, coeff_bound_variable_coefficient_bound_shift b, one_has_property 1, by simp, by simp⟩

private theorem coordinate_ratio_is_integral (j b : Fin (P.M + 1)) :
    bounded_rational_expression 1 P.x (P.x j / P.x b) := by
  refine ⟨X j, X b, coeff_bound_variable_coefficient_bound_shift j, coeff_bound_variable_coefficient_bound_shift b, by simpa using P.x_ne b, ?_⟩
  have := P.x_ne b
  rw [aeval_X, aeval_X]
  field_simp

end Pair

section step_finite_decomposition
variable {G : ℕ → ℕ}

private theorem tower_lower_bound_number_field_approximation_and_witt_vectors (a b : ℕ) : (b + 2) ^ 100 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  have h : 100 ≤ (a + 10) ^ 2 :=
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.pow_le_pow_left (by omega) 100).trans (Nat.pow_le_pow_right (by omega) h)

private theorem G_quadratic_lower_bound (h_det_norm_lower_bound : ∀ b, (b + 2) ^ 100 ≤ G b) (b : ℕ) :
    b * b + 4 * b + 4 ≤ G b := by
  have h := (Nat.pow_le_pow_right (show 0 < b + 2 by omega) (show 2 ≤ 100 by norm_num)).trans
    (h_det_norm_lower_bound b)
  have : (b + 2) ^ 2 = b * b + 4 * b + 4 := by ring
  omega

end step_finite_decomposition

section Sections
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem iterated_G_integrality (h_det_norm_lower_bound : ∀ b, (b + 2) ^ 100 ≤ G b) {g : ℕ}
    (hP : pair_good_condition g P T) {m k N : ℕ} {f : Fin N → P.K} (C : affine_cover_data_matrix_quadratic_forms.abelian_variety_data P m k f)
    (hC : construction_good_condition g C) (left_kernel_of_one_minus_eps : ∀ t a l, bounded_rational_expression (G g) P.x (P.determinant_ratio (C.u t a l)))
    (i : Fin N) : bounded_rational_expression (G (G g)) P.x (f i) := by
  classical
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.fin2_decompose t = 0),
      eval_ratio_polynomial P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : eval_ratio_polynomial P (C.fin2_decompose t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold eval_ratio_polynomial at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have hsq := G_quadratic_lower_bound h_det_norm_lower_bound g
  have hgg := Nat.zero_le (g * g)
  have h1 : 1 ≤ G g := by linarith
  have pow_four_pos : 4 * g ≤ G g := by linarith
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.pseudo_rank_sum × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.fin2_decompose t)) fun j => P.x j / P.x (C.fin2_decompose t))
      fun q => P.determinant_ratio (C.u t q.1 q.2)
  have hW : ∀ l, bounded_rational_expression (G g) P.x (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact approx_monotone_in_bound_v2 (coordinate_is_integral P (C.fin2_decompose t)) h1
    · change bounded_rational_expression _ _ (P.x j / P.x (C.fin2_decompose t))
      exact approx_monotone_in_bound_v2 (coordinate_ratio_is_integral P j (C.fin2_decompose t)) h1
    · exact left_kernel_of_one_minus_eps t a l
  have hX : ∀ q,
      mv_polynomial_coefficient_sum_abs (X q : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.pseudo_rank_sum × Fin m)) ℤ) = 1 :=
    fun q => by rw [X, mv_polynomial_l1_norm_monomial, Int.natAbs_one]
  have total_coeff_degree : (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.pseudo_rank_sum × Fin m)) ℤ)
        ).totalDegree ≤ k + (g + m) := by
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
      refine (totalDegree_mul _ _).trans (add_le_add
        ((totalDegree_rename_le _ _).trans (hC.2.2.1 t i a).1) ?_)
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [totalDegree_X]
  have l_ne_one : mv_polynomial_coefficient_sum_abs (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.pseudo_rank_sum × Fin m)) ℤ))
        ≤ C.pseudo_rank_sum * 2 ^ g := by
    refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
    refine (Nat.mul_le_mul ((max_coeff_pow_le_pow_polynomial_l1_norm_height _ _).trans (by rw [hX, one_pow]))
      ((mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => 2 ^ g) fun a _ => ?_))).trans
      (by simp)
    refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
    refine (Nat.mul_le_mul ((weight_rename_le _ _).trans (hC.2.2.1 t i a).2)
      ((max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans (Finset.prod_le_one fun l _ => (hX _).le))).trans (mul_one _).le
  have h_upper_bound_2 : C.pseudo_rank_sum ≤ 2 ^ g :=
    (show C.pseudo_rank_sum ≤ g by have := hC.1; omega).trans Nat.lt_two_pow_self.le
  have hquot : bounded_rational_expression (G g) W (f i) := by
    refine ⟨_, _,
      poly_degree_monotone_algebraic_independence_bounding (⟨total_coeff_degree.trans (by have := hC.1; omega), l_ne_one.trans ?_⟩ : bounded_height_number_field_conditions (4 * g) _) pow_four_pos,
      poly_degree_monotone_algebraic_independence_bounding (height_rename_height_degree_bounds_2 (Sum.inl ∘ some) (hC.2.1 t).1) (by linarith), ?_, ?_⟩
    · calc C.pseudo_rank_sum * 2 ^ g ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ h_upper_bound_2
        _ = 2 ^ (2 * g) := by ring
        _ ≤ 2 ^ (4 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rwa [aeval_rename]
    · have he := C.expand t i
      unfold eval_ratio_polynomial at he
      simp only [map_mul, map_pow, map_sum, map_prod, aeval_X, aeval_rename]
      change aeval (fun j => P.x j / P.x (C.fin2_decompose t)) (C.s t) * f i =
        P.x (C.fin2_decompose t) ^ k * ∑ a, aeval (fun j => P.x j / P.x (C.fin2_decompose t)) (C.c t i a) *
          ∏ l, P.determinant_ratio (C.u t a l)
      rw [← he]
      have := pow_ne_zero k (P.x_ne (C.fin2_decompose t))
      field_simp
  have hcard : Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.pseudo_rank_sum × Fin m)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hM := hP.1
    have hc := hC.1
    have htm : C.pseudo_rank_sum * m ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    linarith
  refine approx_monotone_in_bound_v2 (integral_composition hW hquot) ?_
  have hh := h_det_norm_lower_bound (G g)
  calc G g + Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.pseudo_rank_sum × Fin m)) * G g * G g
      ≤ G g + G g * G g * G g := by gcongr
    _ ≤ (G g + 2) ^ 3 := by nlinarith
    _ ≤ (G g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G (G g) := hh

end Sections

theorem transfer_number_field_approximation_and_witt_vectors_2 : transfer_number_field_approximation_and_witt_vectors_4 := by
  classical
  intro a₀ G G' matrix_reduction_2 h_tower_var g P T m k N f C hf hP hD hC
  obtain ⟨⟨-, h_growth_axioms⟩, hG'⟩ := matrix_reduction_2
  have h_det_norm_lower_bound : ∀ b, (b + 2) ^ 100 ≤ G b := fun b => (tower_lower_bound_number_field_approximation_and_witt_vectors a₀ b).trans (h_growth_axioms b)
  have fiber_product_construction : id ≤ G := fun b => by
    have := G_quadratic_lower_bound h_det_norm_lower_bound b
    have := Nat.zero_le (b * b)
    simp only [id]
    linarith
  have h_pos_zero_two : ∀ {i : ℕ}, i ≤ 9 → G^[i] g ≤ G' g := fun hi =>
    (Function.monotone_iterate_of_id_le fiber_product_construction hi g).trans (hG' g)
  have hsq := G_quadratic_lower_bound h_det_norm_lower_bound g
  have hgg := Nat.le_mul_self g
  have h_iso : G (G g) ≤ G' g := h_pos_zero_two (i := 2) (by norm_num)
  have wronskian_valuation_bounds : G g ≤ G' g := h_pos_zero_two (i := 1) (by norm_num)
  have h_g_dominates : g ≤ G' g := le_trans (by linarith) wronskian_valuation_bounds
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ G' g := le_trans (by linarith) wronskian_valuation_bounds
  have left_kernel_of_one_minus_eps : ∀ t a l, bounded_rational_expression (G g) P.x (P.determinant_ratio (C.u t a l)) :=
    fun t a l => ((h_tower_var g P T hP).2 hD).2 _ fun i => hC.2.2.2 t a l i
  have cone_witt_cond : ∀ i, bounded_rational_expression (G (G g)) P.x (f i) := iterated_G_integrality h_det_norm_lower_bound hP C hC left_kernel_of_one_minus_eps
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, sieve_bound⟩ := P.proper
  have hcb := hC.1
  let e := (Fintype.equivFin
    {q : Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m // P.determinant_ratio (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  refine ⟨_, C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, ?_, ?_, fun i => approx_monotone_in_bound_v2 (cone_witt_cond i) h_iso,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc C.finsupp_from_box * (C.pseudo_rank_sum * m) ≤ g * (g * g) := by gcongr <;> omega
      _ = g ^ 3 := by ring
  ·
    have hlt : g < 2 ^ g := Nat.lt_two_pow_self
    have hX1 : 1 ≤ 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 5 * g + 1 ≤ G' g := le_trans (by linarith) wronskian_valuation_bounds
    calc C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1)
        ≤ 2 ^ g * (2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g + 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g) := by
          gcongr <;> omega
      _ = 2 ^ (5 * g + 1) := by ring
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) h5
  ·
    intro F _ _ z hz
    have hmem : ∀ {s : ℕ} {y : P.K}, bounded_rational_expression s P.x y → s ≤ G' g → y ∈ z.A :=
      fun hy hs => hz _ (approx_monotone_in_bound_v2 hy hs)
    have hx : ∀ b, P.x b ∈ z.A := fun b => hmem (coordinate_is_integral P b) house_one_le_one_house_function_and_theta_polynomials
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hmem (valuation_bound_inverse (coordinate_is_integral P b)) house_one_le_one_house_function_and_theta_polynomials
    have hf : ∀ i, f i ∈ z.A := fun i => hmem (cone_witt_cond i) h_iso
    have hfi : (f i₀)⁻¹ ∈ z.A := hmem (valuation_bound_inverse (cone_witt_cond i₀)) h_iso
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A :=
      hmem (valuation_bound_inverse (aeval_preserves_approximation (hP.2.2.2 j₀))) h_g_dominates
    have h_in_restrict_support : ∀ t a l, P.determinant_ratio (C.u t a l) ∈ z.A := fun t a l => hmem (left_kernel_of_one_minus_eps t a l) wronskian_valuation_bounds
    have hJi : ∀ t a l, (P.determinant_ratio (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => hmem (valuation_bound_inverse (left_kernel_of_one_minus_eps t a l)) wronskian_valuation_bounds
    have hum : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => hmem (hC.2.2.2 t a l i) h_g_dominates
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => hmem (valuation_bound_inverse (hC.2.2.2 t a l i)) h_g_dominates
    have hy : z.val (f i₀) ≠ 0 := (val_inverse z (hf i₀) hfi hi₀).2
    choose q_parameter bound_A_by_F squared_polynomial_bound hbF huF using fun w : FinitePlace F =>
      finite_place_bound_existence P C z hx hxi hf h_in_restrict_support hum hui hy
        (R := C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1)) (Dvd.intro _ rfl) w
    choose binary_op_e_definable aI h_sum_bound_10 h_b_in_ideal using fun w : InfinitePlace F =>
      infinite_place_bound_existence P C z hx hxi hf h_in_restrict_support hy
        (R := C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1))
        (Lr := 2 ^ g) (continuity_law_structure := 2 ^ g) w
        (fun t ξ hξ => (evaluation_bound_by_degree w ξ hξ _).trans (Nat.cast_le.2 (hC.2.1 t).2.2))
        (fun t i a ξ hξ =>
          (evaluation_bound_by_degree w ξ hξ _).trans (Nat.cast_le.2 (hC.2.2.1 t i a).2))
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
    refine ⟨fun h => hy (congrFun h i₀), fun a => (val_inverse z (h_in_restrict_support _ _ _) (hJi _ _ _) (e a).2).2,
      fun a i => (val_inverse z (hum _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
      fun l w => e.symm ⟨(binary_op_e_definable w, aI w, l), h_sum_bound_10 w l⟩, fun l w => e.symm ⟨(q_parameter w, bound_A_by_F w, l), squared_polynomial_bound w l⟩,
      ?_, ?_, ?_⟩
    · rw [← (val_phi_aeval z P.x hx (P.g j₀)).2]
      exact (val_inverse z (val_phi_aeval z P.x hx (P.g j₀)).1 hgi sieve_bound).2
    · intro w i
      simpa only [Equiv.apply_symm_apply] using h_b_in_ideal w i
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbF w i
    · intro w hR hM l i
      simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end bounded_height_framework_2.V.four_distinct_indices
