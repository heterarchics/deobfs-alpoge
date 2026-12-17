module
public import Proofs.algebraic_height_bounds_lift

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open MvPolynomial Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

variable {F : Type} [Field F]

private theorem imaginary_unit_rational_independence [CharZero F] {j : F} (hj : j ^ 2 = -1) {a b : ℚ}
    (h : (a : F) + j * b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
    have h_j_in_q : j = ((-a / b : ℚ) : F) := by
      push_cast
      field_simp
      linear_combination h
    have hsq : ((-a / b) ^ 2 : ℚ) = -1 := by
      rw [h_j_in_q] at hj
      exact_mod_cast hj
    nlinarith [sq_nonneg (-a / b)]
  subst hb
  simpa using h

private theorem imaginary_unit_linear_independent [CharZero F] {j : F} (hj : j ^ 2 = -1) :
    LinearIndependent ℚ ![1, j] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  rw [Rat.smul_def, Rat.smul_def, mul_one, mul_comm] at h
  exact imaginary_unit_rational_independence hj h

private theorem quadratic_field_mv_poly_decomposition [NumberField F] (hF : finrank ℚ F = 2) {j : F}
    (hj : j ^ 2 = -1) (K : MvPolynomial (Fin 2) F) :
    ∃ A B : MvPolynomial (Fin 2) ℚ, K = map (Rat.castHom F) A + C j * map (Rat.castHom F) B := by
  have hli := imaginary_unit_linear_independent hj
  have hc : Fintype.card (Fin 2) = finrank ℚ F := by rw [Fintype.card_fin, hF]
  obtain ⟨b, hb1⟩ : ∃ b : Basis (Fin 2) ℚ F, ⇑b = ![1, j] :=
    ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank hc).ge, Basis.coe_mk _ _⟩
  have hb (a : F) : a = (b.repr a 0 : F) + j * b.repr a 1 := by
    conv_lhs => rw [← b.sum_repr a]
    simp [hb1, Fin.sum_univ_two, Rat.smul_def, mul_comm]
  let A (k : Fin 2) : MvPolynomial (Fin 2) ℚ := ∑ m ∈ K.support, monomial m (b.repr (K.coeff m) k)
  have hA (k : Fin 2) (m : Fin 2 →₀ ℕ) : (A k).coeff m = b.repr (K.coeff m) k := by
    simp only [A, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · simp [notMem_support_iff.1 h]
  refine ⟨A 0, A 1, ?_⟩
  ext m
  simpa [hA, coeff_map] using hb (K.coeff m)

private theorem eval_map_cast_commutes [CharZero F] (A : MvPolynomial (Fin 2) ℚ) (x y : ℚ) :
    eval ![(x : F), y] (map (Rat.castHom F) A) = eval ![x, y] A := by
  rw [eval_map, show ((eval ![x, y] A : ℚ) : F) = Rat.castHom F (eval ![x, y] A) from rfl,
    eval₂_comp]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem height_of_two_eq_log_two [NumberField F] : ht (2 : F) = Real.log 2 := by
  rw [show (2 : F) = ((2 : ℤ) : F) by norm_num, height_int_le_natAbs_mul_log2]
  norm_num

private theorem height_natural_number_bound_computable_height_bounds_2 [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  rw [← Int.cast_natCast, height_int_le_natAbs_mul_log2]
  have hpos : (0 : ℝ) < max |((c : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  have hmax : max |((c : ℤ) : ℝ)| 1 ≤ c + 1 := by
    refine max_le ?_ (by linarith [Nat.cast_nonneg (α := ℝ) c])
    simp
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem height_bound_preserved_under_integer_cast [NumberField F] {g : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : bounded_height_number_field_structure g H) : mv_poly_height_bounded_by g (map (Int.castRingHom F) H) := by
  refine ⟨le_trans (Finset.sup_mono (support_map_subset _ H)) hH.1, fun m => ?_⟩
  rw [coeff_map, eq_intCast, height_int_le_natAbs_mul_log2]
  have hm : (H.coeff m).natAbs ≤ 2 ^ g := by
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm).trans hH.2
    · simp [notMem_support_iff.1 hm]
  have h1 : max |((H.coeff m : ℤ) : ℝ)| 1 ≤ 2 ^ g := by
    refine max_le ?_ (one_le_pow₀ one_le_two)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hm
  calc Real.log (max |((H.coeff m : ℤ) : ℝ)| 1) ≤ Real.log (2 ^ g) :=
        Real.log_le_log (lt_max_of_lt_right one_pos) h1
    _ = g * Real.log 2 := Real.log_pow 2 g
    _ ≤ g := mul_le_of_le_one_right (Nat.cast_nonneg _)
        (Real.log_two_lt_d9.le.trans (by norm_num))

private theorem height_bound_with_unit_constant_term [NumberField F] {g c : ℕ} (hc : c ≤ g) {u : F}
    (hu : ht u = 0) : mv_poly_height_bounded_by (g + 2) (X 0 + C (c : F) + C u * X 1) := by
  refine ⟨?_, fun m => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]
      omega
    · rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]
      omega
  · have hX (i : Fin 2) : ht ((X i : MvPolynomial (Fin 2) F).coeff m) ≤ 0 := by
      rw [coeff_X]
      split_ifs <;> simp
    have hC : ht ((C (c : F) : MvPolynomial (Fin 2) F).coeff m) ≤ c := by
      rw [coeff_C]
      split_ifs
      · exact height_natural_number_bound_computable_height_bounds_2 c
      · simp
    have h2 := Real.log_two_lt_d9
    have hcg : (c : ℝ) ≤ g := by exact_mod_cast hc
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, coeff_C_mul]
    refine (height_add_le_log2_add_height_bound_algebraic_independence _ _).trans ?_
    push_cast
    linarith [height_add_le_log2_add_height_bound_algebraic_independence ((X 0 : MvPolynomial (Fin 2) F).coeff m) ((C (c : F)).coeff m),
      height_mul_le_add_height_bound_algebraic_independence u ((X 1 : MvPolynomial (Fin 2) F).coeff m), hX 0, hX 1]

private theorem bind_nonvanishing_conjugate_pair [CharZero F] {j : F} (hj : j ≠ 0) (c : F)
    {P : MvPolynomial (Fin 2) F} (hP : P ≠ 0) :
    bind₁ ![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] P ≠ 0 := by
  have h1 : (C j * C (2 * j)⁻¹ : MvPolynomial (Fin 2) F) = C 2⁻¹ := by
    rw [← C_mul]
    congr 1
    field_simp
  have h2 : (2 * C 2⁻¹ : MvPolynomial (Fin 2) F) = 1 := by
    rw [← map_ofNat C 2, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1]
  have hX : (fun i => bind₁ ![C 2⁻¹ * (X 0 + X 1) - C c, C (2 * j)⁻¹ * (X 0 - X 1)]
      (![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] i)) = X := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, bind₁_X_right,
        bind₁_C_right, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (X 0 - X 1) * h1 + X 0 * h2
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
        map_mul, map_neg, bind₁_X_right, bind₁_C_right, Matrix.cons_val_zero]
      linear_combination -(X 0 - X 1) * h1 + X 1 * h2
  have hinv : bind₁ ![C 2⁻¹ * (X 0 + X 1) - C c, C (2 * j)⁻¹ * (X 0 - X 1)]
      (bind₁ ![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] P) =
        P := by
    rw [bind₁_bind₁, hX, bind₁_X_left]
    rfl
  exact fun h => hP (hinv.symm.trans ((congrArg _ h).trans (map_zero _)))

private theorem eval_vanishes_monotone {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R}
    (h : bounded_algebraic_dependence e t) (he : e ≤ e') : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem lift_preserves_quadratic_descent_algebraic_height_bounds_2_3 : lift_preserves_quadratic_descent_algebraic_height_bounds_2_2 := by
  intro G G' hGG' h_intro_var_38 h_compositum h_no_det_bounds g c F _ _ τ j hF hj hτ hc x y ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    norm_num at hj
  have h_intro_82 : ht j = 0 := by
    have h4 : j ^ 4 = 1 := by linear_combination (j ^ 2 - 1) * hj
    have := ht_pow j 4
    rw [h4, height_one_height_bound_algebraic_independence] at this
    push_cast at this
    linarith [height_elem_nonneg j]
  set P := map (Int.castRingHom F) H with h_p_def_3
  have hPb : mv_poly_height_bounded_by (g + 2) P := (height_bound_preserved_under_integer_cast h_second_component_16).mono (by omega)
  have hP0 : P ≠ 0 := fun h => h_alg_indep_apply (map_injective _ Int.cast_injective (h.trans (map_zero _).symm))
  set Q : Fin 2 → MvPolynomial (Fin 2) F :=
    ![X 0 + C (c : F) + C j * X 1, X 0 + C (c : F) + C (-j) * X 1] with q_zero_eq
  set Q' : Fin 2 → MvPolynomial (Fin 2) F :=
    ![X 0 + C (c : F) + C (-j) * X 1, X 0 + C (c : F) + C j * X 1] with h_q'_def
  have h_ht_neg_zero : ht (-j) = 0 := by rw [height_neg_eq_height_bound_algebraic_independence, h_intro_82]
  have hQ (i : Fin 2) : mv_poly_height_bounded_by (g + 2) (Q i) := by
    fin_cases i
    exacts [height_bound_with_unit_constant_term hc h_intro_82, height_bound_with_unit_constant_term hc h_ht_neg_zero]
  have hQ' (i : Fin 2) : mv_poly_height_bounded_by (g + 2) (Q' i) := by
    fin_cases i
    exacts [height_bound_with_unit_constant_term hc h_ht_neg_zero, height_bound_with_unit_constant_term hc h_intro_82]
  set K := bind₁ Q P with h_k_def_2
  have hK := h_compositum (g + 2) F P Q hPb hQ
  have is_compact_bi_union : map (τ : F →+* F) K = bind₁ Q' P := by
    have algebra_map_in_graded_ideal : (fun i => map (τ : F →+* F) (Q i)) = Q' := by
      funext i
      fin_cases i <;> simp [q_zero_eq, h_q'_def, hτ]
    rw [h_k_def_2, map_bind₁, h_p_def_3, map_map, algebra_map_in_graded_ideal, RingHom.ext_int ((τ : F →+* F).comp _) _]
  have hK' := h_compositum (g + 2) F P Q' hPb hQ'
  rw [← is_compact_bi_union] at hK'
  obtain ⟨A, B, hAB⟩ := quadratic_field_mv_poly_decomposition hF hj K
  have h_coeff_eq_6 (m : Fin 2 →₀ ℕ) : K.coeff m = (A.coeff m : F) + j * B.coeff m := by
    rw [hAB]
    simp [coeff_map]
  set N := 2 * G (g + 2) + 2 with card_def_x
  have h2 := Real.log_two_lt_d9
  have hcoeff (m : Fin 2 →₀ ℕ) :
      ht ((A.coeff m : ℚ) : F) ≤ (N : ℕ) ∧ ht ((B.coeff m : ℚ) : F) ≤ (N : ℕ) := by
    have result_component : τ (K.coeff m) = A.coeff m - j * B.coeff m := by
      rw [h_coeff_eq_6]
      simp [map_ratCast, hτ]
      ring
    have e1 : ((A.coeff m : ℚ) : F) = (K.coeff m + τ (K.coeff m)) / 2 := by
      rw [result_component, h_coeff_eq_6]
      ring
    have e2 : ((B.coeff m : ℚ) : F) = (K.coeff m - τ (K.coeff m)) / (2 * j) := by
      rw [result_component, h_coeff_eq_6]
      field_simp
      ring
    have ceiling_quotient_formula := hK.2 m
    have degree_formula_local_embedding_approximation : ht (τ (K.coeff m)) ≤ G (g + 2) := by simpa [coeff_map] using hK'.2 m
    have unit_shift_lemma := height_mul_le_add_height_bound_algebraic_independence (2 : F) j
    rw [card_def_x, e1, e2]
    push_cast
    constructor
    · linarith [ht_div_le (K.coeff m + τ (K.coeff m)) 2, height_add_le_log2_add_height_bound_algebraic_independence (K.coeff m) (τ (K.coeff m)),
        height_of_two_eq_log_two (F := F)]
    · linarith [ht_div_le (K.coeff m - τ (K.coeff m)) (2 * j),
        ht_sub_le (K.coeff m) (τ (K.coeff m)), height_of_two_eq_log_two (F := F)]
  have hsupp (m : Fin 2 →₀ ℕ) (hm : K.coeff m = 0) : A.coeff m = 0 ∧ B.coeff m = 0 :=
    imaginary_unit_rational_independence hj ((h_coeff_eq_6 m).symm.trans hm)
  have h_valuation_power : eval ![(x : F), y] K = 0 := by
    have boolean_component_weight : (fun i => eval ![(x : F), y] (Q i)) =
        ![(x : F) + c + j * y, (x : F) + c - j * y] := by
      funext i
      fin_cases i
      · simp [q_zero_eq]
      · simp [q_zero_eq]
        ring
    change eval₂Hom (RingHom.id F) _ (bind₁ Q P) = 0
    rw [eval₂Hom_bind₁]
    change eval (fun i => eval ![(x : F), y] (Q i)) P = 0
    rw [boolean_component_weight, h_p_def_3, eval_map, ← h_coeff_degree_3, aeval_def, algebraMap_int_eq]
  rw [hAB, map_add, map_mul, eval_C, eval_map_cast_commutes, eval_map_cast_commutes] at h_valuation_power
  have hxy := imaginary_unit_rational_independence hj h_valuation_power
  have hK0 : K ≠ 0 := bind_nonvanishing_conjugate_pair hj0 _ hP0
  have total_coeff_degree (R : MvPolynomial (Fin 2) ℚ) (hR : ∀ m, K.coeff m = 0 → R.coeff m = 0) :
      R.totalDegree ≤ 3 ^ N := by
    refine le_trans (Finset.sup_mono fun m hm => ?_) (hK.1.trans ?_)
    · exact mem_support_iff.2 fun h => mem_support_iff.1 hm (hR m h)
    · exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans' (by omega)
  have h_j_prime_2 (q : ℚ) (h : ht (q : F) ≤ (N : ℕ)) : prop_rational_bounded_by_g (3 ^ N) q := (h_intro_var_38 F q N).2 h
  have hex : bounded_algebraic_dependence (G (3 ^ N)) ![x, y] := by
    by_cases hA : A = 0
    · have hB : B ≠ 0 := fun hB => hK0 (by rw [hAB, hA, hB]; simp)
      exact h_no_det_bounds (3 ^ N) B hB (total_coeff_degree B fun m h => (hsupp m h).2)
        (fun m => h_j_prime_2 _ (hcoeff m).2) ![x, y] hxy.2
    · exact h_no_det_bounds (3 ^ N) A hA (total_coeff_degree A fun m h => (hsupp m h).1)
        (fun m => h_j_prime_2 _ (hcoeff m).1) ![x, y] hxy.1
  have hG := hGG'.1
  have h1 : g + 2 ≤ G^[1] g := hG.grows_at_least_b_plus_two g
  have h_finrank_bound_6 : 1000 ≤ G^[2] g := hG.thousand_le_double_iterate g
  have hb2 : G (g + 2) ≤ G^[2] g := hG.iterate_bound_apply_g h1
  have h_growth_bound_17 : 2 * G (g + 2) ≤ G^[3] g := hG.entropy_subadditive (by omega) hb2
  have h_vanishing_lift : N ≤ G^[4] g := hG.c_plus_8_le_C h_growth_bound_17 (hG.up (by omega : 2 ≤ G^[2] g) (by norm_num))
  have w_lower_bound : 3 ^ N ≤ G^[5] g := hG.two_pow_q_le_C (hG.up (by omega : 3 ≤ G^[2] g) (by norm_num)) h_vanishing_lift
  exact eval_vanishes_monotone hex (hGG'.le (hG.iterate_bound_apply_g w_lower_bound) (by norm_num))

end valuation_height_bounds_4.algebraic_height_bounds
