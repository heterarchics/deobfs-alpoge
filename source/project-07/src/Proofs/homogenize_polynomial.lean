module
public import Proofs.elliptic_integral_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler

theorem homogenize_nonzero_denom {F : Type} [Field F] {n : ℕ} {φ : F[X]} (hφ : φ.natDegree ≤ n)
    (x : F) {y : F} (hy : y ≠ 0) : homogeneous_form_eval_integral_point_heights n φ x y = y ^ n * φ.eval (x / y) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hφ), Finset.mul_sum, homogeneous_form_eval_integral_point_heights]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have house_pow_le_pow_house : y ^ n = y ^ (n - i) * y ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [house_pow_le_pow_house, div_pow]
  field_simp

theorem div_zero_y {F : Type} [Field F] (n : ℕ) (φ : F[X]) (x : F) :
    homogeneous_form_eval_integral_point_heights n φ x 0 = φ.coeff n * x ^ n := by
  rw [homogeneous_form_eval_integral_point_heights, Finset.sum_eq_single n]
  · simp
  · intro i hi opaque_X_property_from_group_data
    have : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow this]
  · simp

theorem sub_poly_is_primitive {F : Type} [Field F] {n : ℕ} {φ : F[X]} (m : F) (hφ : φ.natDegree ≤ n) :
    bounded_bivariate_polynomial (C (C m) * X ^ n - C φ) n := by
  refine ⟨(natDegree_sub_le_of_le (natDegree_C_mul_X_pow_le _ _) (natDegree_C _).le).trans_eq
      (max_eq_left (Nat.zero_le _)),
    fun i => ?_⟩
  rw [coeff_sub, coeff_C_mul_X_pow, coeff_C]
  split_ifs <;> simp [hφ, (natDegree_sub_le _ _).trans]

theorem sub_poly_is_primitive_nonzero {F : Type} [Field F] {n : ℕ} (φ : F[X]) {m : F} (hm : m ≠ 0) (hn : n ≠ 0) :
    (C (C m) * X ^ n - C φ).IsPrimitive := by
  intro r hr
  have h := (C_dvd_iff_dvd_coeff r _).mp hr n
  simp only [coeff_sub, coeff_C_mul_X_pow, coeff_C, hn, ↓reduceIte, sub_zero] at h
  exact isUnit_of_dvd_unit h (isUnit_C.mpr hm.isUnit)

theorem implication_chain_2_conclusion : implication_chain_2_integral_point_heights := by
  intro intro_3 h_intro_var_4 h_param_13 n hn d
  obtain ⟨B, hB⟩ := h_param_13 n d
  refine ⟨B + n, fun F _ _ hd φ m hφ hm => ?_⟩
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by omega
  have total_coeff_degree : φ.natDegree ≤ n := by rcases hφ.2 with h | h <;> omega
  have hpos : 0 < φ.natDegree := by rcases hφ.2 with h | h <;> omega
  obtain ⟨K, _, _, t, y, -, hK, hM, -⟩ := intro_3 F n φ m (by omega) hm hφ.1 hpos
  have h_solution_exists := hB F hd K _ t y hK (h_intro_var_4 F K n φ m t y hn hm hφ hK hM) hM (sub_poly_is_primitive m total_coeff_degree)
    (sub_poly_is_primitive_nonzero φ hm quadratic_form_real_part_nonnegativity)
  set S := {p : F × F | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m} with hS
  have kernel_nonzero : (S ∩ {p | p.2 ≠ 0}).encard ≤ B := by
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun p : F × F => (p.1 / p.2, 1 / p.2)) ?_ ?_) h_solution_exists
    · rintro ⟨a, b⟩ ⟨hab, hb⟩
      simp only [hS, Set.mem_ofPred_eq, ne_eq] at hab hb ⊢
      rw [homogenize_nonzero_denom total_coeff_degree a hb] at hab
      simp only [evalEval_sub, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_C]
      rw [sub_eq_zero, ← hab, mul_comm, ← mul_assoc, ← mul_pow, one_div_mul_cancel hb, one_pow, one_mul]
    · rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨a', b'⟩ ⟨-, hb'⟩ h
      simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, one_div, inv_inj] at hb hb' h
      obtain ⟨h1, rfl⟩ := h
      rw [div_left_inj' hb] at h1
      rw [h1]
  have house_zero_eq_zero_house_function_and_theta_polynomials : (S ∩ {p | p.2 = 0}).encard ≤ n := by
    classical
    set P : F[X] := C (φ.coeff n) * X ^ n - C m with h_p_def_2
    have hP : P ≠ 0 := by
      intro h
      have h0 := congrArg (coeff · 0) h
      simp only [h_p_def_2, coeff_sub, coeff_C_mul_X_pow, coeff_C, Ne.symm quadratic_form_real_part_nonnegativity, ↓reduceIte,
        coeff_zero, zero_sub, neg_eq_zero] at h0
      exact hm h0
    have hPdeg : P.natDegree ≤ n := (natDegree_sub_le_of_le (natDegree_C_mul_X_pow_le _ _)
      (natDegree_C _).le).trans_eq (max_eq_left (Nat.zero_le _))
    calc (S ∩ {p | p.2 = 0}).encard ≤ ((P.roots.toFinset : Finset F) : Set F).encard := by
          refine Set.encard_le_encard_of_injOn (f := Prod.fst) ?_ ?_
          · rintro ⟨a, b⟩ ⟨hab, hb⟩
            simp only [hS, Set.mem_ofPred_eq] at hab hb
            subst hb
            rw [div_zero_y] at hab
            rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, h_p_def_2]
            simp [hab]
          · rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨a', b'⟩ ⟨-, hb'⟩ h
            simp only [Set.mem_ofPred_eq] at hb hb' h
            simp [h, hb, hb']
      _ = P.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ n := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)
  calc S.encard ≤ (S ∩ {p | p.2 ≠ 0} ∪ S ∩ {p | p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ (S ∩ {p | p.2 ≠ 0}).encard + (S ∩ {p | p.2 = 0}).encard := Set.encard_union_le _ _
    _ ≤ B + n := add_le_add kernel_nonzero house_zero_eq_zero_house_function_and_theta_polynomials
    _ = ((B + n : ℕ) : ℕ∞) := by push_cast; rfl

end valuation_height_bounds_4.Integral
