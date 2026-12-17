module
public import Proofs.integral_point_height_bounds
public import Proofs.fast_growing_iterate_bounds
public import Proofs.homogenize_polynomial_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

private lemma fiber_zero_encard_le_n {F : Type} [Field F] {n : ℕ} (φ : F[X]) {m : F} (hm : m ≠ 0) (quadratic_form_real_part_nonnegativity : n ≠ 0) :
    ({p : F × F | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m} ∩ {p | p.2 = 0}).encard ≤ n := by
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
  calc _ ≤ ((P.roots.toFinset : Finset F) : Set F).encard := by
        refine Set.encard_le_encard_of_injOn (f := Prod.fst) ?_ ?_
        · rintro ⟨a, b⟩ ⟨hab, hb⟩
          simp only [Set.mem_ofPred_eq] at hab hb
          subst hb
          rw [div_zero_y] at hab
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, h_p_def_2]
          simp [hab]
        · rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨a', b'⟩ ⟨-, hb'⟩ h
          simp only [Set.mem_ofPred_eq] at hb hb' h
          simp [h, hb, hb']
    _ = P.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ n := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)

theorem lift_preserves_property_main_integral_point_heights : lift_preserves_property_with_hypotheses := by
  intro intro_3 h_intro_var_4 G G' hG h_param_17 n hn F _ _ φ m hφ hm
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by omega
  have total_coeff_degree : φ.natDegree ≤ n := by rcases hφ.2 with h | h <;> omega
  have hpos : 0 < φ.natDegree := by rcases hφ.2 with h | h <;> omega
  obtain ⟨K, _, _, t, y, -, hK, hM, -⟩ := intro_3 F n φ m (by omega) hm hφ.1 hpos
  have h_solution_exists := h_param_17 n F K _ t y hK (h_intro_var_4 F K n φ m t y hn hm hφ hK hM) hM (sub_poly_is_primitive m total_coeff_degree)
    (sub_poly_is_primitive_nonzero φ hm quadratic_form_real_part_nonnegativity)
  set S := {p : F × F | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m} with hS
  set b := n + finrank ℚ F
  have kernel_nonzero : (S ∩ {p | p.2 ≠ 0}).encard ≤ G b := by
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun p : F × F => (p.1 / p.2, 1 / p.2)) ?_ ?_) h_solution_exists
    · rintro ⟨a, c⟩ ⟨hac, hc⟩
      simp only [hS, Set.mem_ofPred_eq, ne_eq] at hac hc ⊢
      rw [homogenize_nonzero_denom total_coeff_degree a hc] at hac
      simp only [evalEval_sub, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_C]
      rw [sub_eq_zero, ← hac, mul_comm, ← mul_assoc, ← mul_pow, one_div_mul_cancel hc, one_pow, one_mul]
    · rintro ⟨a, c⟩ ⟨-, hc⟩ ⟨a', c'⟩ ⟨-, hc'⟩ h
      simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, one_div, inv_inj] at hc hc' h
      obtain ⟨h1, rfl⟩ := h
      rw [div_left_inj' hc] at h1
      rw [h1]
  obtain ⟨hlt, -, -, hmono, h_growth_3, -⟩ := growth_hierarchy_axioms_holds G hG.1
  have wronskian_valuation_bounds_2 : G b ≤ G^[1] b := by rw [Function.iterate_one]
  have hn1 : n ≤ G^[1] b := (Nat.le_add_right n _).trans ((hlt b).le.trans wronskian_valuation_bounds_2)
  have hsum : G b + n ≤ G' b :=
    ((h_growth_3 1 b _ _ wronskian_valuation_bounds_2 hn1).1.trans (hmono 2 99 b b (by norm_num) le_rfl)).trans (hG.2 b)
  calc S.encard ≤ (S ∩ {p | p.2 ≠ 0} ∪ S ∩ {p | p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ (S ∩ {p | p.2 ≠ 0}).encard + (S ∩ {p | p.2 = 0}).encard := Set.encard_union_le _ _
    _ ≤ G b + n := add_le_add kernel_nonzero (fiber_zero_encard_le_n φ hm quadratic_form_real_part_nonnegativity)
    _ ≤ G' b := by exact_mod_cast hsum

end valuation_height_bounds_4.Integral
