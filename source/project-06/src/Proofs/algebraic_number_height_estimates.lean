import Proofs.sieve_bilinear_implication_chain

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open NumberField Module bounded_height_framework.height_bound_monomial_system

variable {F : Type} [Field F] [NumberField F]

private theorem discr_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem log_sq_bounded_by_degree_dependent_constant : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ degree_dependent_constant F := by
  have := discr_nonneg (F := F)
  unfold degree_dependent_constant
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem degree_dependent_constant_nonneg : 0 ≤ degree_dependent_constant F :=
  le_trans (by positivity) (log_sq_bounded_by_degree_dependent_constant (F := F))

private theorem clog_two_le_four_d (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem exists_injection_option_fin_to_finset {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem height_one_eq_zero_main_estimates_and_descent : log_house (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [log_house, h]

private theorem height_zero_eq_zero_main_estimates_and_descent : log_house (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [log_house, h]

private theorem house_le_exp_log (x : 𝓞 F) : house (x : F) ≤ Real.exp (log_house x) := by
  rw [log_house, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem basis_element_height_bound_main_estimates_and_descent {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : good_basis F ω)
    (j : Fin (finrank ℚ F)) : log_house (ω j) ≤ degree_dependent_constant F := by
  have hS : 1 ≤ house_bound_algebraic_number_theory_minkowski F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp discr_nonneg
  calc log_house (ω j) ≤ Real.log (house_bound_algebraic_number_theory_minkowski F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.house_bound_by_infinite_places_place_valuation_product_bounds j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, house_bound_algebraic_number_theory_minkowski, Real.log_exp]
    _ ≤ degree_dependent_constant F := by
        unfold degree_dependent_constant
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem hypothesis_pair_simple_instance : hypothesis_pair_simple := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have moller_character_formula : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := exists_injection_option_fin_to_finset (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), clog_two_le_four_d _ moller_character_formula, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact height_one_eq_zero_main_estimates_and_descent.trans_le degree_dependent_constant_nonneg
      | some j => exact basis_element_height_bound_main_estimates_and_descent hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, height_zero_eq_zero_main_estimates_and_descent]
      exact degree_dependent_constant_nonneg
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (degree_dependent_constant F + log_house x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : house_bound_algebraic_number_theory_minkowski F ≤ Real.exp (degree_dependent_constant F) :=
            Real.exp_le_exp.2 log_sq_bounded_by_degree_dependent_constant
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ house_bound_algebraic_number_theory_minkowski F * house (x : F) := hω.repr_coeff_bound x j
            _ ≤ Real.exp (degree_dependent_constant F) * Real.exp (log_house x) :=
              mul_le_mul hS (house_le_exp_log x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (degree_dependent_constant F + log_house x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
