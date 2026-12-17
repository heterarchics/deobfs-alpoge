import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.derivation_interpolation_data.nonarchimedean_coefficient_bounds
open MvPolynomial

variable {F : Type} [Field F]

private lemma abs_val_nat_le_id (v : AbsoluteValue F ℝ) (m : ℕ) : v (m : F) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    calc v ((m : F) + 1) ≤ v (m : F) + v 1 := v.add_le _ _
      _ ≤ m + 1 := by rw [map_one]; linarith

private lemma abs_value_of_integer_le_abs_real (v : AbsoluteValue F ℝ) (a : ℤ) : v (a : F) ≤ a.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simpa using abs_val_nat_le_id v m
  · simpa using abs_val_nat_le_id v m

private lemma abs_val_prod_monomial_coeff {ι α : Type} (v : AbsoluteValue F ℝ) (s : Finset α) (f : α → MvPolynomial ι F)
    (b : α → ℝ) (h : ∀ a ∈ s, ∃ m x, f a = monomial m x ∧ v x ≤ b a) :
    ∃ m x, ∏ a ∈ s, f a = monomial m x ∧ v x ≤ ∏ a ∈ s, b a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by rw [Finset.prod_empty, ← C_apply, C_1], by simp⟩
  | insert a s ha ih =>
    obtain ⟨m, x, hf, hx⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨m', x', hp, hx'⟩ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    refine ⟨m + m', x * x', ?_, ?_⟩
    · rw [Finset.prod_insert ha, hf, hp, monomial_mul_monomial]
    · rw [Finset.prod_insert ha, map_mul]
      exact mul_le_mul hx hx' (v.nonneg _) ((v.nonneg _).trans hx)

private lemma aeval_monomial_coeff_bound {σ ι : Type} (v : AbsoluteValue F ℝ) (φ : σ → MvPolynomial ι F) (B : ℝ)
    (hφ : ∀ l, ∃ m x, φ l = monomial m x ∧ v x ≤ B) (μ : σ →₀ ℕ) (a : ℤ) :
    ∃ m x, aeval φ (monomial μ a) = monomial m x ∧ v x ≤ v (a : F) * B ^ (μ.sum fun _ e => e) := by
  have H_product_rule := abs_val_prod_monomial_coeff v μ.support (fun l => φ l ^ μ l) (fun l => B ^ μ l) fun l _ => by
    obtain ⟨m, x, hm, hx⟩ := hφ l
    exact ⟨μ l • m, x ^ μ l, by rw [hm, monomial_pow], by
      rw [map_pow]; exact pow_le_pow_left₀ (v.nonneg _) hx _⟩
  obtain ⟨m, x, hm, hx⟩ := H_product_rule
  refine ⟨m, (a : F) * x, ?_, ?_⟩
  · rw [aeval_monomial, MvPolynomial.algebraMap_apply, algebraMap_int_eq, eq_intCast, Finsupp.prod, hm,
      C_mul_monomial]
  · rw [map_mul, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left hx (v.nonneg _)

private lemma aeval_poly_coeff_bound {σ ι : Type} (v : AbsoluteValue F ℝ) (φ : σ → MvPolynomial ι F) (B : ℝ)
    (hB : 1 ≤ B) (hφ : ∀ l, ∃ m x, φ l = monomial m x ∧ v x ≤ B) (P : MvPolynomial σ ℤ) (n : ℕ)
    (hP : P.totalDegree ≤ n) (μ : σ →₀ ℕ) (hμ : μ ∈ P.support) (γ : ι →₀ ℕ) :
    v ((aeval φ (monomial μ (P.coeff μ))).coeff γ) ≤ v (P.coeff μ : F) * B ^ n := by
  classical
  obtain ⟨m, x, hm, hx⟩ := aeval_monomial_coeff_bound v φ B hφ μ (P.coeff μ)
  have house_pow_le_pow_house : B ^ (μ.sum fun _ e => e) ≤ B ^ n := pow_le_pow_right₀ hB ((le_totalDegree hμ).trans hP)
  rw [hm, coeff_monomial]
  split_ifs
  · exact hx.trans (mul_le_mul_of_nonneg_left house_pow_le_pow_house (v.nonneg _))
  · rw [map_zero]; exact mul_nonneg (v.nonneg _) (by positivity)

private lemma mv_poly_support_card_bound_height_and_support_cardinality_bounds {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℤ) (n : ℕ)
    (hσ : Fintype.card σ ≤ n) (hP : P.totalDegree ≤ n) : P.support.card ≤ (n + 1) ^ n := by
  have hle : ∀ μ ∈ P.support, ∀ l, μ l ≤ n := by
    intro μ hμ l
    refine le_trans ?_ ((le_totalDegree hμ).trans hP)
    by_cases hl : l ∈ μ.support
    · exact Finset.single_le_sum (f := fun i => μ i) (fun _ _ => Nat.zero_le _) hl
    · rw [Finsupp.mem_support_iff, not_not] at hl
      rw [hl]; exact Nat.zero_le _
  calc P.support.card ≤ (Finset.univ : Finset (σ → Fin (n + 1))).card :=
        Finset.card_le_card_of_injOn (fun μ l => (⟨μ l % (n + 1), Nat.mod_lt _ n.succ_pos⟩ : Fin (n + 1))) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
          fun μ hμ μ' hμ' h => Finsupp.ext fun l => by
            have hl := congrArg Fin.val (congrFun h l)
            dsimp only at hl
            rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle μ hμ l)),
              Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle μ' hμ' l))] at hl
    _ = (n + 1) ^ Fintype.card σ := by simp
    _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right n.succ_pos hσ

theorem coefficient_bound_substituted_polynomials : coefficient_bound_statement := by
  intro κ τ F _ _ _ _ _ c z n S s r e v hcard hD i γ
  set B := max 1 (⨆ k, v (c k))
  have hB : 1 ≤ B := le_max_left _ _
  have hc : ∀ k, v (c k) ≤ B := fun k => (le_ciSup (f := fun k => v (c k)) (Finite.bddAbove_range _) k).trans (le_max_right _ _)
  set φ : κ ⊕ τ → MvPolynomial (Fin r) F :=
    Sum.elim (fun k => C (c k)) fun t => if h : t = s then 1 else X (e.symm ⟨t, h⟩) with phi_def
  have hφ : ∀ l, ∃ m x, φ l = monomial m x ∧ v x ≤ B := by
    rintro (k | t)
    · exact ⟨0, c k, C_apply, hc k⟩
    · by_cases h : t = s
      · subst h
        exact ⟨0, 1, by simp [phi_def, ← C_apply], by simpa using hB⟩
      · exact ⟨Finsupp.single (e.symm ⟨t, h⟩) 1, 1, by simp [phi_def, h, X], by simpa using hB⟩
  set P := S.R (.inr (e i).1)
  have h_j_bound_5 := S.small _ ((hD _).2 (e i).2)
  have total_coeff_degree : P.totalDegree ≤ n := h_j_bound_5.2.1
  have exp_nilpotent_intertiner : substituted_polynomial c s e S.R i = ∑ μ ∈ P.support, aeval φ (monomial μ (P.coeff μ)) := by
    rw [substituted_polynomial, ← map_sum, ← as_sum]
  have log_height_bound := aeval_poly_coeff_bound v φ B hB hφ P n total_coeff_degree
  rw [exp_nilpotent_intertiner, coeff_sum]
  constructor
  · calc v (∑ μ ∈ P.support, (aeval φ (monomial μ (P.coeff μ))).coeff γ)
        ≤ ∑ μ ∈ P.support, v ((aeval φ (monomial μ (P.coeff μ))).coeff γ) := v.sum_le _ _
      _ ≤ ∑ _μ ∈ P.support, (n : ℝ) * B ^ n := Finset.sum_le_sum fun μ hμ => (log_height_bound μ hμ γ).trans
          (mul_le_mul_of_nonneg_right ((abs_value_of_integer_le_abs_real v _).trans (by exact_mod_cast h_j_bound_5.2.2 μ))
            (by positivity))
      _ = P.support.card * ((n : ℝ) * B ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1) ^ n : ℕ) * ((n : ℝ) * B ^ n) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast mv_poly_support_card_bound_height_and_support_cardinality_bounds P n (le_of_eq_of_le rfl hcard) total_coeff_degree) (by positivity)
      _ = coeff_magnitude_bound n * B ^ n := by rw [coeff_magnitude_bound]; push_cast; ring
  · intro boolean_component_weight
    refine (boolean_component_weight.apply_sum_le).trans (Real.iSup_le (fun μ => (log_height_bound μ.1 μ.2 γ).trans ?_) (by positivity))
    calc v (P.coeff μ.1 : F) * B ^ n ≤ 1 * B ^ n := mul_le_mul_of_nonneg_right
          (boolean_component_weight.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v)) (by positivity)
      _ = B ^ n := one_mul _

end bounded_height_framework.derivation_interpolation_data.nonarchimedean_coefficient_bounds
