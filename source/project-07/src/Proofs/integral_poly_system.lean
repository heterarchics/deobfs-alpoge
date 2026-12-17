module
public import Proofs.integral_point_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

def integral_polynomial_system (n : ℕ) : Fin 3 → MvPolynomial ((Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) ℤ :=
  ![∑ i : Fin (n + 1), MvPolynomial.X (.inl (.inl i)) * MvPolynomial.X (.inr (.inl ())) ^ (i : ℕ) *
        MvPolynomial.X (.inr (.inr 0)) ^ (n - i) - MvPolynomial.X (.inl (.inr 0)),
    MvPolynomial.X (.inr (.inr 1)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inr 0)) - 1]

def integral_assignment (n : ℕ) (φ : ℤ[X]) (m : ℤ) : Fin (n + 1) ⊕ Fin 2 → ℚ :=
  Sum.elim (fun i => (φ.coeff i : ℚ)) ![(m : ℚ), (n : ℚ)]

def def_homogeneous_component_map (x y : ℤ) : Unit ⊕ Fin 3 → ℚ :=
  Sum.elim (fun _ => (x : ℚ)) ![(y : ℚ), (x : ℚ) + 1, (y : ℚ) + 1]

def def_matrix_entry_from_eval (n : ℕ) (φ : ℤ[X]) (x y : ℤ) : Unit → Unit ⊕ Fin 3 → ℚ := fun _ =>
  Sum.elim (fun _ => 1) ![-((homogeneous_form_eval_integral_point_heights (n - 1) (derivative φ) x y : ℤ) : ℚ) / ((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ), 1,
    -((homogeneous_form_eval_integral_point_heights (n - 1) (derivative φ) x y : ℤ) : ℚ) / ((homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ)]


private theorem sum_natAbs_coeff_support_subset {σ : Type} (p : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : p.support ⊆ s) : ∑ a ∈ p.support, (p.coeff a).natAbs = ∑ a ∈ s, (p.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    rw [ha, Int.natAbs_zero]

private theorem sum_nat_abs_coeff_subadditive {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  rw [sum_natAbs_coeff_support_subset (p + q) MvPolynomial.support_add,
    sum_natAbs_coeff_support_subset p Finset.subset_union_left,
    sum_natAbs_coeff_support_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    exact Int.natAbs_add_le (p.coeff a) (q.coeff a)

private theorem sum_natAbs_coeff_sub_le {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p - q).support, ((p - q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  rw [sub_eq_add_neg]
  refine (sum_nat_abs_coeff_subadditive p (-q)).trans_eq ?_
  simp only [MvPolynomial.support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

private theorem sum_nat_abs_coeff_finite_sum_subadditive {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (sum_nat_abs_coeff_subadditive _ _).trans (Nat.add_le_add_left ih _)

private theorem nat_abs_monomial_le_coeff {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (MvPolynomial.monomial d c).support, ((MvPolynomial.monomial d c).coeff a).natAbs ≤ c.natAbs := by
  classical
  rw [sum_natAbs_coeff_support_subset _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

private theorem sum_natAbs_coeff_X_prod_le_one {σ : Type} (a b c : σ) (i j : ℕ) :
    ∑ d ∈ (MvPolynomial.X a * MvPolynomial.X b ^ i * MvPolynomial.X c ^ j : MvPolynomial σ ℤ).support,
      ((MvPolynomial.X a * MvPolynomial.X b ^ i * MvPolynomial.X c ^ j : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
  exact (nat_abs_monomial_le_coeff _ _).trans_eq (by norm_num)

private theorem sum_natAbs_coeff_X_le_one {σ : Type} (a : σ) :
    ∑ d ∈ (MvPolynomial.X a : MvPolynomial σ ℤ).support, ((MvPolynomial.X a : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial]
  exact nat_abs_monomial_le_coeff _ _

private theorem sum_natAbs_coeff_one_le_one {σ : Type} :
    ∑ d ∈ (1 : MvPolynomial σ ℤ).support, ((1 : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply]
  exact nat_abs_monomial_le_coeff _ _

private theorem X_sub_X_sub_one {σ : Type} (g : ℕ) (hg : 2 ≤ g) (a b : σ) :
    main_estimates_and_descent g (MvPolynomial.X a - MvPolynomial.X b - 1 : MvPolynomial σ ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans ?_) ?_)
    · rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
      omega
    · rw [MvPolynomial.totalDegree_one]
      omega
  · have h4 : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    refine (sum_natAbs_coeff_sub_le _ _).trans ?_
    have := (sum_natAbs_coeff_sub_le (MvPolynomial.X a : MvPolynomial σ ℤ) (MvPolynomial.X b))
    have := sum_natAbs_coeff_X_le_one (σ := σ) a
    have := sum_natAbs_coeff_X_le_one (σ := σ) b
    have := sum_natAbs_coeff_one_le_one (σ := σ)
    omega

private theorem sum_X_powers (n : ℕ) :
    main_estimates_and_descent (2 * n + 3) (∑ i : Fin (n + 1), MvPolynomial.X (.inl (.inl i)) * MvPolynomial.X (.inr (.inl ())) ^ (i : ℕ) *
        MvPolynomial.X (.inr (.inr 0)) ^ (n - i) - MvPolynomial.X (.inl (.inr 0)) :
      MvPolynomial ((Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
      omega
    · rw [MvPolynomial.totalDegree_X]
      omega
  · refine (sum_natAbs_coeff_sub_le _ _).trans ?_
    have h1 := (sum_nat_abs_coeff_finite_sum_subadditive Finset.univ _).trans
      (Finset.sum_le_sum fun (i : Fin (n + 1)) _ => sum_natAbs_coeff_X_prod_le_one (σ := (Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3)
        (.inl (.inl i)) (.inr (.inl ())) (.inr (.inr 0)) i (n - i))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have h2 := sum_natAbs_coeff_X_le_one (σ := (Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) (.inl (.inr 0))
    have h3 : 2 * n + 3 < 2 ^ (2 * n + 3) := Nat.lt_two_pow_self
    omega


private theorem coeff_nsmul_sub_X_derivative (n : ℕ) (φ : ℤ[X]) (j : ℕ) :
    (n • φ - X * derivative φ).coeff j = ((n : ℤ) - j) * φ.coeff j := by
  rcases j with _ | j
  · rw [coeff_sub, coeff_smul, coeff_X_mul_zero, nsmul_eq_mul]
    simp
  · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring

private theorem eval_homogeneous_component_formula (k : ℕ) (ψ : ℤ[X]) (x y : ℤ) :
    ((homogeneous_form_eval_integral_point_heights k ψ x y : ℤ) : ℚ) =
      ∑ i : Fin (k + 1), (ψ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (y : ℚ) ^ (k - i) := by
  rw [homogeneous_form_eval_integral_point_heights, Fin.sum_univ_eq_sum_range (fun i => (ψ.coeff i : ℚ) * (x : ℚ) ^ i * (y : ℚ) ^ (k - i))]
  push_cast
  rfl

private theorem eval_nsmul_sub_X_mul_derivative_formula (k : ℕ) (φ : ℤ[X]) (x y : ℤ) :
    ∑ i : Fin (k + 1 + 1), (φ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (((k + 1 - i : ℕ) : ℚ) * (y : ℚ) ^ (k + 1 - i - 1)) =
      ((homogeneous_form_eval_integral_point_heights k ((k + 1) • φ - X * derivative φ) x y : ℤ) : ℚ) := by
  rw [Fin.sum_univ_castSucc, eval_homogeneous_component_formula]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_nsmul_sub_X_derivative]
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
  rw [Nat.cast_sub (by omega), show k + 1 - (i : ℕ) - 1 = k - i by omega]
  push_cast
  ring

private theorem eval_derivative_formula (k : ℕ) (φ : ℤ[X]) (x y : ℤ) :
    ∑ i : Fin (k + 1 + 1), (y : ℚ) ^ (k + 1 - i) * ((φ.coeff i : ℚ) * (((i : ℕ) : ℚ) * (x : ℚ) ^ ((i : ℕ) - 1))) =
      ((homogeneous_form_eval_integral_point_heights k (derivative φ) x y : ℤ) : ℚ) := by
  rw [Fin.sum_univ_succ, eval_homogeneous_component_formula]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, zero_mul, mul_zero, zero_add, coeff_derivative]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel, Nat.add_sub_add_right]
  push_cast
  ring

theorem integral_sequence_ball_containment (n : ℕ) (i : Fin 3) : main_estimates_and_descent (2 * n + 3) (integral_polynomial_system n i) := by
  fin_cases i
  · exact sum_X_powers n
  · exact X_sub_X_sub_one _ (by omega) _ _
  · exact X_sub_X_sub_one _ (by omega) _ _

theorem integral_polynomial_derivative_pair_relation {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y : ℤ} (heq : homogeneous_form_eval_integral_point_heights n φ x y = m)
    (phi_x_none_eq : homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) x y ≠ 0) :
    implicit_point_condition (integral_polynomial_system n) (integral_assignment n φ m) (def_homogeneous_component_map x y) (def_matrix_entry_from_eval n φ x y) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at phi_x_none_eq
  have witt_coeff_ne_zero : ((homogeneous_form_eval_integral_point_heights k ((k + 1) • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr phi_x_none_eq
  have coeff_eval_ne_zero : ((homogeneous_form_eval_integral_point_heights k (((k : ℤ[X]) + 1) * φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by
    simpa [nsmul_eq_mul] using witt_coeff_ne_zero
  have h0 : ∑ i : Fin (k + 1 + 1), (φ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (y : ℚ) ^ (k + 1 - i) = m := by
    rw [← eval_homogeneous_component_formula, heq]
  have hY := eval_nsmul_sub_X_mul_derivative_formula k φ x y
  have hX := eval_derivative_formula k φ x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [integral_polynomial_system, integral_assignment, def_homogeneous_component_map, h0]
  · rw [Matrix.det_fin_three]
    simpa [integral_polynomial_system, integral_assignment, def_homogeneous_component_map, Derivation.leibniz, Derivation.leibniz_pow, hY] using coeff_eval_ne_zero
  · intro s t
    simp [def_matrix_entry_from_eval]
  · intro s i
    fin_cases i <;> simp [Fintype.sum_sum_type, Fin.sum_univ_three, def_matrix_entry_from_eval, integral_polynomial_system, integral_assignment, def_homogeneous_component_map,
      Derivation.leibniz, Derivation.leibniz_pow, hY, hX, neg_div, coeff_eval_ne_zero]

end valuation_height_bounds_4.Integral
