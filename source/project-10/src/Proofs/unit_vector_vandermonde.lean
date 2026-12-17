module
public import Proofs.height_bound_conjecture
public import Proofs.height_bound_frames
public import Proofs.log_height_decomposition
public import Proofs.derivation_localization_eval
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open NumberField Height Module MvPolynomial Finset

variable {n : ℕ}

section theta_kernel_operator_norm

variable {R : Type} [CommRing R]

private def pseudo_rank_sum (x : Fin n → R) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 1 x) (-(1 + ∑ i, x i))

private def standard_basis_vector_height_bound_implication_chain (s : Fin n) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 0 fun i => if i = s then 1 else 0) (-1)

@[simp] private theorem unit_vector_first_entry (x : Fin n → R) : pseudo_rank_sum x 0 = 1 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem unit_vector_middle_entry (x : Fin n → R) (i : Fin n) :
    pseudo_rank_sum x i.castSucc.succ = x i := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem unit_vector_last_entry (x : Fin n → R) : pseudo_rank_sum x (Fin.last _) = -(1 + ∑ i, x i) :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem basis_vector_first_entry (s : Fin n) : standard_basis_vector_height_bound_implication_chain (R := R) s 0 = 0 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem vandermonde_entry_shifted_eq_ite (s i : Fin n) :
    standard_basis_vector_height_bound_implication_chain (R := R) s i.castSucc.succ = if i = s then 1 else 0 := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem vandermonde_entry_last_col_eq_neg_one (s : Fin n) : standard_basis_vector_height_bound_implication_chain (R := R) s (Fin.last _) = -1 :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem castSucc_succ_ne_last (i : Fin n) :
    i.castSucc.succ ≠ Fin.last (n + 1) := by
  rw [Ne, Fin.ext_iff]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  omega

@[simp] private theorem zero_ne_last_fin_succ : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  simp [Fin.ext_iff]

private theorem fin_succ_two_case_analysis {P : Fin (n + 2) → Prop} (h0 : P 0)
    (h : ∀ i : Fin n, P i.castSucc.succ) (hl : P (Fin.last _)) (j : Fin (n + 2)) : P j := by
  induction j using Fin.lastCases with
  | last => exact hl
  | cast j =>
    induction j using Fin.cases with
    | zero => exact h0
    | succ i => exact h i

private theorem ring_hom_commutes_height_bound_implication_chain {S : Type} [CommRing S] (f : R →+* S) (y : Fin n → R)
    (j : Fin (n + 2)) :
    f (pseudo_rank_sum y j) = pseudo_rank_sum (f ∘ y) j := by
  induction j using fin_succ_two_case_analysis <;> simp [map_sum]

end theta_kernel_operator_norm

private def vandermonde_poly_def (n : ℕ) : Fin (n + 2) → MvPolynomial (Fin n ⊕ Empty) ℤ :=
  pseudo_rank_sum fun i => X (.inl i)

private theorem aeval_vandermonde_poly_eq_eval {F : Type} [Field F] (x : Fin n → F) (j : Fin (n + 2)) :
    aeval (Sum.elim x Empty.elim) (vandermonde_poly_def n j) = pseudo_rank_sum x j := by
  rw [vandermonde_poly_def, ← AlgHom.coe_toRingHom, ring_hom_commutes_height_bound_implication_chain]
  congr 1
  funext i
  simp

private theorem pderiv_vandermonde_poly_eq_entry {F : Type} [Field F] (x : Fin n → F) (s : Fin n)
    (j : Fin (n + 2)) : aeval (Sum.elim x Empty.elim) (pderiv (.inl s) (vandermonde_poly_def n j)) =
      standard_basis_vector_height_bound_implication_chain s j := by
  unfold vandermonde_poly_def
  induction j using fin_succ_two_case_analysis <;> simp [map_sum, pderiv_X, Pi.single_apply]

section Jacobian

variable {F : Type} [Field F]

private def param_matrix (o : Fin (n + 2)) (c : Fin n) : Fin (n + 2) × Fin (n + 2) :=
  (if c.castSucc.succ = o then Fin.last _ else c.castSucc.succ, if o = 0 then Fin.last _ else 0)

private def aux_matrix_entry_def (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  standard_basis_vector_height_bound_implication_chain s k.1 / pseudo_rank_sum x k.1 - standard_basis_vector_height_bound_implication_chain s k.2 / pseudo_rank_sum x k.2

private theorem vandermonde_determinant_identity_height_bound_implication_chain (x : Fin n → F) (hx : ∀ j, pseudo_rank_sum x j ≠ 0)
    (o : Fin (n + 2)) :
    (Matrix.of fun s c => aux_matrix_entry_def x s (param_matrix o c)).det * ∏ j, pseudo_rank_sum x j =
      (if o = Fin.last _ then 1 else -1) * pseudo_rank_sum x o := by
  have hxi : ∀ i, x i ≠ 0 := fun i => by simpa using hx i.castSucc.succ
  have hY : 1 + ∑ i, x i ≠ 0 := fun h => hx (Fin.last _) (by simp [h])
  have hP : ∏ j, pseudo_rank_sum x j = (∏ i, x i) * -(1 + ∑ i, x i) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp
  have h_bound_plus_kappa : -1 - ∑ i, x i ≠ 0 := fun h => hY (by linear_combination -h)
  have h_pow_le_pow_three : -∑ i, x i + -1 ≠ 0 := fun h => hY (by linear_combination -h)
  have hd : ∀ i, (x i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hxi i)
  have hx0 : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hxi i
  rw [hP]
  induction o using fin_succ_two_case_analysis with
  | h0 =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false zero_ne_last_fin_succ)]
    have hM : (Matrix.of fun s c => aux_matrix_entry_def x s (param_matrix 0 c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (-(1 + ∑ i, x i)⁻¹) * 1 := by
      ext s c
      simp only [aux_matrix_entry_def, param_matrix, Matrix.of_apply]
      by_cases h : c = s
      · subst h
        simp
        field_simp
        ring
      · simp [h, Ne.symm h]
        field_simp
        ring
    have h := homogeneous_aeval_and_localization.diagonal_plus_rank_one_det n (fun s => (x s)⁻¹)
      (fun _ => -(1 + ∑ i, x i)⁻¹) (fun _ => 1) hd
    rw [hM, h]
    simp only [one_mul, div_inv_eq_mul, Finset.prod_inv_distrib, ← Finset.mul_sum, unit_vector_first_entry]
    field_simp
    ring
  | h i =>
    have hM : (Matrix.of fun s c => aux_matrix_entry_def x s (param_matrix i.castSucc.succ c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) +
          ((1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0) * (if c = i then 1 else 0) := by
      ext s c
      simp only [aux_matrix_entry_def, param_matrix, Matrix.of_apply]
      by_cases hc : c = i
      · subst hc
        by_cases hs : s = c
        · subst hs
          simp
          field_simp
          ring
        · simp [hs]
          field_simp
          ring
      · by_cases hs : s = c
        · subst hs
          simp [hc]
        · simp [hc, hs, Ne.symm hs]
    have h := homogeneous_aeval_and_localization.diagonal_plus_rank_one_det n (fun s => (x s)⁻¹)
      (fun s => (1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0)
      (fun c => if c = i then 1 else 0) hd
    rw [hM, h]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_inv_distrib, unit_vector_middle_entry]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (castSucc_succ_ne_last i))]
    have := hxi i
    field_simp
    ring
  | hl =>
    have hM : (Matrix.of fun s c => aux_matrix_entry_def x s (param_matrix (Fin.last _) c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (0 : F) * 0 := by
      ext s c
      simp only [aux_matrix_entry_def, param_matrix, Matrix.of_apply]
      by_cases hs : s = c
      · subst hs
        simp
      · simp [hs, show ¬c = s from Ne.symm hs]
    have h := homogeneous_aeval_and_localization.diagonal_plus_rank_one_det n (fun s => (x s)⁻¹) (fun _ => (0 : F))
      (fun _ => 0) hd
    rw [hM, h]
    simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one,
      Finset.prod_inv_distrib, unit_vector_last_entry, ite_true]
    field_simp

end Jacobian

section Bounds

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem evaluation_exponent_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : e ≤ e') (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private theorem poly_variable_degree_bound {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    main_estimates_and_descent g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem algebraic_indep_sum_one_plus_vars {σ ι : Type} [Fintype ι] (f : ι → σ) {g : ℕ}
    (h : Fintype.card ι + 1 ≤ g) : main_estimates_and_descent g (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_), ?_⟩
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ => by rw [totalDegree_X]; omega)
  · have hX : ∀ i, height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (X (f i) : MvPolynomial σ ℤ) = 1 := fun i =>
      height_bound_implications.algebraic_height_bounds_4.nat_abs_sum_monomial_algebraic_height_bounds_5 _ _
    change height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs _ ≤ _
    calc height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (1 + ∑ i, X (f i) : MvPolynomial σ ℤ)
        ≤ height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (1 : MvPolynomial σ ℤ) +
            ∑ i, height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (X (f i) : MvPolynomial σ ℤ) :=
          (height_bound_implications.algebraic_height_bounds_4.nat_abs_sum_add_le_algebraic_height_bounds_5 _ _).trans (Nat.add_le_add_left (height_bound_implications.algebraic_height_bounds_4.nat_abs_sum_finset_sum_le_algebraic_height_bounds_5 _ _) _)
      _ = 1 + Fintype.card ι := by simp [hX, height_bound_implications.algebraic_height_bounds_4.nat_abs_sum_one_algebraic_height_bounds_5]
      _ ≤ 2 ^ g := by have := Nat.lt_two_pow_self (n := g); omega

private theorem algebraic_indep_vandermonde_poly {g : ℕ} (h : n + 1 ≤ g) (j : Fin (n + 2)) :
    main_estimates_and_descent g (vandermonde_poly_def n j) := by
  unfold vandermonde_poly_def
  induction j using fin_succ_two_case_analysis with
  | h0 => exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  | h i => simpa using poly_variable_degree_bound (by omega) (Sum.inl i : Fin n ⊕ Empty)
  | hl =>
    have hb := algebraic_indep_sum_one_plus_vars (fun i : Fin n => (Sum.inl i : Fin n ⊕ Empty)) (g := g)
      (by simpa using h)
    rw [unit_vector_last_entry]
    refine ⟨by rw [totalDegree_neg]; exact hb.1, ?_⟩
    change height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs _ ≤ _
    rw [height_bound_implications.algebraic_height_bounds_4.nat_abs_sum_neg_algebraic_height_bounds_5]
    exact hb.2

private theorem vanishing_eval_implies_algebraic_indep {F : Type} [Field F] {e : ℕ} (he : n + 1 ≤ e)
    (x : Fin n → F) {j : Fin (n + 2)} (hj : pseudo_rank_sum x j = 0) : has_small_degree_annihilator e x := by
  revert hj
  induction j using fin_succ_two_case_analysis with
  | h0 => simp
  | h i => exact fun hj => ⟨X i, X_ne_zero i, poly_variable_degree_bound (by omega) i, by simpa using hj⟩
  | hl =>
    intro hj
    refine ⟨1 + ∑ i, X i, fun h => ?_, algebraic_indep_sum_one_plus_vars id (by simpa using he), ?_⟩
    · have := congrArg constantCoeff h
      simp [map_sum, constantCoeff_X] at this
    · rw [unit_vector_last_entry, neg_eq_zero] at hj
      simpa [map_sum] using hj

private theorem lt_iterate_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by have := Nat.le_self_pow (n := b + 2) (by omega) (b + 2); omega) (hG.2 b)

private theorem grow_fun_quadratic_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem growing_fn_lower_bound_double {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b ≤ G b := by
  have := grow_fun_quadratic_lower_bound hG b
  nlinarith

private theorem growing_fn_iterated_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g d : ℕ) :
    (g + 3) ^ 2 + d ≤ G (G (g + d)) := by
  have h1 := lt_iterate_self hG (g + d)
  have h2 := grow_fun_quadratic_lower_bound hG (G (g + d))
  nlinarith

private theorem iterate_le_lift_bound {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99)
    (b : ℕ) :
    G^[k] b ≤ G' b :=
  ((Function.monotone_iterate_of_id_le (fun b => (lt_iterate_self hL.1 b).le) hk) b).trans (hL.2 b)

private theorem height_inequality_bound_height_bound_implication_chain {H B C S : ℝ} {g n : ℕ} (hn : n ≤ g) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hS : S ≤ n * H) (h : H - B ≤ 1 / ((((g + 3) ^ 2 : ℕ) : ℝ) + 1) * S + C) :
    H ≤ (1 + 1 / (g + 1) : ℝ) * B + 2 * C := by
  have hn' : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  push_cast at h
  have hq : (0 : ℝ) < (g + 3) ^ 2 + 1 := by positivity
  have he : 1 / (((g : ℝ) + 3) ^ 2 + 1) * S ≤ H / (g + 2) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hq (by positivity)]
    have h1 : S * (g + 2) ≤ n * H * (g + 2) := mul_le_mul_of_nonneg_right hS (by positivity)
    have h2 : (n : ℝ) * (g + 2) ≤ (g + 3) ^ 2 + 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hH]
  have h3 : H / (g + 2) * (g + 2) = H := div_mul_cancel₀ H (by positivity)
  have h4 : H * (g + 1) ≤ (B + C) * (g + 2) := by nlinarith
  rw [show (1 + 1 / (g + 1) : ℝ) * B + 2 * C = ((g + 2) * B + 2 * C * (g + 1)) / (g + 1) by
    field_simp; ring, le_div_iff₀ (by positivity)]
  nlinarith

end Bounds

section Frames

variable {F : Type} [Field F]

private def ratio_def (x : Fin n → F) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  pseudo_rank_sum x k.1 / pseudo_rank_sum x k.2

private def aux_fraction_def (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  (standard_basis_vector_height_bound_implication_chain s k.1 - standard_basis_vector_height_bound_implication_chain s k.2 * ratio_def x k) / pseudo_rank_sum x k.2

private theorem determinant_identity_height_bound_implication_chain (x : Fin n → F) (hx : ∀ j, pseudo_rank_sum x j ≠ 0) (o : Fin (n + 2)) :
    cauchy_determinant (ratio_def x) (aux_fraction_def x) (param_matrix o) =
      (Matrix.of fun s c => aux_matrix_entry_def x s (param_matrix o c)).det := by
  unfold cauchy_determinant
  congr 1
  ext s c
  have h1 := hx (param_matrix o c).1
  have h2 := hx (param_matrix o c).2
  simp only [Matrix.of_apply, aux_fraction_def, ratio_def, aux_matrix_entry_def]
  field_simp

private theorem log_determinant_identity (abv : AbsoluteValue F ℝ) (x : Fin n → F)
    (hx : ∀ j, pseudo_rank_sum x j ≠ 0) (o : Fin (n + 2)) :
    Real.log (abv (cauchy_determinant (ratio_def x) (aux_fraction_def x) (param_matrix o))) =
      Real.log (abv (pseudo_rank_sum x o)) - ∑ j, Real.log (abv (pseudo_rank_sum x j)) := by
  have h := congrArg abv (vandermonde_determinant_identity_height_bound_implication_chain x hx o)
  rw [map_mul, map_mul, map_prod] at h
  have hp : 0 < ∏ j, abv (pseudo_rank_sum x j) := Finset.prod_pos fun j _ => abv.pos (hx j)
  have left_kernel_of_one_minus_eps : abv (cauchy_determinant (ratio_def x) (aux_fraction_def x) (param_matrix o)) =
      abv (pseudo_rank_sum x o) / ∏ j, abv (pseudo_rank_sum x j) := by
    rw [determinant_identity_height_bound_implication_chain x hx, eq_div_iff hp.ne', h]
    split_ifs <;> simp
  rw [left_kernel_of_one_minus_eps, Real.log_div (abv.pos (hx o)).ne' hp.ne', Real.log_prod fun j _ => (abv.pos (hx j)).ne']

private def argmax_index (x : Fin n → F) (f : F → ℝ) : Fin (n + 2) :=
  (Finite.exists_max fun j => f (pseudo_rank_sum x j)).choose

private theorem sup_achieved_at_argmax (x : Fin n → F) (f : F → ℝ) :
    (⨆ j, f (pseudo_rank_sum x j)) = f (pseudo_rank_sum x (argmax_index x f)) :=
  le_antisymm (ciSup_le (Finite.exists_max fun j => f (pseudo_rank_sum x j)).choose_spec)
    (le_ciSup (f := fun j => f (pseudo_rank_sum x j)) (Finite.bddAbove_range _) (argmax_index x f))

end Frames

section valuation_transfer_main

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_nonunit_condition (x : Fin n → F) (w : FinitePlace F) {j : Fin (n + 2)}
    (hj : w (pseudo_rank_sum x j) ≠ 1) : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 := by
  revert hj
  induction j using fin_succ_two_case_analysis with
  | h0 => simp
  | h i => exact fun hj => Or.inr ⟨i, by simpa using hj⟩
  | hl => exact fun hj => Or.inl fun h => hj (by rw [unit_vector_last_entry, map_neg_eq_map, h])

private theorem log_height_upper_bound_height_bound_implication_chain (x : Fin n → F) (hx : ∀ j, pseudo_rank_sum x j ≠ 0) :
    logHeight (pseudo_rank_sum x) -
        ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          height_bound_specialization.log_abs_norm_algebraic_height_and_house_bound w ≤
      height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant (ratio_def x) (aux_fraction_def x)) (fun I s => ratio_def x (I s))
        (fun v => param_matrix (argmax_index x v)) (fun w => param_matrix (argmax_index x w)) := by
  classical
  obtain ⟨T, hT⟩ := height_bound_system.log_height_formula.exists_finite_set_trivial_place (pseudo_rank_sum x)
  have hunit : ∀ w ∉ T, ∀ j, w (pseudo_rank_sum x j) = 1 := fun w hw j => hT w hw j (hx j)
  have h_index_set_def : ∀ (v : InfinitePlace F) o,
      Real.log (v (cauchy_determinant (ratio_def x) (aux_fraction_def x) (param_matrix o))) =
        Real.log (v (pseudo_rank_sum x o)) - ∑ j, Real.log (v (pseudo_rank_sum x j)) :=
    fun v o => log_determinant_identity v.1 x hx o
  have j_eq_formula : ∀ (w : FinitePlace F) o,
      Real.log (w (cauchy_determinant (ratio_def x) (aux_fraction_def x) (param_matrix o))) =
        Real.log (w (pseudo_rank_sum x o)) - ∑ j, Real.log (w (pseudo_rank_sum x j)) :=
    fun w o => log_determinant_identity w.1 x hx o
  have H_product_rule : ∀ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (pseudo_rank_sum x j)) +
      ∑ w ∈ T, Real.log (w (pseudo_rank_sum x j)) = 0 :=
    fun j => height_bound_algebraic_independence.product_formula_log_matrix_determinant_and_linear_system _ (hx j) T fun w hw => hunit w hw j
  have place_sum_ne_one : ∀ w : FinitePlace F, (w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1) →
      w ∈ T := by
    intro w hw
    by_contra h_w_mem_t
    rcases hw with h | ⟨i, h⟩
    · have := hunit w h_w_mem_t (Fin.last _)
      rw [unit_vector_last_entry, map_neg_eq_map] at this
      exact h this
    · exact h (by simpa using hunit w h_w_mem_t i.castSucc.succ)
  have volume_zero : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      height_bound_specialization.log_abs_norm_algebraic_height_and_house_bound w =
        ∑ w ∈ T, if w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 then height_bound_specialization.log_abs_norm_algebraic_height_and_house_bound w else 0 := by
    rw [← Finset.sum_filter]
    exact finsum_mem_eq_sum_of_subset
      (s := {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}) _
      (fun w hw => Finset.mem_filter.2 ⟨place_sum_ne_one w hw.1, hw.1⟩)
      (fun w hw => (Finset.mem_filter.1 hw).2)
  have hH : logHeight (pseudo_rank_sum x) = ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log (v (cauchy_determinant (ratio_def x) (aux_fraction_def x) (param_matrix (argmax_index x v)))) +
      ∑ w ∈ T, Real.log (w (cauchy_determinant (ratio_def x) (aux_fraction_def x) (param_matrix (argmax_index x w)))) := by
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.log (v (pseudo_rank_sum x j)) =
        ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (pseudo_rank_sum x j)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : ∑ w ∈ T, ∑ j, Real.log (w (pseudo_rank_sum x j)) =
        ∑ j, ∑ w ∈ T, Real.log (w (pseudo_rank_sum x j)) :=
      Finset.sum_comm
    have hP : ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (pseudo_rank_sum x j)) +
        ∑ j, ∑ w ∈ T, Real.log (w (pseudo_rank_sum x j)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => H_product_rule j
    rw [height_bound_system.log_height_formula.logHeight_formula (pseudo_rank_sum x) 0 (unit_vector_first_entry x) T hT]
    simp only [h_index_set_def, j_eq_formula, mul_sub, Finset.sum_sub_distrib, sup_achieved_at_argmax]
    linarith
  unfold height_sum_diophantine_approximation_framework_2_2
  rw [volume_zero, finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · beta_reduce
    rw [Finset.sum_sub_distrib, hH, add_sub_assoc]
    gcongr with w
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨s, hs⟩ := h1
        simp only [ratio_def, map_div₀] at hs
        by_cases ha : w (pseudo_rank_sum x (param_matrix (argmax_index x w) s).1) = 1
        · refine absurd (finite_place_nonunit_condition x w (j := (param_matrix (argmax_index x w) s).2) fun hb => hs ?_) h2
          rw [ha, hb, div_one]
        · exact absurd (finite_place_nonunit_condition x w ha) h2
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
  · intro w hw
    by_contra h_w_mem_t
    apply hw
    have hnot : ¬∃ s, w (ratio_def x (param_matrix (argmax_index x w) s)) ≠ 1 := by
      simp only [not_exists, not_not]
      intro s
      simp only [ratio_def, map_div₀, hunit w h_w_mem_t, div_one]
    simp only [j_eq_formula, hunit w h_w_mem_t, Real.log_one, Finset.sum_const_zero, sub_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), sub_zero]

end valuation_transfer_main

theorem main_result_height_bound_implication_chain : implication_chain_step_7 := by
  intro G G' hL hQ g n hn F _ _ x
  have hg3 : G (G (G g)) ≤ G' g := iterate_le_lift_bound hL (k := 3) (by norm_num) g
  by_cases hz : ∃ j, pseudo_rank_sum x j = 0
  · obtain ⟨j, hj⟩ := hz
    have h1 := lt_iterate_self hL.1 g
    have h2 := lt_iterate_self hL.1 (G g)
    have h3 := lt_iterate_self hL.1 (G (G g))
    exact Or.inl (vanishing_eval_implies_algebraic_indep (by omega) x hj)
  simp only [not_exists] at hz
  have hcard : Fintype.card (Fin n ⊕ Empty) + Fintype.card (Fin (n + 2) × Fin (n + 2)) ≤
      (g + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, Fintype.card_prod]
    nlinarith
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ j, main_estimates_and_descent ((g + 3) ^ 2)
      (vandermonde_poly_def n j) :=
    algebraic_indep_vandermonde_poly (by nlinarith)
  have htan : trivial_square_zero_spec (fun i : Empty => (i.elim : MvPolynomial (Fin n ⊕ Empty) ℤ))
      (Sum.elim x Empty.elim) fun s l => if l = .inl s then 1 else 0 :=
    ⟨fun i => i.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => by simp [eq_comm],
      fun _ i => i.elim⟩
  have hquot : ∀ k : Fin (n + 2) × Fin (n + 2),
      aeval (Sum.elim x Empty.elim) (vandermonde_poly_def n k.2) ≠ 0 ∧
        aeval (Sum.elim x Empty.elim) (vandermonde_poly_def n k.2) * ratio_def x k =
          aeval (Sum.elim x Empty.elim) (vandermonde_poly_def n k.1) := by
    intro k
    rw [aeval_vandermonde_poly_eq_eval, aeval_vandermonde_poly_eq_eval]
    have := hz k.2
    exact ⟨this, by rw [ratio_def]; field_simp⟩
  have hderiv : ∀ (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)),
      aeval (Sum.elim x Empty.elim) (vandermonde_poly_def n k.2) *
          aux_fraction_def x s k =
        ∑ l, (if l = .inl s then 1 else 0) *
          (aeval (Sum.elim x Empty.elim) (pderiv l (vandermonde_poly_def n k.1)) -
            aeval (Sum.elim x Empty.elim) (pderiv l (vandermonde_poly_def n k.2)) * ratio_def x k) := by
    intro s k
    rw [Fintype.sum_sum_type]
    simp only [Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero, pderiv_vandermonde_poly_eq_entry, aeval_vandermonde_poly_eq_eval]
    have := hz k.2
    unfold aux_fraction_def
    field_simp
  rcases hQ ((g + 3) ^ 2) (Fin n) Empty (Fin (n + 2) × Fin (n + 2)) (fun i => i.elim)
      (fun k => vandermonde_poly_def n k.1)
      (fun k => vandermonde_poly_def n k.2) hcard
      (fun i => i.elim) (fun k => ⟨homogeneous_poly_eval_bound_galois_valuation_analytic_structure k.1, homogeneous_poly_eval_bound_galois_valuation_analytic_structure k.2⟩) F (Sum.elim x Empty.elim) _ (ratio_def x)
      (aux_fraction_def x) htan hquot hderiv with hE | hF
  · have h1 : (g + 3) ^ 2 ≤ G (G g) := by simpa using growing_fn_iterated_bound hL.1 g 0
    exact Or.inl (evaluation_exponent_monotone ((hL.1.1         h1).trans hg3) hE)
  right
  have left_kernel_of_one_minus_eps : ∀ o, cauchy_determinant (ratio_def x) (aux_fraction_def x) (param_matrix o) ≠ 0 := fun o h => by
    have := vandermonde_determinant_identity_height_bound_implication_chain x hz o
    rw [← determinant_identity_height_bound_implication_chain x hz, h, zero_mul] at this
    split_ifs at this
    · exact hz o (by linear_combination -this)
    · exact hz o (by linear_combination this)
  have hF' := hF (fun v => param_matrix (argmax_index x v)) (fun w => param_matrix (argmax_index x w)) (fun _ => left_kernel_of_one_minus_eps _)
    (fun _ => left_kernel_of_one_minus_eps _)
  have h_def_eq : logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ logHeight (pseudo_rank_sum x) := by
    have : pseudo_rank_sum x ∘ Fin.castSucc = Fin.cons 1 x := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => F) _ _ _
    rw [← this]
    exact logHeight_comp_le _ _
  have hS : ∑ l, logHeight₁ (Sum.elim x Empty.elim l) ≤
      n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    calc ∑ i, logHeight₁ (x i)
        ≤ ∑ _i : Fin n, logHeight (Fin.cons 1 x : Fin (n + 1) → F) :=
          Finset.sum_le_sum fun i _ => ?_
      _ = n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by simp
    rw [logHeight₁_eq_logHeight]
    have : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
      funext j
      fin_cases j <;> simp
    rw [this]
    exact logHeight_comp_le _ _
  have volume_zero : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      height_bound_specialization.log_abs_norm_algebraic_height_and_house_bound w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hC : 0 ≤ (G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (Nat.cast_nonneg _) hD
  have key := height_inequality_bound_height_bound_implication_chain
    (B := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), height_bound_specialization.log_abs_norm_algebraic_height_and_house_bound w)
    hn (logHeight_nonneg _) hC hS
    (by linarith [log_height_upper_bound_height_bound_implication_chain x hz])
  have term_obpbsh : 2 * G ((g + 3) ^ 2 + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
    have h1 := hL.1.1 (growing_fn_iterated_bound hL.1 g (finrank ℚ F))
    have h2 := growing_fn_lower_bound_double hL.1 (G (G (G (g + finrank ℚ F))))
    have h3 : G (G (G (G (g + finrank ℚ F)))) ≤ G' (g + finrank ℚ F) :=
      iterate_le_lift_bound hL (k := 4) (by norm_num) _
    omega
  have g2_bound : (2 * G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast term_obpbsh
  unfold shifted_bound_function_algebraic_independence_bounding
  nlinarith [mul_le_mul_of_nonneg_right g2_bound hD]

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
