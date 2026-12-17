module
public import Proofs.height_diophantine_bounds
public import Proofs.brunn_minkowski_valuation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.brunn_minkowski_lattice
open Finset NumberField IsDedekindDomain Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

variable {K : Type} [Field K] {k : ℕ}

private def option_sum_construction (s a : K) (t : Fin k → K) : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | .inl o => o.elim s t
  | .inr none => a
  | .inr (some (.inl j)) => t j - 1
  | .inr (some (.inr j)) => a * t j - 1

private def variable_renaming_map (k : ℕ) : Fin 2 → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) := ![.inl none, .inr none]

private def transformed_polynomial (f : MvPolynomial (Fin 2) ℤ) :
    Option (Fin k ⊕ Fin k) → MvPolynomial (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ℤ
  | none => rename (variable_renaming_map k) f
  | some (.inl j) => X (.inr (some (.inl j))) - X (.inl (some j)) + 1
  | some (.inr j) => X (.inr (some (.inr j))) - X (.inr none) * X (.inl (some j)) + 1

private def ratio_mod_p (f : MvPolynomial (Fin 2) ℤ) (s a : K) : K :=
  -aeval ![s, a] (pderiv 0 f) / aeval ![s, a] (pderiv 1 f)

private def jacobian_matrix_entry_brunn_minkowski_lattice (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K) :
    Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | i, .inl o => if i = o then 1 else 0
  | i, .inr none => if i = none then ratio_mod_p f s a else 0
  | i, .inr (some (.inl j)) => if i = some j then 1 else 0
  | i, .inr (some (.inr j)) => t j * (if i = none then ratio_mod_p f s a else 0) + a * if i = some j then 1 else 0

private def base_change_fiber_data (I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) : Prop :=
  I none = .inl none ∧ ∀ j, I (some j) = .inl (some j) ∨ I (some j) = .inr (some (.inl j)) ∨
    I (some j) = .inr (some (.inr j))

open Classical in
private def valuation_based_index_choice [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  | none => .inl none
  | some j =>
    if p ∈ Q ∧ 0 < valuation_log_val (p.valuation K) (t j - 1) ∧ valuation_log_val (p.valuation K) (a * t j - 1) ≤ valuation_log_val (p.valuation K) (t j - 1)
    then .inr (some (.inl j))
    else if p ∈ Q ∧ 0 < valuation_log_val (p.valuation K) (a * t j - 1) then .inr (some (.inr j)) else .inl (some j)

private theorem variable_renaming_injective : Function.Injective (variable_renaming_map k) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [variable_renaming_map]

private theorem evaluation_composition (s a : K) (t : Fin k → K) : option_sum_construction s a t ∘ variable_renaming_map k = ![s, a] := by
  funext i
  fin_cases i <;> rfl

private theorem renamed_derivative_evaluation (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    (l : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) :
    aeval (option_sum_construction s a t) (pderiv l (rename (variable_renaming_map k) f)) =
      if l = .inl none then aeval ![s, a] (pderiv 0 f) else
        if l = .inr none then aeval ![s, a] (pderiv 1 f) else 0 := by
  by_cases h0 : l = .inl none
  · subst h0
    simp only [↓reduceIte]
    rw [show (Sum.inl none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = variable_renaming_map k 0 from rfl,
      pderiv_rename variable_renaming_injective, aeval_rename, evaluation_composition]
  by_cases h1 : l = .inr none
  · subst h1
    simp only [reduceCtorEq, ↓reduceIte]
    rw [show (Sum.inr none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = variable_renaming_map k 1 from rfl,
      pderiv_rename variable_renaming_injective, aeval_rename, evaluation_composition]
  simp only [h0, h1, ↓reduceIte]
  rw [pderiv_eq_zero_of_notMem_vars, map_zero]
  intro hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hl)
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl

private theorem implicit_function_condition_brunn_minkowski_lattice {f : MvPolynomial (Fin 2) ℤ} {s a : K} {t : Fin k → K} (hf : aeval ![s, a] f = 0)
    (hf' : aeval ![s, a] (pderiv 1 f) ≠ 0) :
    trivial_square_zero_spec (transformed_polynomial f) (option_sum_construction s a t) (jacobian_matrix_entry_brunn_minkowski_lattice f s a t) := by
  refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (_ | _ | _)
    · simp only [transformed_polynomial]
      rw [aeval_rename, evaluation_composition, hf]
    all_goals simp [transformed_polynomial, option_sum_construction]
  · let e := Equiv.optionEquivSumPUnit.{0} (Fin k ⊕ Fin k)
    let M := Matrix.of fun i j : Option (Fin k ⊕ Fin k) =>
      aeval (option_sum_construction s a t) (pderiv (.inr j) (transformed_polynomial f i))
    have hM : Matrix.reindex e e M = Matrix.fromBlocks 1 (Matrix.of fun i (_ : PUnit) => M (some i) none) 0
        (Matrix.of fun _ _ => aeval ![s, a] (pderiv 1 f)) := by
      ext (i | i) (j | j)
      · rcases i with i | i <;> rcases j with j | j <;>
          simp [e, M, transformed_polynomial, Matrix.one_apply, Pi.single_apply]
      · simp [e, M]
      · simp [e, M, transformed_polynomial, renamed_derivative_evaluation]
      · simp [e, M, transformed_polynomial, renamed_derivative_evaluation]
    change M.det ≠ 0
    rw [← Matrix.det_reindex_self e, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_unique]
    exact hf'
  · rintro i (_ | j | j)
    · simp only [transformed_polynomial, renamed_derivative_evaluation]
      simp [Fintype.sum_sum_type, jacobian_matrix_entry_brunn_minkowski_lattice]
      split_ifs
      · rw [ratio_mod_p, div_mul_cancel₀ _ hf', add_neg_cancel]
      · simp
    · simp [transformed_polynomial, jacobian_matrix_entry_brunn_minkowski_lattice, Fintype.sum_sum_type, Pi.single_apply]
    · simp [transformed_polynomial, jacobian_matrix_entry_brunn_minkowski_lattice, Fintype.sum_sum_type, Pi.single_apply]
      rcases i with _ | i
      · simp [option_sum_construction, mul_comm]
      · by_cases h : j = i
        · subst h
          simp [option_sum_construction]
        · simp [h, Ne.symm h]

private theorem degree_bound_preserved_brunn_minkowski_lattice (sizes : polynomial_l1_norm_height) {g : ℕ} {f : MvPolynomial (Fin 2) ℤ} (hf : main_estimates_and_descent g f)
    (hg : 3 * k + 2 ≤ g) (i : Option (Fin k ⊕ Fin k)) : main_estimates_and_descent g (transformed_polynomial (k := k) f i) := by
  let V := Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  have mono : ∀ {m n : ℕ} {P : MvPolynomial V ℤ}, m ≤ n → main_estimates_and_descent m P → main_estimates_and_descent n P :=
    fun h => (sizes V V _ _ _ 0).1 h
  have hX : ∀ l : V, main_estimates_and_descent 1 (X l : MvPolynomial V ℤ) := (sizes V V 0 0 0 0).2.2.1
  have house_one_le_one_house_function_and_theta_polynomials : ∀ m, main_estimates_and_descent m (1 : MvPolynomial V ℤ) := fun m => by
    simpa using (sizes V V m 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : ∀ {m} {P : MvPolynomial V ℤ}, main_estimates_and_descent m P → main_estimates_and_descent m (-P) := fun h => (sizes V V _ 0 _ 0).2.2.2.2.1 h
  have bound_add_diophantine_approximation_bounds_7 : ∀ {m} {P Q : MvPolynomial V ℤ}, main_estimates_and_descent m P → main_estimates_and_descent m Q → main_estimates_and_descent (m + 1) (P + Q) :=
    fun h h' => (sizes V V _ 0 _ _).2.2.2.2.2.1 h h'
  have hmul : ∀ {m n} {P Q : MvPolynomial V ℤ}, main_estimates_and_descent m P → main_estimates_and_descent n Q → main_estimates_and_descent (m + n) (P * Q) :=
    fun h h' => (sizes V V _ _ _ _).2.2.2.2.2.2.1 h h'
  rcases i with _ | j | j
  · exact (sizes (Fin 2) V g g f f).2.2.2.2.2.2.2.2.2.1 hf _
  · have hk : 0 < k := j.pos
    simp only [transformed_polynomial, sub_eq_add_neg]
    exact mono (by omega) (bound_add_diophantine_approximation_bounds_7 (bound_add_diophantine_approximation_bounds_7 (hX _) (hneg (hX _))) (house_one_le_one_house_function_and_theta_polynomials 2))
  · have hk : 0 < k := j.pos
    simp only [transformed_polynomial, sub_eq_add_neg]
    exact mono (by omega) (bound_add_diophantine_approximation_bounds_7 (bound_add_diophantine_approximation_bounds_7 (mono (by norm_num) (hX _)) (hneg (hmul (hX _) (hX _)))) (house_one_le_one_house_function_and_theta_polynomials 3))

private theorem block_triangular_determinant_brunn_minkowski_lattice {R : Type} [CommRing R] (M : Matrix (Option (Fin k)) (Option (Fin k)) R)
    (h0 : ∀ i, M (some i) none = 0) (h1 : ∀ i j, i ≠ j → M (some i) (some j) = 0) :
    M.det = M none none * ∏ j, M (some j) (some j) := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv k) M, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, finSuccEquiv_zero, finSuccEquiv_succ, h0,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rw [← Matrix.det_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, h1 i j hij]

private theorem jacobian_determinant_formula_brunn_minkowski_lattice (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)} (hI : base_change_fiber_data I) :
    cauchy_determinant (option_sum_construction s a t) (jacobian_matrix_entry_brunn_minkowski_lattice f s a t) I =
      s⁻¹ * ∏ j, jacobian_matrix_entry_brunn_minkowski_lattice f s a t (some j) (I (some j)) / option_sum_construction s a t (I (some j)) := by
  obtain ⟨hI0, hI⟩ := hI
  rw [cauchy_determinant, block_triangular_determinant_brunn_minkowski_lattice]
  · simp [hI0, jacobian_matrix_entry_brunn_minkowski_lattice, option_sum_construction]
  · intro i
    simp [hI0, jacobian_matrix_entry_brunn_minkowski_lattice]
  · intro i j hij
    have hij' : (some i : Option (Fin k)) ≠ some j := by simpa using hij
    rcases hI j with h | h | h <;> simp [h, jacobian_matrix_entry_brunn_minkowski_lattice, hij']

private theorem jacobian_entry_nonzero (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K} (ha : a ≠ 0)
    (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)}
    (hI : base_change_fiber_data I) (j : Fin k) : jacobian_matrix_entry_brunn_minkowski_lattice f s a t (some j) (I (some j)) / option_sum_construction s a t (I (some j)) ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := ht j
  rcases hI.2 j with h | h | h <;> simp [h, jacobian_matrix_entry_brunn_minkowski_lattice, option_sum_construction, ha, h0, sub_ne_zero.2 h1, sub_ne_zero.2 h2]

private theorem log_absolute_value_finite_place [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0) :
    Real.log (w y) = -(valuation_log_val (w.maximalIdeal.valuation K) y : ℝ) * local_height_weight w.maximalIdeal := by
  have boolean_component_weight : w.maximalIdeal.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight,
    NNReal.coe_zpow, Real.log_zpow, NNReal.coe_natCast, valuation_log_val, Int.cast_neg, neg_neg, local_height_weight, WithZero.toAdd_unzero_eq_log boolean_component_weight]

private theorem product_formula_logs_sum_to_zero [NumberField K] {x : K} (hx : x ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace K, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  have nonvanishing_log_representation := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h), Real.log_one,
    Real.log_prod fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne',
    Real.log_finprod fun w => FinitePlace.pos_iff.2 hx] at nonvanishing_log_representation
  simpa [Real.log_pow] using nonvanishing_log_representation

private theorem valuation_unit_implies_place_unit [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0)
    (h : w.maximalIdeal.valuation K y = 1) : w y = 1 := by
  have nonvanishing_log_representation := log_absolute_value_finite_place w hy
  rw [(valuation_eq_zero_iff_unit _ hy).2 h] at nonvanishing_log_representation
  simp only [Int.cast_zero, neg_zero, zero_mul] at nonvanishing_log_representation
  exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 hy) nonvanishing_log_representation

private theorem log_place_ratio_decomposition [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) (j : Fin k) :
    Real.log (w (t j * (jacobian_matrix_entry_brunn_minkowski_lattice f s a t (some j) (valuation_based_index_choice Q a t w.maximalIdeal (some j)) /
        option_sum_construction s a t (valuation_based_index_choice Q a t w.maximalIdeal (some j))))) =
      (local_contribution (w.maximalIdeal.valuation K) (t j) (a * t j) : ℝ) * local_height_weight w.maximalIdeal := by
  obtain ⟨height_of_finite_family_nonneg, height_eq_one_when_in_ring, hat_eval_formula⟩ := ht j
  have val_eq_one_2 : t j - 1 ≠ 0 := sub_ne_zero.2 height_eq_one_when_in_ring
  have h_eval_nonzero_4 : a * t j - 1 ≠ 0 := sub_ne_zero.2 hat_eval_formula
  have h_at_ne_zero : a * t j ≠ 0 := mul_ne_zero ha height_of_finite_family_nonneg
  simp only [valuation_based_index_choice]
  split_ifs with h1 h2 <;> set v := w.maximalIdeal.valuation K with boolean_component_weight <;>
    have obtain_result_2 : valuation_log_val v 1 = 0 := (valuation_eq_zero_iff_unit v one_ne_zero).2 (map_one v)
  · have hz : t j * (jacobian_matrix_entry_brunn_minkowski_lattice f s a t (some j) (.inr (some (.inl j))) /
        option_sum_construction s a t (.inr (some (.inl j)))) = t j * (t j - 1)⁻¹ := by
      simp [jacobian_matrix_entry_brunn_minkowski_lattice, option_sum_construction]
    have add_order_eq_n : valuation_log_val v (t j) = 0 := by
      have := (valuation_add_strict_lt v one_ne_zero val_eq_one_2 (obtain_result_2 ▸ h1.2.1)).2
      rwa [add_sub_cancel, obtain_result_2] at this
    rw [hz, log_absolute_value_finite_place w (mul_ne_zero height_of_finite_family_nonneg (inv_ne_zero val_eq_one_2)),
      valuation_mul_brunn_minkowski_lattice v height_of_finite_family_nonneg (inv_ne_zero val_eq_one_2), valuation_inv_brunn_minkowski_lattice, add_order_eq_n]
    have hc : local_contribution v (t j) (a * t j) = valuation_log_val v (t j - 1) := by
      simp only [local_contribution, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (jacobian_matrix_entry_brunn_minkowski_lattice f s a t (some j) (.inr (some (.inr j))) /
        option_sum_construction s a t (.inr (some (.inr j)))) = (a * t j) * (a * t j - 1)⁻¹ := by
      simp [jacobian_matrix_entry_brunn_minkowski_lattice, option_sum_construction]; ring
    have add_order_eq_n : valuation_log_val v (a * t j) = 0 := by
      have := (valuation_add_strict_lt v one_ne_zero h_eval_nonzero_4 (obtain_result_2 ▸ h2.2)).2
      rwa [add_sub_cancel, obtain_result_2] at this
    rw [hz, log_absolute_value_finite_place w (mul_ne_zero h_at_ne_zero (inv_ne_zero h_eval_nonzero_4)),
      valuation_mul_brunn_minkowski_lattice v h_at_ne_zero (inv_ne_zero h_eval_nonzero_4), valuation_inv_brunn_minkowski_lattice, add_order_eq_n]
    have hc : local_contribution v (t j) (a * t j) = valuation_log_val v (a * t j - 1) := by
      have := h2.2
      simp only [hw, true_and, not_and, not_le] at h1
      simp only [local_contribution, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (jacobian_matrix_entry_brunn_minkowski_lattice f s a t (some j) (.inl (some j)) / option_sum_construction s a t (.inl (some j))) = 1 := by
      simp [jacobian_matrix_entry_brunn_minkowski_lattice, option_sum_construction, height_of_finite_family_nonneg]
    have hc : local_contribution v (t j) (a * t j) = 0 := by
      simp only [hw, true_and, not_and, not_le, not_lt] at h1 h2
      simp only [local_contribution, max_def]; split_ifs <;> omega
    rw [hz, hc, map_one, Real.log_one]; simp

open Classical in
private theorem sum_log_place_inequality [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) :
    (((∑ j, local_contribution (w.maximalIdeal.valuation K) (t j) (a * t j)) -
      if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        local_contribution (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) * local_height_weight w.maximalIdeal ≤
      ∑ j, Real.log (w (t j * (jacobian_matrix_entry_brunn_minkowski_lattice f s a t (some j) (valuation_based_index_choice Q a t w.maximalIdeal (some j)) /
        option_sum_construction s a t (valuation_based_index_choice Q a t w.maximalIdeal (some j))))) -
      if ∃ i, w (option_sum_construction s a t (valuation_based_index_choice Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  rw [Finset.sum_congr rfl fun j _ => log_place_ratio_decomposition f ha ht Q w hw j, ← Finset.sum_mul]
  have hL : 0 ≤ local_height_weight w.maximalIdeal := Real.log_natCast_nonneg _
  have hind : (if ∃ i, w (option_sum_construction s a t (valuation_based_index_choice Q a t w.maximalIdeal i)) ≠ 1 then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ((if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        local_contribution (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) *
        local_height_weight w.maximalIdeal := by
    split_ifs with hex hδ
    · simp [local_height_weight]
    · exfalso
      refine hδ ?_
      obtain ⟨i, hi⟩ := hex
      rcases i with _ | j
      · exact Or.inl fun h => hi (valuation_unit_implies_place_unit w hs h)
      · refine Or.inr ⟨j, ?_⟩
        simp only [valuation_based_index_choice] at hi
        split_ifs at hi with h1 h2
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h1.2.1 (le_max_of_le_right (le_max_left _ _))))
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h2.2 (le_max_of_le_right (le_max_right _ _))))
        · exact Or.inl fun h => hi (valuation_unit_implies_place_unit w (ht j).1 h)
    · simp only [Int.cast_one, one_mul]; exact hL
    · simp
  push_cast at hind ⊢
  rw [sub_mul]
  linarith

open Classical in
private theorem log_place_sum_vanishes_outside_Q [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ht : ∀ j, t j ≠ 0) (Q : Finset (HeightOneSpectrum (𝓞 K))) (w : FinitePlace K)
    (hw : w.maximalIdeal ∉ Q) (hs1 : w.maximalIdeal.valuation K s = 1)
    (height_eq_one_when_in_ring : ∀ j, w.maximalIdeal.valuation K (t j) = 1) :
    ∑ j, Real.log (w (t j * (jacobian_matrix_entry_brunn_minkowski_lattice f s a t (some j) (valuation_based_index_choice Q a t w.maximalIdeal (some j)) /
        option_sum_construction s a t (valuation_based_index_choice Q a t w.maximalIdeal (some j))))) -
      (if ∃ i, w (option_sum_construction s a t (valuation_based_index_choice Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := by
  have hI : ∀ j, valuation_based_index_choice Q a t w.maximalIdeal (some j) = .inl (some j) := fun j => by simp [valuation_based_index_choice, hw]
  have hex : ¬ ∃ i, w (option_sum_construction s a t (valuation_based_index_choice Q a t w.maximalIdeal i)) ≠ 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | j
    · exact hi (valuation_unit_implies_place_unit w hs hs1)
    · rw [hI j] at hi
      exact hi (valuation_unit_implies_place_unit w (ht j) (height_eq_one_when_in_ring j))
  simp only [hex, ↓reduceIte, sub_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hI j]
  simp [jacobian_matrix_entry_brunn_minkowski_lattice, option_sum_construction, ht j]

private theorem constructed_element_satisfies_property [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : base_change_fiber_data (valuation_based_index_choice Q a t p) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [valuation_based_index_choice]
  split_ifs <;> simp

private theorem inl_satisfies_property : base_change_fiber_data (k := k) Sum.inl := ⟨rfl, fun _ => .inl rfl⟩

theorem main_result_wrapper_brunn_minkowski_lattice : implication_chain_a_brunn_minkowski_lattice := by
  intro sizes G frames g k f hg hf K _ _ hK s a t rational_in_zmultiples_implies_zero hf1 hs ha ht
  classical
  have hcard : Fintype.card (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  obtain h | h := frames g (Option (Fin k)) (Option (Fin k ⊕ Fin k)) (transformed_polynomial f) hcard
    (degree_bound_preserved_brunn_minkowski_lattice sizes hf hg) K hK (option_sum_construction s a t) (jacobian_matrix_entry_brunn_minkowski_lattice f s a t) (implicit_function_condition_brunn_minkowski_lattice rational_in_zmultiples_implies_zero hf1)
  · exact .inl h
  right
  intro Q hQ
  set x := option_sum_construction s a t
  set v := jacobian_matrix_entry_brunn_minkowski_lattice f s a t
  have htne : ∀ j, t j ≠ 0 := fun j => (ht j).1
  have H_product_rule : ∏ j, t j ≠ 0 := prod_ne_zero_iff.2 fun j _ => htne j
  set P : K := (s * ∏ j, t j)⁻¹ with h_p_def_4
  have hP : P ≠ 0 := inv_ne_zero (mul_ne_zero hs H_product_rule)
  set z : (Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) → Fin k → K :=
    fun I j => t j * (v (some j) (I (some j)) / x (I (some j)))
  have det_ratio_eq : ∀ I, base_change_fiber_data I → cauchy_determinant x v I = P * ∏ j, z I j := by
    intro I hI
    rw [jacobian_determinant_formula_brunn_minkowski_lattice f s a t hI, h_p_def_4, prod_mul_distrib]
    field_simp
    rfl
  have hz : ∀ I, base_change_fiber_data I → ∀ j, z I j ≠ 0 := fun I hI j =>
    mul_ne_zero (htne j) (jacobian_entry_nonzero f ha ht hI j)
  have h_wronskian_ne_zero : ∀ I, base_change_fiber_data I → cauchy_determinant x v I ≠ 0 := fun I hI => by
    rw [det_ratio_eq I hI]
    exact mul_ne_zero hP (prod_ne_zero_iff.2 fun j _ => hz I hI j)
  have key := h (fun _ => Sum.inl) (fun w => valuation_based_index_choice Q a t w.maximalIdeal) (fun _ => h_wronskian_ne_zero _ inl_satisfies_property)
    (fun w => h_wronskian_ne_zero _ (constructed_element_satisfies_property Q a t w.maximalIdeal))
  have hsum : ∑ l, logHeight₁ (x l) = log_height_sum s a t := by
    simp only [x, Fintype.sum_sum_type, Fintype.sum_option, option_sum_construction, Option.elim, log_height_sum, sum_add_distrib]
    ring
  rw [hsum] at key
  refine le_trans ?_ (key.trans_eq (by ring))
  have hinf : cauchy_determinant x v Sum.inl = P := by
    rw [det_ratio_eq _ inl_satisfies_property]
    refine (mul_eq_left₀ hP).2 (prod_eq_one fun j _ => ?_)
    simp only [z, v, x, jacobian_matrix_entry_brunn_minkowski_lattice, option_sum_construction, Option.elim, ite_true]
    field_simp [htne j]
  set Y : FinitePlace K → ℝ := fun w =>
    (∑ j, Real.log (w (z (valuation_based_index_choice Q a t w.maximalIdeal) j))) -
      @ite ℝ (∃ i, w (x (valuation_based_index_choice Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hY
  have hfin : ∀ w : FinitePlace K, Real.log (w (cauchy_determinant x v (valuation_based_index_choice Q a t w.maximalIdeal))) -
      @ite ℝ (∃ i, w (x (valuation_based_index_choice Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 = Real.log (w P) + Y w := by
    intro w
    have hI := constructed_element_satisfies_property Q a t w.maximalIdeal
    rw [det_ratio_eq _ hI, map_mul, map_prod, Real.log_mul ((FinitePlace.pos_iff).2 hP).ne'
      (prod_ne_zero_iff.2 fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne'),
      Real.log_prod fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne', hY]
    ring
  have h_support_subset_4 : Function.support Y ⊆ (Q.image FinitePlace.mk : Set (FinitePlace K)) := by
    intro w hw
    by_contra hn
    have aeval_x_in_q : w.maximalIdeal ∉ Q := fun hm => hn (by
      rw [coe_image]; exact ⟨_, hm, FinitePlace.mk_maximalIdeal w⟩)
    obtain ⟨hs1, height_eq_one_when_in_ring⟩ := hQ _ aeval_x_in_q
    exact hw ((congrArg₂ _ rfl (by split_ifs <;> rfl)).trans (log_place_sum_vanishes_outside_Q f hs htne Q w aeval_x_in_q hs1 height_eq_one_when_in_ring))
  have h_support_finite_7 : (Function.support fun w : FinitePlace K => Real.log (w P)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hP).subset fun w hw => ?_
    intro h1
    exact hw (by simp only [h1, Real.log_one])
  unfold bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2
  beta_reduce
  rw [hinf, finsum_congr hfin, finsum_add_distrib h_support_finite_7 ((Q.image FinitePlace.mk).finite_toSet.subset h_support_subset_4),
    ← add_assoc, product_formula_logs_sum_to_zero hP, zero_add, finsum_eq_sum_of_support_subset Y h_support_subset_4,
    sum_image fun p _ q _ h => FinitePlace.mk_eq_iff.1 h]
  refine sum_le_sum fun p hp => ?_
  have := sum_log_place_inequality f hs ha ht Q (FinitePlace.mk p) (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [FinitePlace.maximalIdeal_mk] at this
  refine this.trans_eq ?_
  simp only [hY, FinitePlace.maximalIdeal_mk]
  exact congrArg₂ _ rfl (by split_ifs <;> rfl)

end valuation_height_bounds_3.brunn_minkowski_lattice
