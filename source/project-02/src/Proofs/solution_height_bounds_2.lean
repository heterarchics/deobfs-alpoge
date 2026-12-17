module
public import Proofs.bounded_subring_height
public import Proofs.span_independent_coefficient_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds

section cramer_rule_determinant

variable {F : Type} [Field F] [NumberField F]

private def def_p_adic_determinant_valuation_bounds (n : ℕ) : ℝ := Real.log n.factorial + n.factorial * n

private theorem log_factorial_bound_nonneg (n : ℕ) : 0 ≤ def_p_adic_determinant_valuation_bounds n :=
  add_nonneg (Real.log_nonneg (by exact_mod_cast n.factorial_pos)) (by positivity)

private theorem det_height_bound_linear_recurrence_and_polynomial_bounds {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n F) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, ht (M i j) ≤ B) : ht M.det ≤ def_p_adic_determinant_valuation_bounds (Fintype.card n) * (B + 1) := by
  have log_height_bound : ∀ σ : Equiv.Perm n, ht (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ Fintype.card n * B := by
    intro σ
    have hp : ht (∏ i, M (σ i) i) ≤ Fintype.card n * B :=
      (height_finset_prod_le_linear_recurrence_and_polynomial_bounds _ _).trans (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hp
  rw [Matrix.det_apply]
  refine (height_sum_bound_height_bounds_and_ax_schwarz_zilber _ _).trans ?_
  have hs := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => log_height_bound σ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] at hs
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card n).factorial by exact_mod_cast Nat.factorial_pos _)
  rw [Finset.card_univ, Fintype.card_perm]
  unfold def_p_adic_determinant_valuation_bounds
  nlinarith [mul_nonneg hl hB,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card n).factorial) (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]

private theorem linear_system_solution_height_bound_linear_recurrence_and_polynomial_bounds {r m : Type*} [Fintype r] [Finite m] (A : Matrix m r F) (b : m → F)
    (c : r → F) {B : ℝ} (hB : 0 ≤ B) (hA : LinearIndependent F A.col) (hAB : ∀ i j, ht (A i j) ≤ B)
    (hb : ∀ i, ht (b i) ≤ B) (h : A.mulVec c = b) (j : r) :
    ht (c j) ≤ 2 * def_p_adic_determinant_valuation_bounds (Fintype.card r) * (B + 1) := by
  classical
  obtain ⟨I, hI⟩ := exists_nonsingular_eval_matrix A hA
  set M := A.submatrix I id
  have combined_geometry_hyp : M.mulVec c = fun i => b (I i) := by
    ext i; rw [← h]; rfl
  have hc : M.det • c = M.cramer (fun i => b (I i)) := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← combined_geometry_hyp, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcj : c j = (M.updateCol j fun i => b (I i)).det / M.det := by
    rw [← Matrix.cramer_apply, ← hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h1 := det_height_bound_linear_recurrence_and_polynomial_bounds M hB fun i k => hAB (I i) k
  have h2 := det_height_bound_linear_recurrence_and_polynomial_bounds (M.updateCol j fun i => b (I i)) hB fun i k => by
    rw [Matrix.updateCol_apply]; split_ifs
    exacts [hb _, hAB _ _]
  rw [hcj]
  linarith [ht_div_le (M.updateCol j fun i => b (I i)).det M.det]

end cramer_rule_determinant

theorem uniform_solution_height_bound (r : Type*) [Fintype r] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (m : Type) [Finite m] (A : Matrix m r F) (b : m → F) (c : r → F) (B : ℝ),
      0 ≤ B → LinearIndependent F A.col → (∀ i j, ht (A i j) ≤ B) → (∀ i, ht (b i) ≤ B) → A.mulVec c = b →
      ∀ j, ht (c j) ≤ C * (B + 1) :=
  ⟨2 * def_p_adic_determinant_valuation_bounds (Fintype.card r), by linarith [log_factorial_bound_nonneg (Fintype.card r)],
    fun _ _ _ _ _ A b c _ hB hA hAB hb h j => linear_system_solution_height_bound_linear_recurrence_and_polynomial_bounds A b c hB hA hAB hb h j⟩

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem bounded_subring_linear_recurrence_and_polynomial_bounds.componentwise_solution_membership {m r : Type*} [Finite m] [Fintype r] (A : Matrix m r (bounded_subring_linear_recurrence_and_polynomial_bounds F H))
    (b : m → bounded_subring_linear_recurrence_and_polynomial_bounds F H) (c : r → ∀ o, F o)
    (h : ∀ o, (∀ j, c j o = 0) ∨ (LinearIndependent (F o) (A.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).col ∧
      (A.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).mulVec (fun j => c j o) = fun i => (b i).1 o)) (j : r) :
    c j ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H := by
  obtain ⟨K, hK, hx⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_bounded (Sum.elim (fun p : m × r => A p.1 p.2) b)
  set C := 2 * def_p_adic_determinant_valuation_bounds (Fintype.card r)
  have hC : 0 ≤ C := by linarith [log_factorial_bound_nonneg (Fintype.card r)]
  refine bounded_subring_linear_recurrence_and_polynomial_bounds.mem_R_iff_zero.2 ⟨C * (K + 1), fun o => ?_⟩
  have hM : 1 ≤ max 1 (H o) := le_max_left _ _
  rcases h o with h0 | ⟨hA, h_chart_def⟩
  · rw [h0 j, height_zero_height_bound_algebraic_independence]; positivity
  · have := linear_system_solution_height_bound_linear_recurrence_and_polynomial_bounds _ _ _ (by positivity) hA (fun i k => hx (Sum.inl (i, k)) o)
      (fun i => hx (Sum.inr i) o) h_chart_def j
    refine this.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hM hC]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
