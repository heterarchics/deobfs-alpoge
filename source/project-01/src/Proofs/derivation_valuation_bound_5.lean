import Proofs.valuation_wronskian_bound_2
set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.G.zero_counting_open_domain
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Set

variable {K R : Type} [Field K] [CharZero K] [Field R] [Algebra K R]

theorem adjoin_algebraic_of_algebraically_independent (O : ValuationSubring R) (δ : Derivation K R R) (c : ∀ c : K, c ≠ 0 → O.valuation (algebraMap K R c) = 1)
    (h : ∀ a, O.valuation a < 1 → O.valuation (δ a) < 1) (u : R) (n : ℕ) : ∀ P : Polynomial K, P.natDegree = n → P ≠ 0 →
      O.valuation (Polynomial.aeval u P) < 1 → O.valuation (δ u) < 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro P rfl p0 lt
    by_cases z : P.natDegree = 0
    · obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.1 z
      rw [Polynomial.aeval_C, c a fun e => p0 (by rw [e, map_zero])] at lt
      exact absurd lt (lt_irrefl _)
    by_cases k : O.valuation (Polynomial.aeval u P.derivative) < 1
    · exact ih _ (Polynomial.natDegree_derivative_lt z) _ rfl
        (fun e => z (Polynomial.natDegree_eq_zero_of_derivative_eq_zero e)) k
    · have := h _ lt
      rw [Derivation.map_aeval, smul_eq_mul, map_mul] at this
      exact (le_mul_of_one_le_left' (not_lt.1 k)).trans_lt this

theorem from_avg (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (shift_deriv : derivation_approximation_framework.analytic_divisor_factorization) (O : ValuationSubring R) (z w u : Fin 2 → R)
    (D : Fin 2 → Derivation K R R) (f : derivation_approximation_framework.tangent_space_structure z D) (adjugate_times_eval : derivation_approximation_framework.transcendence_basis_special_element K O w 0) (un : derivation_approximation_framework.proper_analytic_action_data O (w 0))
    (hu : ∀ j, u j ∈ O ∧ ∃ P : Polynomial K, P ≠ 0 ∧ O.valuation (Polynomial.aeval (u j) P) < 1) :
    O.valuation (wronskian_2x2 D u) < O.valuation (wronskian_2x2 D w) := by
  obtain ⟨⟨D', f', -⟩, ch⟩ := main_result_6_2 K R f.fg (Fin 2) w adjugate_times_eval.1
  obtain ⟨ring_int_embedding, ch⟩ := ch z D f
  have scalar_mul_filtration_step : ∀ i a, a ∈ O → D' i a ∈ O := fun i a m => shift_deriv K R f.fg (Fin 2) O w 0 ((D' i).restrictScalars ℤ) adjugate_times_eval un (by
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · exact (congrArg (· ∈ O) ((D' i).map_algebraMap c)).mpr O.zero_mem
    · refine (congrArg (· ∈ O) (f'.dual i j)).mpr ?_
      split_ifs
      exacts [O.one_mem, O.zero_mem]) a (mem_univ a) m
  have c : ∀ c : K, c ≠ 0 → O.valuation (algebraMap K R c) = 1 := fun c c0 => by
    have := adjugate_times_eval.2.2 (MvPolynomial.C c) (MvPolynomial.C_ne_zero.2 c0) (by rw [MvPolynomial.vars_C]; exact Finset.notMem_empty _)
    rwa [MvPolynomial.aeval_C] at this
  have h : ∀ a, O.valuation a < 1 → O.valuation (D' 1 a) < 1 := fun a lt => by
    have m : a / w 0 ∈ O := (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]
      exact div_le_one_of_le₀ (un.2.2 a lt) zero_le')
    have e : D' 1 a = w 0 * D' 1 (a / w 0) := by
      conv_lhs => rw [← mul_div_cancel₀ a un.1]
      rw [Derivation.leibniz, f'.dual 1 0, if_neg (by decide), smul_zero, add_zero, smul_eq_mul]
    rw [e, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (scalar_mul_filtration_step 1 _ m))).trans_lt un.2.1
  have r1 : ∀ j, O.valuation (D' 1 (u j)) < 1 := fun j => by
    obtain ⟨P, p0, lt⟩ := (hu j).2
    exact adjoin_algebraic_of_algebraically_independent O (D' 1) c h (u j) _ P rfl p0 lt
  have r : ∀ i j, O.valuation (D' 0 (u i) * D' 1 (u j)) < 1 := fun i j => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (scalar_mul_filtration_step 0 _ (hu i).1))).trans_lt (r1 j)
  have : O.valuation (wronskian_2x2 D' u) < 1 := by
    rw [wronskian_2x2, Matrix.det_fin_two]
    exact O.valuation.map_sub_lt (r 0 1) (r 1 0)
  rw [ch D' f' u, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((map_ne_zero _).2 ring_int_embedding)) this

end ideal_saturation_main_theorems.G.zero_counting_open_domain
