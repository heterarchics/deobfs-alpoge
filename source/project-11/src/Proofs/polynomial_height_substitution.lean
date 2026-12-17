import Proofs.bounded_height_growth
import Proofs.charpoly_height_closure
import Proofs.mv_poly_height_monotone
import Proofs.integral_closure_height

section

namespace multivariate_polynomial_homogeneous.number_field_height_closure.step_down_property

open MvPolynomial IntermediateField height_bound_arithmetic

section Constants

theorem const_height_bound_forward {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) :
    size_constraints X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, (multivariate_polynomial_homogeneous.nat_abs_sum_C_multivariate_polynomial_homogeneous c).trans_le h⟩

theorem const_height_bound_backward {X a : ℕ} {σ : Type} {c : ℤ}
    (h : size_constraints X a (C c : MvPolynomial σ ℤ)) : c.natAbs ≤ X ^ a :=
  (multivariate_polynomial_homogeneous.nat_abs_sum_C_multivariate_polynomial_homogeneous c).symm.trans_le h.2

end Constants

section section_name_17

variable (h_height_axiom : integral_element_height_closure_props) {X s : ℕ} (hX : 2 ≤ X)
include h_height_axiom hX

private theorem sum_height_bound_polynomial_substitution_evaluation_2 {a : ℕ} (f : ℕ → integral_closure_of_multivariate_polys s) :
    ∀ n : ℕ, (∀ k < n, bounded_growth_embeddings X a (f k)) → bounded_growth_embeddings X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using zero_bounded_growth_and_height_estimates hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    simpa using height_add_le_max_succ h_height_axiom hX
      (sum_height_bound_polynomial_substitution_evaluation_2 f n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n n.lt_succ_self)

end section_name_17

theorem algebra_map_compatibility_polynomial_substitution_evaluation_2 {s : ℕ} (P : mv_polynomial_int s) :
    ((poly_to_integral_closure_map P : integral_closure_of_multivariate_polys s) : algebraic_closure_rational_function s) =
      algebraMap (fraction_ring_mv_poly_int s) (algebraic_closure_rational_function s) (algebraMap (mv_polynomial_int s) (fraction_ring_mv_poly_int s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem exists_element_with_prescribed_eval (h_height_axiom : integral_element_height_closure_props) {X β n s : ℕ} (hX : 2 ≤ X)
    (q : Polynomial (mv_polynomial_int s)) (hq : poly_of_mv_poly_bounded_algebraic_height_bounds_5 X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ)
    (hh : h₀.natAbs ≤ X ^ β) (τ : integral_closure_of_multivariate_polys s) (hτ : bounded_growth_embeddings X β τ) :
    ∃ z : integral_closure_of_multivariate_polys s, bounded_growth_embeddings X ((n + 1) * β + (n + 1)) z ∧
      (z : algebraic_closure_rational_function s) ∈ (fraction_ring_mv_poly_int s)⟮(τ : algebraic_closure_rational_function s)⟯ ∧
      ∀ (χ : integral_closure_of_multivariate_polys s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp poly_to_integral_closure_map) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), poly_to_integral_closure_map (q.coeff k) * (h₀ : integral_closure_of_multivariate_polys s) ^ (n - k) * τ ^ k,
    ?_, ?_, ?_⟩
  · refine sum_height_bound_polynomial_substitution_evaluation_2 h_height_axiom hX _ (n + 1) fun k hk => ?_
    refine monotone_exponent_bounded_growth_and_height_estimates h_height_axiom hX (height_mul_le_add_bounded_growth_and_height_estimates h_height_axiom hX (height_mul_le_add_bounded_growth_and_height_estimates h_height_axiom hX (height_val_of_height_bound h_height_axiom hX (hq.2 k))
      (height_pow_le_mul_bounded_growth_and_height_estimates h_height_axiom hX (int_cast_has_bounded_height h₀ hh) (n - k))) (height_pow_le_mul_bounded_growth_and_height_estimates h_height_axiom hX hτ k)) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)]
    ring
  · have hP (P : mv_polynomial_int s) : ((poly_to_integral_closure_map P : integral_closure_of_multivariate_polys s) : algebraic_closure_rational_function s) ∈ (fraction_ring_mv_poly_int s)⟮(τ : algebraic_closure_rational_function s)⟯ := by
      rw [algebra_map_compatibility_polynomial_substitution_evaluation_2]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (intCast_mem _ _) _))
      (pow_mem (mem_adjoin_simple_self _ _) _)
  · intro χ c hc
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_intCast, hc, RingHom.comp_apply, mul_pow,
      ← pow_sub_mul_pow (h₀ : ℂ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring

theorem root_field_degree_bound_polynomial_substitution_evaluation_2 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω)
    (hq : q.Monic) (hn : q.natDegree ≤ n) (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, pm_intertwining⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, pm_intertwining, by rwa [← Polynomial.aeval_def]⟩
  have total_coeff_degree : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y pm_intertwining.ne_zero hp0)
    omega
  have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hint
  have : Module.Free K K⟮y⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F K⟮y⟯ := Module.Finite.trans K _
  refine ⟨K⟮y⟯.restrictScalars F, fun x hx => K⟮y⟯.algebraMap_mem ⟨x, hx⟩,
    mem_adjoin_simple_self K y, inferInstanceAs (FiniteDimensional F K⟮y⟯), ?_⟩
  calc Module.finrank F (K⟮y⟯.restrictScalars F)
      = Module.finrank F K * Module.finrank K K⟮y⟯ := (Module.finrank_mul_finrank F K K⟮y⟯).symm
    _ ≤ Module.finrank F K * n := by
      rw [adjoin.finrank hint]
      exact Nat.mul_le_mul_left _ total_coeff_degree

section valuation_pullback_relations

variable {s r : ℕ} (e : Fin s → ℕ)

def elementary_matrix_left_polynomial_substitution_evaluation_2 : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim
    (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def elementary_matrix_right : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1)
      fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem elem_matrix_left_row_action {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (i : Fin s) (l : n) :
    (elementary_matrix_left_polynomial_substitution_evaluation_2 (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [elementary_matrix_left_polynomial_substitution_evaluation_2, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem elem_matrix_left_col_action {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (j : Fin (r + 1)) (l : n) :
    (elementary_matrix_left_polynomial_substitution_evaluation_2 (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [elementary_matrix_left_polynomial_substitution_evaluation_2, Matrix.mul_apply, Pi.single_apply]

theorem elem_matrices_are_inverses : elementary_matrix_left_polynomial_substitution_evaluation_2 (r := r) e * elementary_matrix_right (r := r) e = 1 := by
  ext (i | j) l
  · rw [elem_matrix_left_row_action]
    simp [elementary_matrix_right, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [elem_matrix_left_col_action]
    cases j using Fin.cases <;> simp [elementary_matrix_right, Matrix.one_apply, Pi.single_apply, eq_comm]

def fin_sum_fin_reindex (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem elementary_matrix_right_mul_left_eq_one : elementary_matrix_right (r := r) e * elementary_matrix_left_polynomial_substitution_evaluation_2 (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (fin_sum_fin_reindex s r).symm).mp (elem_matrices_are_inverses e)

theorem elem_matrix_right_col_action {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (i : Fin s) :
    (M * elementary_matrix_right (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [elementary_matrix_right, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem elem_matrix_right_zero_col {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) :
    (M * elementary_matrix_right (r := r) e) l (Sum.inr 0) =
      M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [elementary_matrix_right, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem matrix_mul_succ_shift_eq {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) (j : Fin r) : (M * elementary_matrix_right (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [elementary_matrix_right, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end valuation_pullback_relations

end multivariate_polynomial_homogeneous.number_field_height_closure.step_down_property
