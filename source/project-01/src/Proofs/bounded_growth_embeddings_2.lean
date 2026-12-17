module
public import Proofs.primitive_element_height_bounds
public import Proofs.height_monotonicity

@[expose] public section

namespace bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.dual_extension_main_theorem
open MvPolynomial IntermediateField

section Constants

theorem height_of_constant_poly {σ : Type} (c : ℤ) : mv_polynomial_coefficient_sum_abs (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, ite_eq_right hc, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem bound_nat_abs_implies {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : choice_admissibility X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [height_of_constant_poly]; exact h⟩

theorem implies_bound_nat_abs {X a : ℕ} {σ : Type} {c : ℤ} (h : choice_admissibility X a (C c : MvPolynomial σ ℤ)) :
    c.natAbs ≤ X ^ a := by
  rw [← height_of_constant_poly (σ := σ)]; exact h.2

end Constants

section section_name_33
variable (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) {X s : ℕ} (hX : 2 ≤ X)
include h_height_axiom hX

theorem valuation_monotone_tower_bounds_and_valuations {a b : ℕ} {y : integral_closure_of_poly_in_alg_closure s} (hy : bounded_growth_embeddings X a y) (hab : a ≤ b) : bounded_growth_embeddings X b y :=
  (h_height_axiom s X a b y y hX).1 hy hab

theorem mul_polynomial_evaluation_and_degree_bounds {a b : ℕ} {y y' : integral_closure_of_poly_in_alg_closure s} (hy : bounded_growth_embeddings X a y) (hy' : bounded_growth_embeddings X b y') : bounded_growth_embeddings X (a + b) (y * y') :=
  (h_height_axiom s X a b y y' hX).2.2.2.1 hy hy'

theorem add_polynomial_evaluation_and_degree_bounds {a b : ℕ} {y y' : integral_closure_of_poly_in_alg_closure s} (hy : bounded_growth_embeddings X a y) (hy' : bounded_growth_embeddings X b y') :
    bounded_growth_embeddings X (max a b + 1) (y + y') :=
  (h_height_axiom s X a b y y' hX).2.2.1 hy hy'

theorem of_polynomial_evaluation_and_degree_bounds {b : ℕ} {P : mv_poly_over_int s} (h : choice_admissibility X b P) : bounded_growth_embeddings X b (poly_to_integral_closure_map P) :=
  (h_height_axiom s X b b 0 0 hX).2.2.2.2.1 P h

theorem zero_polynomial_evaluation_and_degree_bounds (a : ℕ) : bounded_growth_embeddings X a (0 : integral_closure_of_poly_in_alg_closure s) := by
  have h := of_polynomial_evaluation_and_degree_bounds h_height_axiom hX (bound_nat_abs_implies (σ := Fin s) (X := X) (a := a) (c := 0) (by simp))
  rwa [map_zero, map_zero] at h

theorem one_polynomial_evaluation_and_degree_bounds : bounded_growth_embeddings X 0 (1 : integral_closure_of_poly_in_alg_closure s) := by
  have h := of_polynomial_evaluation_and_degree_bounds h_height_axiom hX (bound_nat_abs_implies (σ := Fin s) (X := X) (a := 0) (c := 1) (by simp))
  rwa [map_one, map_one] at h

theorem pow_polynomial_evaluation_and_degree_bounds {a : ℕ} {y : integral_closure_of_poly_in_alg_closure s} (hy : bounded_growth_embeddings X a y) : ∀ n : ℕ, bounded_growth_embeddings X (n * a) (y ^ n)
  | 0 => by simpa using one_polynomial_evaluation_and_degree_bounds h_height_axiom hX
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact mul_polynomial_evaluation_and_degree_bounds h_height_axiom hX (pow_polynomial_evaluation_and_degree_bounds hy n) hy

theorem sum_range_2 {a : ℕ} (f : ℕ → integral_closure_of_poly_in_alg_closure s) :
    ∀ n : ℕ, (∀ k < n, bounded_growth_embeddings X a (f k)) → bounded_growth_embeddings X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using zero_polynomial_evaluation_and_degree_bounds h_height_axiom hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1 := sum_range_2 f n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have := add_polynomial_evaluation_and_degree_bounds h_height_axiom hX h1 (h n (Nat.lt_succ_self n))
    rwa [max_eq_left (Nat.le_add_right a n)] at this

end section_name_33

theorem algebra_map_commutes_polynomial_evaluation_and_degree_bounds {s : ℕ} (P : mv_poly_over_int s) :
    ((poly_to_integral_closure_map P : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem main_approximation_theorem_polynomial_evaluation_and_degree_bounds (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) {X β n s : ℕ} (hX : 2 ≤ X) (q : Polynomial (mv_poly_over_int s))
    (hq : poly_of_mv_poly_bounded_algebraic_height_bounds_5 X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ) (hh : h₀.natAbs ≤ X ^ β) (τ : integral_closure_of_poly_in_alg_closure s)
    (hτ : bounded_growth_embeddings X β τ) :
    ∃ z : integral_closure_of_poly_in_alg_closure s, bounded_growth_embeddings X ((n + 1) * β + (n + 1)) z ∧ (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(τ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ ∧
      ∀ (χ : integral_closure_of_poly_in_alg_closure s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp poly_to_integral_closure_map) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), poly_to_integral_closure_map (q.coeff k) * poly_to_integral_closure_map (C h₀) ^ (n - k) * τ ^ k, ?_, ?_, ?_⟩
  · refine sum_range_2 h_height_axiom hX _ (n + 1) fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    have h1 := of_polynomial_evaluation_and_degree_bounds h_height_axiom hX (hq.2 k)
    have h2 := pow_polynomial_evaluation_and_degree_bounds h_height_axiom hX (of_polynomial_evaluation_and_degree_bounds h_height_axiom hX (bound_nat_abs_implies (σ := Fin s) hh)) (n - k)
    have h3 := pow_polynomial_evaluation_and_degree_bounds h_height_axiom hX hτ k
    refine valuation_monotone_tower_bounds_and_valuations h_height_axiom hX (mul_polynomial_evaluation_and_degree_bounds h_height_axiom hX (mul_polynomial_evaluation_and_degree_bounds h_height_axiom hX h1 h2) h3) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel hk']; ring
  · have h_quaternion_member : (τ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(τ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ := mem_adjoin_simple_self _ _
    have hP : ∀ P : mv_poly_over_int s, ((poly_to_integral_closure_map P : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(τ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ := fun P => by
      rw [algebra_map_commutes_polynomial_evaluation_and_degree_bounds]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (hP _) _)) (pow_mem h_quaternion_member _)
  · intro χ c hc
    have hC : χ (poly_to_integral_closure_map (C h₀)) = h₀ := by simp
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_mul, map_pow, map_pow, hC, hc, RingHom.comp_apply, mul_pow, ← pow_sub_mul_pow (h₀ : ℂ) hk']
    ring

theorem root_field_extension_bound {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (K : IntermediateField F Ω)
    [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω) (hq : q.Monic) (hn : q.natDegree ≤ n)
    (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, pm_intertwining_2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, pm_intertwining_2, by rw [← Polynomial.aeval_def]; exact hp0⟩
  have total_coeff_degree : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y pm_intertwining_2.ne_zero hp0)
    omega
  have : FiniteDimensional K (adjoin K {y}) := adjoin.finiteDimensional hint
  have : Module.Free K (adjoin K {y}) := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F (adjoin K {y}) := Module.Finite.trans K _
  refine ⟨(adjoin K {y}).restrictScalars F, fun x hx => ?_, mem_adjoin_simple_self K y,
    (inferInstance : FiniteDimensional F (adjoin K {y})), ?_⟩
  · exact (adjoin K {y}).algebraMap_mem ⟨x, hx⟩
  · have h1 : Module.finrank F ((adjoin K {y}).restrictScalars F) =
        Module.finrank F K * Module.finrank K (adjoin K {y}) := by
      rw [Module.finrank_mul_finrank F K (adjoin K {y})]; rfl
    rw [h1, adjoin.finrank hint]
    exact Nat.mul_le_mul_left _ total_coeff_degree

section valuation_pullback_relations
variable {s r : ℕ} (e : Fin s → ℕ)

def matrix_sum_elim_construction : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def elementary_matrix_left_polynomial_evaluation_and_degree_bounds : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1) fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem elementary_matrix_left_mul_apply_inl {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (i : Fin s) (l : n) :
    (matrix_sum_elim_construction (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [matrix_sum_elim_construction, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem elementary_matrix_left_mul_apply_inr {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (j : Fin (r + 1))
    (l : n) : (matrix_sum_elim_construction (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [matrix_sum_elim_construction, Matrix.mul_apply, Pi.single_apply]

theorem elementary_matrix_left_mul_right_eq_one : matrix_sum_elim_construction (r := r) e * elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e = 1 := by
  ext x y
  rcases x with i | j
  · rw [elementary_matrix_left_mul_apply_inl]
    simp [elementary_matrix_left_polynomial_evaluation_and_degree_bounds, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [elementary_matrix_left_mul_apply_inr]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [elementary_matrix_left_polynomial_evaluation_and_degree_bounds, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [elementary_matrix_left_polynomial_evaluation_and_degree_bounds, Matrix.one_apply, Pi.single_apply, eq_comm]

def fin_sum_fin_reindex (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem elementary_matrix_right_mul_left_eq_one : elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e * matrix_sum_elim_construction (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (fin_sum_fin_reindex s r).symm).mp (elementary_matrix_left_mul_right_eq_one e)

theorem elementary_matrix_right_mul_apply_inl_succ {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) (i : Fin s) :
    (M * elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [elementary_matrix_left_polynomial_evaluation_and_degree_bounds, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem elementary_matrix_right_mul_apply_inr_zero {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) :
    (M * elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e) l (Sum.inr 0) = M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [elementary_matrix_left_polynomial_evaluation_and_degree_bounds, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem elementary_matrix_right_mul_apply_inr_succ {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (j : Fin r) : (M * elementary_matrix_left_polynomial_evaluation_and_degree_bounds (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [elementary_matrix_left_polynomial_evaluation_and_degree_bounds, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end valuation_pullback_relations

end bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.dual_extension_main_theorem
