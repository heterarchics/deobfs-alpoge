module
public import Proofs.fast_growing_dependence_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.valuation_height_and_degree_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

section Laws

variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem mvpoly_bound_monotone (h : g ≤ g') (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem zero_polynomial_satisfies_property : bounded_height_number_field_structure g (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

private theorem height_constant_number_field_approximation_and_witt_vectors (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_structure g (C m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 m hm

private theorem constant_one_genericity : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  simpa using height_constant_number_field_approximation_and_witt_vectors (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem valuation_neg_ball_containment_transcendence (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.1 hP

private theorem height_bound_addition_bound_increases (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g Q) : bounded_height_number_field_structure (g + 1) (P + Q) :=
  (bounded_poly_closure_properties_holds σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem valuation_mul_ball_containment_transcendence (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) : bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem support_card_le_pow_height (hP : bounded_height_number_field_structure g P) : P.support.card ≤ 2 ^ g :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.2.2.2.1 hP

end Laws

variable {ι K : Type} [Field K] {w : ι → K} {N N' : ℕ} {x y : K}

theorem approx_monotone_in_bound_v2 (h : bounded_rational_expression N w x) (hN : N ≤ N') : bounded_rational_expression N' w x := by
  obtain ⟨a, b, ha, hb, corollary_Q, hx⟩ := h
  exact ⟨a, b, mvpoly_bound_monotone hN ha, mvpoly_bound_monotone hN hb, corollary_Q, hx⟩

theorem evaluated_ratio_degree_bound {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_structure N P) : bounded_rational_expression N w (aeval w P) :=
  ⟨P, 1, hP, constant_one_genericity, by simp, by simp⟩

private theorem valuation_zero_ge_all : bounded_rational_expression 0 w (0 : K) :=
  ⟨0, 1, zero_polynomial_satisfies_property, constant_one_genericity, by simp, by simp⟩

private theorem one_height_bound_valuation_height_and_degree_bounds : bounded_rational_expression 0 w (1 : K) :=
  ⟨1, 1, constant_one_genericity, constant_one_genericity, by simp, by simp⟩

theorem height_add_bound (hx : bounded_rational_expression N w x) (hy : bounded_rational_expression N' w y) : bounded_rational_expression (N + N' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, corollary_Q, hx⟩ := hx
  obtain ⟨a', b', ha', hb', b_zero_eq, hy⟩ := hy
  refine ⟨a * b' + b * a', b * b', height_bound_addition_bound_increases (valuation_mul_ball_containment_transcendence ha hb')
    (by simpa [Nat.add_comm] using valuation_mul_ball_containment_transcendence hb ha'), mvpoly_bound_monotone (by omega) (valuation_mul_ball_containment_transcendence hb hb'),
    by rw [map_mul]; exact mul_ne_zero corollary_Q b_zero_eq, ?_⟩
  simp only [map_add, map_mul]
  rw [← hx, ← hy]
  ring

theorem height_neg_bound (hx : bounded_rational_expression N w x) : bounded_rational_expression N w (-x) := by
  obtain ⟨a, b, ha, hb, corollary_Q, hx⟩ := hx
  exact ⟨-a, b, valuation_neg_ball_containment_transcendence ha, hb, corollary_Q, by rw [map_neg, ← hx]; ring⟩

theorem height_sub_valuation_height_estimates (hx : bounded_rational_expression N w x) (hy : bounded_rational_expression N' w y) : bounded_rational_expression (N + N' + 1) w (x - y) := by
  rw [sub_eq_add_neg]
  exact height_add_bound hx (height_neg_bound hy)

theorem val_mul_valuation_height_and_degree_bounds (hx : bounded_rational_expression N w x) (hy : bounded_rational_expression N' w y) : bounded_rational_expression (N + N') w (x * y) := by
  obtain ⟨a, b, ha, hb, corollary_Q, hx⟩ := hx
  obtain ⟨a', b', ha', hb', b_zero_eq, hy⟩ := hy
  refine ⟨a * a', b * b', valuation_mul_ball_containment_transcendence ha ha', valuation_mul_ball_containment_transcendence hb hb',
    by rw [map_mul]; exact mul_ne_zero corollary_Q b_zero_eq, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy]
  ring

theorem ratio_degree_bound (hx : bounded_rational_expression N w x) (hy : bounded_rational_expression N' w y) (h0 : y ≠ 0) :
    bounded_rational_expression (N + N') w (x / y) := by
  obtain ⟨a, b, ha, hb, corollary_Q, hx⟩ := hx
  obtain ⟨a', b', ha', hb', b_zero_eq, hy⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hy]; exact mul_ne_zero b_zero_eq h0
  refine ⟨a * b', b * a', valuation_mul_ball_containment_transcendence ha hb', valuation_mul_ball_containment_transcendence hb ha',
    by rw [map_mul]; exact mul_ne_zero corollary_Q ha0, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy, div_eq_mul_inv]
  linear_combination (aeval w b * aeval w b' * x) * mul_inv_cancel₀ h0

theorem approx_sum_bound {β : Type} (s : Finset β) (f : β → K) (h : ∀ j ∈ s, bounded_rational_expression N w (f j)) :
    bounded_rational_expression (s.card * (N + 1)) w (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (valuation_zero_ge_all : bounded_rational_expression 0 w (0 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have hs := height_add_bound (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact approx_monotone_in_bound_v2 hs (le_of_eq (by ring))

private theorem height_pow_valuation_height_estimates (hx : bounded_rational_expression N w x) (k : ℕ) : bounded_rational_expression (k * N) w (x ^ k) := by
  induction k with
  | zero => simpa using (one_height_bound_valuation_height_and_degree_bounds : bounded_rational_expression 0 w (1 : K))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact val_mul_valuation_height_and_degree_bounds ih hx

private theorem val_finset_prod_valuation_height_and_degree_bounds {β : Type} (s : Finset β) (f : β → K) (g : β → ℕ)
    (h : ∀ j ∈ s, bounded_rational_expression (g j) w (f j)) : bounded_rational_expression (∑ j ∈ s, g j) w (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one_height_bound_valuation_height_and_degree_bounds : bounded_rational_expression 0 w (1 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact val_mul_valuation_height_and_degree_bounds (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem val_mv_poly_eval {σ : Type} {M : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure M P) (u : σ → K)
    (hu : ∀ j, bounded_rational_expression N w (u j)) : bounded_rational_expression (2 ^ M * (M * N + M + 1)) w (aeval u P) := by
  classical
  have log_height_bound : ∀ α ∈ P.support, bounded_rational_expression (M * N + M) w (aeval u (monomial α (P.coeff α))) := by
    intro α hα
    rw [aeval_monomial]
    have hc : bounded_rational_expression M w (algebraMap ℤ K (P.coeff α)) := by
      have hC : bounded_height_number_field_structure M (C (P.coeff α) : MvPolynomial ι ℤ) :=
        height_constant_number_field_approximation_and_witt_vectors _ ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs)
          (fun a _ => Nat.zero_le _) hα).trans hP.2)
      simpa [aeval_C] using evaluated_ratio_degree_bound (w := w) hC
    have H_product_rule : bounded_rational_expression ((∑ j ∈ α.support, α j) * N) w (α.prod fun j e => u j ^ e) := by
      rw [Finset.sum_mul]
      exact val_finset_prod_valuation_height_and_degree_bounds _ _ _ fun j _ => height_pow_valuation_height_estimates (hu j) (α j)
    have total_coeff_degree : (∑ j ∈ α.support, α j) ≤ M := (le_totalDegree hα).trans hP.1
    have hle := Nat.mul_le_mul_right N total_coeff_degree
    exact approx_monotone_in_bound_v2 (val_mul_valuation_height_and_degree_bounds hc H_product_rule) (by omega)
  rw [P.as_sum, map_sum]
  exact approx_monotone_in_bound_v2 (approx_sum_bound _ _ log_height_bound) (Nat.mul_le_mul_right _ (support_card_le_pow_height hP))

end valuation_height_bounds_3.derivation_height_main.valuation_height_and_degree_bounds
