module

public import Proofs.integer_representable_equivalence
public import Proofs.lagrange_basis_interpolation

@[expose] public section

open Finset Polynomial

namespace entropy_decomposition_determinant.lagrange_interp_polynomials

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

noncomputable def sum_product_eval_lagrange_interp_polynomials (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def degree_2 (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

theorem interp_poly_degree_bound_lagrange_interp_polynomials (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (sum_product_eval_lagrange_interp_polynomials A T x).natDegree ≤ degree_2 A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans <|
    (natDegree_prod_le _ _).trans <| sum_le_sum fun v _ => ?_
  exact le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

omit [∀ v, Fintype (X v)] in
theorem interp_poly_eval_commutes (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (sum_product_eval_lagrange_interp_polynomials A T x).eval t = factor_sum_product (fun v a b => (A v a b).eval t) T x := by
  simp [sum_product_eval_lagrange_interp_polynomials, factor_sum_product, eval_finsetSum, eval_prod]

theorem product_coeff_at_shifted_degree {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose q hq using fun i => X_pow_dvd_iff.mpr (hp i)
  rw [prod_congr rfl fun i _ => hq i, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_prod]
  exact prod_congr rfl fun i _ => by rw [hq i, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]

omit [∀ v, Fintype (X v)] in
theorem single_factor_scalar_extraction (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    factor_sum_product (fun v a b => (if v = o then c else 1) * B v a b) T x = c * factor_sum_product B T x := by
  simp only [factor_sum_product, prod_mul_distrib, prod_ite_eq', mem_univ, if_true, mul_sum, mul_assoc]

theorem interpolation_coefficient_expansion {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : polynomial_interpolation_condition_entropy_decomposition_determinant_3 A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    nat_poly_bound_growth_bound_predicates n S x = ∑ j : Fin (degree_2 A * n + 1), (nodal_derivative_expansion j).coeff (e * n) *
      factor_sum_product (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (negated_fin_embedding j))
        (nat_poly_bound_growth_bound_predicates n T) x := by
  set P : ℚ[X] := ∏ i, sum_product_eval_lagrange_interp_polynomials A T fun v => x v i with hP
  have total_coeff_degree : P.natDegree < degree_2 A * n + 1 := Nat.lt_succ_of_le <| (natDegree_prod_le _ _).trans <|
    (sum_le_sum fun i _ => interp_poly_degree_bound_lagrange_interp_polynomials A T _).trans (by simp [mul_comm])
  have hc : P.coeff (e * n) = nat_poly_bound_growth_bound_predicates n S x := by
    rw [hP, product_coeff_at_shifted_degree]
    · exact prod_congr rfl fun i _ => by simpa [sum_product_eval_lagrange_interp_polynomials] using h (fun v => x v i) e le_rfl
    · intro i d hd
      simpa [sum_product_eval_lagrange_interp_polynomials, hd.ne] using h (fun v => x v i) d hd.le
  rw [← hc, coeff_interpolation_formula P total_coeff_degree]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [hP, eval_prod]
  simp only [interp_poly_eval_commutes]
  exact congrFun (product_decomposition_entropy_decomposition_determinant (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y)
    (fun _ v a b => (A v a b).eval (negated_fin_embedding j)) fun _ => T) x

end entropy_decomposition_determinant.lagrange_interp_polynomials
