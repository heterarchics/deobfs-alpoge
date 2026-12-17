module

public import Proofs.integer_representable_equivalence
public import Proofs.lagrange_interpolation_basis

@[expose] public section

open Finset Polynomial

namespace entropy_decomposition_determinant.lagrange_interp_polynomials

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

noncomputable def sum_product_eval_lagrange_interp_polynomials (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def dual_vector_sum_formula (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

theorem nat_degree_le_bound (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (sum_product_eval_lagrange_interp_polynomials A T x).natDegree ≤ dual_vector_sum_formula A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun v _ => ?_)
  exact le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

omit [∀ v, Fintype (X v)] in
theorem eval_commutes_with_sum_product (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (sum_product_eval_lagrange_interp_polynomials A T x).eval t = tensor_contraction (fun v a b => (A v a b).eval t) T x := by
  simp only [sum_product_eval_lagrange_interp_polynomials, tensor_contraction, eval_finsetSum, eval_mul, eval_prod, eval_C]

theorem coeff_product_at_top_degree {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose r hr using fun i => X_pow_dvd_iff.2 (hp i)
  have h0 : ∀ i, (p i).coeff e = (r i).coeff 0 := fun i => by
    rw [hr i, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  simp only [h0]
  simp only [hr, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_prod]

omit [∀ v, Fintype (X v)] in
theorem scalar_factor_extraction (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    tensor_contraction (fun v a b => (if v = o then c else 1) * B v a b) T x = c * tensor_contraction B T x := by
  simp only [tensor_contraction, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, mul_sum, mul_assoc]

theorem coefficient_extraction_formula_lagrange_interp_polynomials {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : polynomial_interpolation_condition_entropy_decomposition_determinant_2 A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    power_2 n S x = ∑ j : Fin (dual_vector_sum_formula A * n + 1), (lagrange_basis_polynomial_lagrange_interp_polynomials j).coeff (e * n) *
      tensor_contraction (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (twisted_filtration j)) (power_2 n T) x := by
  have ideal_restriction_norm_bound : ∀ i : Fin n, ∀ d < e, (sum_product_eval_lagrange_interp_polynomials A T fun v => x v i).coeff d = 0 := fun i d hd =>
    (h _ d hd.le).trans (ite_eq_right hd.ne)
  have htop : ∀ i : Fin n, (sum_product_eval_lagrange_interp_polynomials A T fun v => x v i).coeff e = S fun v => x v i := fun i =>
    (h _ e le_rfl).trans (ite_eq_left rfl)
  have total_coeff_degree : (∏ i : Fin n, sum_product_eval_lagrange_interp_polynomials A T fun v => x v i).natDegree < dual_vector_sum_formula A * n + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
    refine (sum_le_sum fun i _ => nat_degree_le_bound A T _).trans ?_
    simp [mul_comm]
  have hcoeff := coeff_reconstruction_from_nodes _ total_coeff_degree (e * n)
  rw [coeff_product_at_top_degree _ ideal_restriction_norm_bound] at hcoeff
  simp only [htop, eval_prod, eval_commutes_with_sum_product] at hcoeff
  refine hcoeff.trans (sum_congr rfl fun j _ => ?_)
  rw [eq_fin, ← contraction_product_decomposition (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y)
    (fun _ v a b => (A v a b).eval (twisted_filtration j))]
  rfl

end entropy_decomposition_determinant.lagrange_interp_polynomials
