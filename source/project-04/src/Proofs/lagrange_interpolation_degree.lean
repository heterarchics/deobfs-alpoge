module
public import Proofs.weierstrass_p_lattice_3

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {ι k : Type*} [Field k]

theorem product_squares_monic (a : ι → k) (s : Finset ι) : (product_of_squares a s).Monic :=
  monic_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2

theorem product_squares_degree (a : ι → k) (s : Finset ι) : (product_of_squares a s).natDegree = 2 * s.card := by
  rw [product_of_squares, natDegree_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2]
  simp [mul_comm]

private theorem single_term_degree_bound (a c d : ι → k) (s : Finset ι) {t : ι} (ht : t ∈ s) :
    ((C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree ≤
      2 * s.card - 1 := by
  have h1 : (C (c t) + C (d t) * (X - C (a t))).natDegree ≤ 1 := by compute_degree
  have h2 : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree = 2 * (s.card - 1) := by
    rw [← Finset.card_erase_of_mem ht]
    exact product_squares_degree a (s.erase t)
  have h3 : 0 < s.card := Finset.card_pos.mpr ⟨t, ht⟩
  refine natDegree_mul_le.trans ?_
  omega

private theorem x_times_product_squares_degree (a : ι → k) (s : Finset ι) :
    (X * product_of_squares a s).natDegree = 2 * s.card + 1 := by
  rw [monic_X.natDegree_mul (product_squares_monic a s), natDegree_X, product_squares_degree, add_comm]

private theorem sum_degree_less_than_x_product (a c d : ι → k) (s : Finset ι) :
    (∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).degree <
      (X * product_of_squares a s).degree := by
  refine degree_lt_degree ?_
  rw [x_times_product_squares_degree]
  refine (natDegree_sum_le_of_forall_le _ _ fun t ht => single_term_degree_bound a c d s ht).trans_lt ?_
  omega

theorem lagrange_interpolation_monic (a c d : ι → k) (s : Finset ι) : (derivative_like_polynomial a c d s).Monic :=
  (monic_X.mul (product_squares_monic a s)).add_of_left (sum_degree_less_than_x_product a c d s)

theorem lagrange_interpolation_degree (a c d : ι → k) (s : Finset ι) :
    (derivative_like_polynomial a c d s).natDegree = 2 * s.card + 1 := by
  rw [derivative_like_polynomial, natDegree_add_eq_left_of_degree_lt (sum_degree_less_than_x_product a c d s),
    x_times_product_squares_degree]

theorem lagrange_interpolation_eval_factorization (a c d : ι → k) (s : Finset ι) {x : k} (hx : ∀ t ∈ s, x ≠ a t) :
    (derivative_like_polynomial a c d s).eval x = (product_of_squares a s).eval x * partial_fraction_sum_j_invariant_torsion a c d s x := by
  have hD : ∀ t ∈ s,
      (product_of_squares a s).eval x = (∏ u ∈ s.erase t, (x - a u) ^ 2) * (x - a t) ^ 2 := by
    intro t ht
    simp only [product_of_squares, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [Finset.prod_erase_mul _ _ ht]
  simp only [derivative_like_polynomial, partial_fraction_sum_j_invariant_torsion, eval_add, eval_mul, eval_X, eval_finsetSum, eval_prod, eval_pow,
    eval_sub, eval_C]
  rw [mul_add, mul_comm (eval x (product_of_squares a s)) x, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hxt : x - a t ≠ 0 := sub_ne_zero.mpr (hx t ht)
  rw [hD t ht]
  field_simp

end valuation_height_bounds_4.entropy_structure
