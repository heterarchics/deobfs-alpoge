import Proofs.valuation_derivative_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

variable {K : Type} [Field K]

private theorem degree_bound_implies_for_constant {a : ℕ} {b : ℤ} {c : K[X]} (h : c ≠ 0 → (c.natDegree : ℤ) ≤ b) :
    weighted_degree_bound_root_height_bound_homogenization_3 a b (C c) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h0
  · subst h0
    simpa using h hi
  · exact absurd rfl hi

private theorem product_over_finset_root_height_bound_homogenization {a : ℕ} {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[X][X])
    (h : ∀ i ∈ s, weighted_degree_bound_root_height_bound_homogenization_3 a (b i) (f i)) : weighted_degree_bound_root_height_bound_homogenization_3 a (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_bound_implies_for_constant (a := a) (b := 0) (c := (1 : K[X])) fun _ => by simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (s.mem_insert_self j)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem left_mul_matrix_entry_coeff {G : K[X][X]} (hG : G.Monic) (u : K[X][X])
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) i j =
      ((u * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

private theorem charpoly_for_left_mul_matrix {a N n : ℕ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (h_poly_weight_bounded : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N) G) (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) :
    weighted_degree_bound_root_height_bound_homogenization_3 n (N * n : ℕ)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly := by
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) with hM
  have hentry : ∀ i j : Fin _, M i j ≠ 0 →
      ((M i j).natDegree : ℤ) + a * (i : ℕ) ≤ n + a * (j : ℕ) := by
    intro i j h
    rw [hM, left_mul_matrix_entry_coeff] at h ⊢
    have hX : weighted_degree_bound_root_height_bound_homogenization_3 a (a * (j : ℕ) : ℕ) ((X : K[X][X]) ^ (j : ℕ)) := by
      simpa using weighted_degree_bound_root_height_bound_homogenization_3.valuation_monomial_valuation_properties_3 (K := K) (a := a) 0 j
    simpa using ((weighted_degree_bound_root_height_bound_homogenization_3.valuation_mod_div hG hN h_poly_weight_bounded (hu.mul hX)).1 i h)
  have hchar : ∀ i j : Fin _,
      weighted_degree_bound_root_height_bound_homogenization_3 n (n + a * (j : ℕ) - a * (i : ℕ)) (M.charmatrix i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hX : weighted_degree_bound_root_height_bound_homogenization_3 n n (X : K[X][X]) := by
        simpa using weighted_degree_bound_root_height_bound_homogenization_3.valuation_monomial_valuation_properties_3 (K := K) (a := n) 0 1
      simpa using hX.sub_2 (degree_bound_implies_for_constant fun h => by linarith [hentry i i h])
    · simpa [hij] using (degree_bound_implies_for_constant fun h => by linarith [hentry i j h]).tag_negate
  have hsum : ∀ σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' hG).dim),
      ∑ j : Fin _, ((n : ℤ) + a * (j : ℕ) - a * (σ j : ℕ)) = (N * n : ℕ) := by
    intro σ
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ fun j => (a : ℤ) * (j : ℕ), add_sub_cancel_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hN, nsmul_eq_mul]
    push_cast
    ring
  change weighted_degree_bound_root_height_bound_homogenization_3 n _ M.charmatrix.det
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (weighted_degree_bound_root_height_bound_homogenization_3 n _) (fun _ _ => weighted_degree_bound_root_height_bound_homogenization_3.add) (weighted_degree_bound_root_height_bound_homogenization_3.zero_2 _) ?_
  intro σ _
  have H_product_rule := hsum σ ▸ product_over_finset_root_height_bound_homogenization _ _ _ fun j _ => hchar (σ j) j
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using H_product_rule
  · simpa [h] using H_product_rule.tag_negate

theorem charpoly_coeff_natDegree_bound {K : Type} [Field K] {a N n : ℕ} {G u : K[X][X]}
    (hG : G.Monic) (hN : G.natDegree = N) (h_poly_weight_bounded : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N : ℕ) G)
    (hu : weighted_degree_bound_root_height_bound_homogenization_3 a (n : ℕ) u) {i : ℕ} (hi : i ≤ N) :
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff
      (N - i)).natDegree ≤ i * n := by
  have h := charpoly_for_left_mul_matrix hG hN (by exact_mod_cast h_poly_weight_bounded) hu
  set P := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly
  by_cases h0 : P.coeff (N - i) = 0
  · simp [h0]
  · have e := h (N - i) h0
    push_cast [Nat.cast_sub hi] at e
    have key : ((P.coeff (N - i)).natDegree : ℤ) ≤ i * n := by linarith
    exact_mod_cast key

end multivariate_polynomial_homogeneous.heights_valuations_kahler
