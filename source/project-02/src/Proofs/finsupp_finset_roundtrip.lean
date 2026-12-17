import Proofs.minkowski_lattice_construction

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.finsupp_finset_subset_polynomials
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev fst_of_fin_prod (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def count_to_fin_succ (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (fst_of_fin_prod j) 1

def finset_of_finsupp (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem finsupp_count_at_index (J : Finset (Fin (r * k))) (i : Fin r) :
    count_to_fin_succ J i = (J.filter fun j => fst_of_fin_prod j = i).card := by
  simp [count_to_fin_succ, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem finsupp_degree_equals_card (J : Finset (Fin (r * k))) : (count_to_fin_succ J).degree = J.card := by
  simp [count_to_fin_succ, map_sum]

theorem finsupp_prod_equals_finset_prod {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (count_to_fin_succ J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (fst_of_fin_prod j) := by
  rw [count_to_fin_succ, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem roundtrip_finsupp_finset {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    count_to_fin_succ (finset_of_finsupp (k := k) μ) = μ := by
  ext i
  rw [finsupp_count_at_index]
  have : ((finset_of_finsupp (k := k) μ).filter fun j => fst_of_fin_prod j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [finset_of_finsupp, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

section combinatorial_structure_probabilistic_independence_bounds_2
variable {F : Type} [Field F]

def renamed_derivative (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * subset_product_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def poly_from_subset_coefficients (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (count_to_fin_succ J) (c J)

theorem eval_monomial_subset_expansion (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    polynomial_evaluation_shift s (monomial (count_to_fin_succ J) a) =
      ∑ I ∈ J.powerset, monomial (count_to_fin_succ I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (fst_of_fin_prod j)) := by
  rw [polynomial_evaluation_shift, aeval_monomial, finsupp_prod_equals_finset_prod]
  have bound_add_diophantine_approximation_bounds_7 : ∀ j : Fin (r * k),
      (C (s (fst_of_fin_prod j)) + X (fst_of_fin_prod j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (fst_of_fin_prod j) + C (s (fst_of_fin_prod j)) := fun _ => add_comm _ _
  simp only [bound_add_diophantine_approximation_bounds_7]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (fst_of_fin_prod j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (count_to_fin_succ I) 1 := by
    rw [count_to_fin_succ, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem eval_poly_from_subset_coefficients (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    polynomial_evaluation_shift s (poly_from_subset_coefficients c) = ∑ I, monomial (count_to_fin_succ I) (renamed_derivative s c I) := by
  have h1 : polynomial_evaluation_shift s (poly_from_subset_coefficients c) = ∑ J, polynomial_evaluation_shift s (monomial (count_to_fin_succ J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [eval_monomial_subset_expansion, renamed_derivative, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have house_pow_le_pow_house : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [house_pow_le_pow_house, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold subset_product_2
  split_ifs
  · rfl
  · simp

theorem as_multivariate_aeval (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    gen_element_of_index_schanuel_main_existence (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (poly_from_subset_coefficients c) := by
  rw [gen_element_of_index_schanuel_main_existence, poly_from_subset_coefficients, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, finsupp_prod_equals_finset_prod, subset_product_2, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

end combinatorial_structure_probabilistic_independence_bounds_2

end bounded_height_framework.algebraic_number_theory_minkowski.finsupp_finset_subset_polynomials
