import Proofs.eval_submodule_relations
import Proofs.homogeneous_poly_involution

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (x1_power_division)

section Shift

variable {K : Type} [Field K]

private def shifted_eval_two_var (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - X 0] h

private lemma shifted_eval_nonzero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) :
    shifted_eval_two_var h ≠ 0 := by
  have fiber_product_construction : (aeval ![X 0, X 0 + X 1]).comp (aeval ![X 0, X 1 - X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) :=
    algHom_ext fun j => by fin_cases j <;> simp
  intro e
  apply h0
  rw [← AlgHom.id_apply (R := K) h, ← fiber_product_construction, AlgHom.comp_apply]
  exact (congrArg _ e).trans (map_zero _)

private lemma shifted_eval_preserves_homogeneity {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) : (shifted_eval_two_var h).IsHomogeneous δ := by
  have hx (j : Fin 2) : (![X 0, X 1 - X 0] j : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [shifted_eval_two_var] using hh.aeval _ hx

end Shift

variable {K : Type} [Field K] {d r : ℕ}

private lemma shifted_eval_rename_identity (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename ![((bounded_height_framework.height_bound_monomial_system.index_type_convenience.a : bounded_height_framework.height_bound_monomial_system.index_type_convenience r), i), (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i)] (shifted_eval_two_var h) =
        substitute_two_var_witt_vector_polynomial_bounds_2 K d r h i := by
  have : (rename ![((bounded_height_framework.height_bound_monomial_system.index_type_convenience.a : bounded_height_framework.height_bound_monomial_system.index_type_convenience r), i), (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i)]).comp (aeval
      ![X 0, X 1 - X 0]) =
      aeval (R := K) ![X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, i), X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) - X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.a,
          i)] :=
    algHom_ext fun j => by fin_cases j <;> simp
  exact DFunLike.congr_fun this h

private def quadratic_form_def_witt_vector_polynomial_bounds_2 (i : Fin d) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) K :=
  X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.t, i) * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, i) + X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.s, i) * (X
      (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) - X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, i))

private lemma quadratic_form_homogeneous_witt_vector_polynomial_bounds_2 (i : Fin d) :
    (quadratic_form_def_witt_vector_polynomial_bounds_2 (K := K) (r := r) i).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    ((isHomogeneous_X K _).mul ((isHomogeneous_X K _).sub (isHomogeneous_X K _)))

private lemma bezout_decomposition_for_shifted_eval (h : MvPolynomial (Fin 2) K) (δ G : ℕ)
    (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) K, Q₁.IsHomogeneous (2 * G) ∧
      Q₂.IsHomogeneous (G + δ) ∧
      X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ^ δ * quadratic_form_def_witt_vector_polynomial_bounds_2 i ^ G =
        substitute_two_var_witt_vector_polynomial_bounds_2 K d r h i * Q₁ + X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ^ G * Q₂ := by
  have key (k : Fin (G + 1)) : ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧
      q₂.IsHomogeneous δ ∧
      X 1 ^ δ * (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k)) = shifted_eval_two_var h * q₁ + X 1 ^ G * q₂ := by
    have hF : (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
      convert (isHomogeneous_X_pow (0 : Fin 2) (k : ℕ)).mul
        (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k)) using 1
      have := k.is_lt
      omega
    simpa using x1_power_division (shifted_eval_nonzero h0) (shifted_eval_preserves_homogeneity hh) hF le_rfl
  choose q₁ q₂ h₁ h₂ e using key
  let f := ![((bounded_height_framework.height_bound_monomial_system.index_type_convenience.a : bounded_height_framework.height_bound_monomial_system.index_type_convenience r), i), (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i)]
  let w (k : Fin (G + 1)) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) K :=
    X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.t, i) ^ (k : ℕ) * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.s, i) ^ (G - k) * C (G.choose k : K)
  have hw (k : Fin (G + 1)) : (w k).IsHomogeneous G := by
    convert ((isHomogeneous_X_pow (R := K) (bounded_height_framework.height_bound_monomial_system.index_type_convenience.t, i) (k : ℕ)).mul
      (isHomogeneous_X_pow (bounded_height_framework.height_bound_monomial_system.index_type_convenience.s, i) (G - k))).mul (isHomogeneous_C _ (G.choose k :
          K)) using 1
    have := k.is_lt
    omega
  refine ⟨∑ k, w k * rename f (q₁ k), ∑ k, w k * rename f (q₂ k),
    IsHomogeneous.sum _ _ _ fun k _ => by
      simpa [two_mul] using (hw k).mul ((h₁ k).rename_isHomogeneous),
    IsHomogeneous.sum _ _ _ fun k _ => (hw k).mul ((h₂ k).rename_isHomogeneous), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, quadratic_form_def_witt_vector_polynomial_bounds_2, add_pow,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have eval2_hom_from_base := congrArg (rename f) (e k)
  simp only [map_mul, map_add, map_pow, map_sub, rename_X, shifted_eval_rename_identity, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] at eval2_hom_from_base
  simp only [w, mul_pow, map_natCast]
  linear_combination
    X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.t, i) ^ (k : ℕ) * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.s, i) ^ (G - k) * (G.choose k :
        MvPolynomial _ K) * eval2_hom_from_base

private lemma poly_4_decomposition (i : Fin d) :
    rename_relation_at_index_i K d r 4 i = X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) - (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, i) + X
        (bounded_height_framework.height_bound_monomial_system.index_type_convenience.b, i)) := by
  simp [rename_relation_at_index_i, bounded_height_framework.height_bound_monomial_system.rel]

private lemma poly_5_decomposition (i : Fin d) :
    rename_relation_at_index_i K d r 5 i =
      X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.m, i) - (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.s, i) * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.b, i) + X
          (bounded_height_framework.height_bound_monomial_system.index_type_convenience.t, i) * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, i)) := by
  simp [rename_relation_at_index_i, bounded_height_framework.height_bound_monomial_system.rel]

theorem degree_bounded_polynomial_identity (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧
      Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
      X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ^ δ * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.m, i) ^ G =
        substitute_two_var_witt_vector_polynomial_bounds_2 K d r h i * Q₁ + X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ^ G * Q₂ + rename_relation_at_index_i K d r 4 i * Q₃
            +
          rename_relation_at_index_i K d r 5 i * Q₄ := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := bezout_decomposition_for_shifted_eval (r := r) h δ G i h0 hh
  let D : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) K :=
    ∑ j ∈ Finset.range G, X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ^ δ * (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.m, i) ^ j *
        quadratic_form_def_witt_vector_polynomial_bounds_2 i ^ (G - 1 - j))
  have hD (j : ℕ) :
      (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ^ δ * (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.m, i) ^ j * quadratic_form_def_witt_vector_polynomial_bounds_2 (K := K)
          (r := r) i ^ (G - 1 - j))
        ).IsHomogeneous (δ + (j + 2 * (G - 1 - j))) :=
    (isHomogeneous_X_pow _ _).mul ((isHomogeneous_X_pow _ _).mul
      ((quadratic_form_homogeneous_witt_vector_polynomial_bounds_2 i).pow _))
  have total_deg_le_d : D.totalDegree ≤ 2 * G + δ := by
    refine totalDegree_finsetSum_le fun j hj => (hD j).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  refine ⟨Q₁, Q₂, -(X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.s, i) * D), D, hQ₁.totalDegree_le, hQ₂.totalDegree_le, ?_,
    total_deg_le_d.trans (by omega), ?_⟩
  · rw [totalDegree_neg, Finset.mul_sum]
    refine totalDegree_finsetSum_le fun j hj => ?_
    refine ((isHomogeneous_X K _).mul (hD j)).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  · have hg := geom_sum₂_mul (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.m, i) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d)
      K) (quadratic_form_def_witt_vector_polynomial_bounds_2 i) G
    rw [poly_4_decomposition, poly_5_decomposition]
    simp only [D, ← Finset.mul_sum]
    unfold quadratic_form_def_witt_vector_polynomial_bounds_2 at hsum hg ⊢
    linear_combination hsum - X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ^ δ * hg

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
