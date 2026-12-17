module

public import Proofs.step_function_gap_sums
public import Proofs.submodule_rank_lattice

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {n : ℕ}

abbrev poly3 (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def valuation_eventually_max (l : Fin 3 → K) : poly3 K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def product_of_linear_forms_projective_line_submodule_rank (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : poly3 K := ∏ r, valuation_eventually_max (g r) ^ m r
def fin_to_finsupp_bounded_degree_polynomial_finiteness_3 (K : Type) [Field K] (m : Fin 3 → ℕ) : poly3 K := ∏ r, MvPolynomial.X r ^ m r
def coeff_matrix_projective_line_submodule_rank {ι : Type} (f : ι → poly3 K) (n : ℕ) : Matrix (grid_index_type n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem coeff_matrix_eq_coeff_matrix_of_products (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : matrix_to_mv_poly_matrix g n = coeff_matrix_projective_line_submodule_rank (fun m : grid_index_type n => product_of_linear_forms_projective_line_submodule_rank g m.1) n :=
  rfl

theorem fin3_sum_eq_n (m : grid_index_type n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem monomial_product_is_monomial_projective_line_submodule_rank (m : Fin 3 → ℕ) : fin_to_finsupp_bounded_degree_polynomial_finiteness_3 K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [fin_to_finsupp_bounded_degree_polynomial_finiteness_3]

theorem lifted_monomial_homogeneous (l : Fin 3 → K) : (valuation_eventually_max l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

theorem linear_form_pow_is_homogeneous (l : Fin 3 → K) (j : ℕ) : (valuation_eventually_max l ^ j).IsHomogeneous j := by
  simpa using (lifted_monomial_homogeneous l).pow j

theorem matrix_substituted_monomial_is_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : grid_index_type n) : (product_of_linear_forms_projective_line_submodule_rank g m.1).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => valuation_eventually_max (g r) ^ m.1 r) m.1
    fun r _ => linear_form_pow_is_homogeneous (g r) _
  rwa [(Finset.mem_piAntidiag.1 m.2).1] at h

theorem homogeneous_poly_monomial_expansion_projective_line_submodule_rank {F : poly3 K} (hF : F.IsHomogeneous n) :
    F = ∑ m : grid_index_type n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • fin_to_finsupp_bounded_degree_polynomial_finiteness_3 K m.1 := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, monomial_product_is_monomial_projective_line_submodule_rank, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_eq]
  by_cases hd : d.degree = n
  · have hm : (d : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ n := by
      simpa [Finsupp.degree_eq_sum] using hd
    rw [Finset.sum_eq_single (⟨d, hm⟩ : grid_index_type n)
      (fun m _ h => ite_eq_right fun e => h (by exact Subtype.ext e)) (by simp)]
    rw [ite_eq_left (by rfl), Finsupp.equivFunOnFinite_symm_coe]
  · rw [hF.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ?_).symm
    have := (Finset.mem_piAntidiag.1 m.2).1
    rw [e] at this
    simpa [Finsupp.degree_eq_sum] using this

theorem linear_map_eval_on_homogeneous_poly (T : poly3 K →ₗ[K] K) {F : poly3 K} (hF : F.IsHomogeneous n) :
    ∑ m : grid_index_type n, T (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [homogeneous_poly_monomial_expansion_projective_line_submodule_rank hF]
  simp [mul_comm]

theorem aeval_monomial_is_product {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 K m) = ∏ r, f r ^ m r := by
  simp [fin_to_finsupp_bounded_degree_polynomial_finiteness_3]

theorem aeval_linear_form_substitution (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => valuation_eventually_max (γ r)) (valuation_eventually_max l) = valuation_eventually_max (Matrix.vecMul l γ) := by
  simp only [valuation_eventually_max, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem coeff_mul_decomposition (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : matrix_to_mv_poly_matrix (g * γ) n = matrix_to_mv_poly_matrix γ n * matrix_to_mv_poly_matrix g n := by
  ext m m'
  have h := linear_map_eval_on_homogeneous_poly ((MvPolynomial.lcoeff K (Finsupp.equivFunOnFinite.symm m.1)) ∘ₗ
    (MvPolynomial.aeval fun r => valuation_eventually_max (γ r)).toLinearMap) (matrix_substituted_monomial_is_homogeneous g m')
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_monomial_is_product, MvPolynomial.lcoeff_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [product_of_linear_forms_projective_line_submodule_rank, map_prod, _root_.map_pow, aeval_linear_form_substitution]
  rfl

theorem identity_matrix_coeff_is_one (n : ℕ) : matrix_to_mv_poly_matrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : product_of_linear_forms_projective_line_submodule_rank (1 : Matrix (Fin 3) (Fin 3) K) m'.1 = fin_to_finsupp_bounded_degree_polynomial_finiteness_3 K m'.1 := by
    simp [product_of_linear_forms_projective_line_submodule_rank, fin_to_finsupp_bounded_degree_polynomial_finiteness_3, valuation_eventually_max, Matrix.one_apply, apply_ite MvPolynomial.C]
  rw [coeff_matrix_eq_coeff_matrix_of_products, coeff_matrix_projective_line_submodule_rank, this, monomial_product_is_monomial_projective_line_submodule_rank, MvPolynomial.coeff_monomial, Matrix.one_apply]
  exact if_congr ((Equiv.injective _).eq_iff.trans (Subtype.ext_iff.symm.trans eq_comm)) rfl rfl

theorem nonsingular_det_sub_is_bot {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    reindex_T (matrix_to_mv_poly_matrix g n) (⊥ : M.Sub (grid_index_type n)) = ⊥ :=
  sub_comap_bot_eq_bot (s := matrix_to_mv_poly_matrix g⁻¹ n) (by rw [← coeff_mul_decomposition, Matrix.mul_nonsing_inv g hg.isUnit, identity_matrix_coeff_is_one])

theorem sum_over_degree_n_index_set (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : grid_index_type n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun a ha => ⟨![a.2, a.1 - a.2, n - a.1], ?_⟩) (fun m _ => ?_) (by simp) (fun m _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_three, Finset.mem_univ, implies_true, and_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · have := fin3_sum_eq_n m
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · have := fin3_sum_eq_n m
    ext r
    fin_cases r <;> simp
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨d, j⟩ := a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sigma.mk.injEq, heq_eq_eq, and_true] at ha ⊢
    omega

theorem card_degree_n_monomials (n : ℕ) : (Fintype.card (grid_index_type n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  have h := sum_over_degree_n_index_set (fun _ => 1) n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_choose_two]
  push_cast
  rw [Finset.sum_add_distrib, sum_of_first_n_naturals]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem det_subspace_dim_bound {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R)
    (hn : 2 * R ≤ n + 1) :
    neg_log (⊤ : M.Sub (grid_index_type n)) - neg_log (sub_matrix_from_step g z R n) = (n + 1) * linear_function_of_x z R - quadratic_expression_probabilistic_independence_bounds z R := by
  have h := double_sum_step_gaps_formula hz hn
  rw [← sum_over_degree_n_index_set fun j => M.top_val - neg_log (z.step (R - j)), Finset.sum_sub_distrib] at h
  rw [sub_matrix_from_step, cocycle_rotation_degree_bounds.rank_map_eq_rank_of_ker_trivial (nonsingular_det_sub_is_bot hg n), rank_iSup_family, val_top_formula]
  simpa using h

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds
