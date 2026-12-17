module
public import Proofs.step_function_sum_identities
public import Proofs.submodule_matrix_rank_properties

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {n : ℕ}

abbrev poly3 (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def linear_combination_of_evaluations (l : Fin 3 → K) : poly3 K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def product_of_linear_forms_projective_line_submodule_rank (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : poly3 K := ∏ r, linear_combination_of_evaluations (g r) ^ m r
def monomial_two_var (K : Type) [Field K] (m : Fin 3 → ℕ) : poly3 K := ∏ r, MvPolynomial.X r ^ m r
def coeff_matrix_projective_line_submodule_rank {ι : Type} (f : ι → poly3 K) (n : ℕ) : Matrix (spanning_communicator_condition n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem reindex_projective_line_submodule_rank (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : matrix_to_mv_poly_matrix g n = coeff_matrix_projective_line_submodule_rank (fun m : spanning_communicator_condition n => product_of_linear_forms_projective_line_submodule_rank g m.1) n := rfl

theorem fin3_sum_eq_n (m : spanning_communicator_condition n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem eval_monomial_eq (m : Fin 3 → ℕ) : monomial_two_var K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  simp [monomial_two_var, MvPolynomial.monomial_eq, Finsupp.prod_fintype]

theorem row_poly_is_homogeneous_degree_one (l : Fin 3 → K) : (linear_combination_of_evaluations l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X (l i) i

theorem linear_form_pow_homogeneous (l : Fin 3 → K) (j : ℕ) : (linear_combination_of_evaluations l ^ j).IsHomogeneous j := by simpa using (row_poly_is_homogeneous_degree_one l).pow j

theorem is_homogeneous_projective_line_submodule_rank (g : Matrix (Fin 3) (Fin 3) K) (m : spanning_communicator_condition n) : (product_of_linear_forms_projective_line_submodule_rank g m.1).IsHomogeneous n := by
  simpa [product_of_linear_forms_projective_line_submodule_rank, Fin.sum_univ_three, fin3_sum_eq_n m] using
    MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun r => m.1 r) fun r _ => linear_form_pow_homogeneous (g r) (m.1 r)

private def finsupp_to_pi_antidiag (d : Fin 3 →₀ ℕ) (hd : d.degree = n) : spanning_communicator_condition n :=
  ⟨fun i => d i, Finset.mem_piAntidiag.2 ⟨by rw [← hd, Finsupp.degree_eq_sum], fun _ _ => Finset.mem_univ _⟩⟩

theorem homogeneous_decomposition_projective_line_submodule_rank {F : poly3 K} (hF : F.IsHomogeneous n) :
    F = ∑ m : spanning_communicator_condition n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • monomial_two_var K m.1 := by
  ext d
  simp only [eval_monomial_eq, MvPolynomial.smul_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = n
  · rw [Fintype.sum_eq_single (finsupp_to_pi_antidiag d hd) fun m hm =>
      ite_eq_right fun h => hm (Subtype.ext (funext fun i => by simp [finsupp_to_pi_antidiag, ← h]))]
    simp [finsupp_to_pi_antidiag]
  · rw [hF.coeff_eq_zero hd, eq_comm]
    refine Finset.sum_eq_zero fun m _ => ite_eq_right ?_
    rintro rfl
    exact hd (by simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.1 m.2).1)

theorem linear_map_on_homogeneous (T : poly3 K →ₗ[K] K) {F : poly3 K} (hF : F.IsHomogeneous n) :
    ∑ m : spanning_communicator_condition n, T (monomial_two_var K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [homogeneous_decomposition_projective_line_submodule_rank hF]
  simp [map_sum, mul_comm]

theorem aeval_monomial_2 {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (monomial_two_var K m) = ∏ r, f r ^ m r := by simp [monomial_two_var, map_prod, _root_.map_pow]

theorem aeval_linear_form_vec_mul (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => linear_combination_of_evaluations (γ r)) (linear_combination_of_evaluations l) = linear_combination_of_evaluations (Matrix.vecMul l γ) := by
  simp [linear_combination_of_evaluations, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem aeval_mul_2 (g γ : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) :
    MvPolynomial.aeval (fun r => linear_combination_of_evaluations (γ r)) (product_of_linear_forms_projective_line_submodule_rank g a) = product_of_linear_forms_projective_line_submodule_rank (g * γ) a := by
  simp only [product_of_linear_forms_projective_line_submodule_rank, map_prod, _root_.map_pow, aeval_linear_form_vec_mul]; rfl

theorem matrix_poly_mul_composition (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : matrix_to_mv_poly_matrix (g * γ) n = matrix_to_mv_poly_matrix γ n * matrix_to_mv_poly_matrix g n := by
  ext m m'
  rw [Matrix.mul_apply, reindex_projective_line_submodule_rank, coeff_matrix_projective_line_submodule_rank, ← aeval_mul_2, homogeneous_decomposition_projective_line_submodule_rank (is_homogeneous_projective_line_submodule_rank g m'),
    map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, aeval_monomial_2, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  rfl

theorem matrix_poly_of_identity_eq_one (n : ℕ) : matrix_to_mv_poly_matrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  rw [reindex_projective_line_submodule_rank, coeff_matrix_projective_line_submodule_rank, show product_of_linear_forms_projective_line_submodule_rank 1 m'.1 = monomial_two_var K m'.1 by simp [product_of_linear_forms_projective_line_submodule_rank, monomial_two_var, linear_combination_of_evaluations, Matrix.one_apply],
    eval_monomial_eq, MvPolynomial.coeff_monomial, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, eq_comm]

theorem invertible_matrix_action_trivial {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    preimage_2 (matrix_to_mv_poly_matrix g n) (⊥ : M.Sub (spanning_communicator_condition n)) = ⊥ := by
  refine le_antisymm (fun y hy => ?_) bot_le
  have h : multiplicative_action_instance M.W (matrix_to_mv_poly_matrix g⁻¹ n) (multiplicative_action_instance M.W (matrix_to_mv_poly_matrix g n) y) = y := by
    rw [witt_matrix_action_mul, ← matrix_poly_mul_composition, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrix_poly_of_identity_eq_one, group_action_identity_group_action_lie_algebra_3]; rfl
  simpa [show multiplicative_action_instance M.W (matrix_to_mv_poly_matrix g n) y = 0 from hy] using h.symm

theorem sum_pi_antidiag_first_coord (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : spanning_communicator_condition n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun x hx => ⟨![x.2, x.1 - x.2, n - x.1], Finset.mem_piAntidiag.2 ⟨?_, fun _ _ => Finset.mem_univ _⟩⟩)
    (fun m _ => ?_) (fun _ _ => Finset.mem_univ _) (fun m _ => ?_) (fun x hx => ?_) fun _ _ => rfl
  · simp [Fin.sum_univ_three] at hx ⊢
    omega
  · have := fin3_sum_eq_n m
    simp
    omega
  · have := fin3_sum_eq_n m
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k <;> simp <;> omega
  · simp at hx ⊢
    congr 1
    omega

theorem card_pi_antidiag (n : ℕ) : (Fintype.card (spanning_communicator_condition n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  simpa [← Nat.sum_range_add_choose] using sum_pi_antidiag_first_coord (fun _ => (1 : ℝ)) n

theorem det_nonzero_subspace_dim_identity {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R)
    (hn : 2 * R ≤ n + 1) :
    theta_log_map (⊤ : M.Sub (spanning_communicator_condition n)) - theta_log_map (sub_matrix_from_step g z R n) = (n + 1) * linear_function_of_x z R - product_sum_exchange z R := by
  rw [show sub_matrix_from_step g z R n = (singletons_iInf fun m : spanning_communicator_condition n => z.step (R - m.1 0)).map (matrix_to_mv_poly_matrix g n) from rfl,
    cocycle_rotation_degree_bounds.rank_map_of_ker_trivial (invertible_matrix_action_trivial hg n), card_pi_unit_eq_sum, rank_top_formula, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
    sum_pi_antidiag_first_coord (fun j => M.lift_sum_formula - theta_log_map (z.step (R - j))) n]
  exact_mod_cast double_sum_step_identity hz (q := n + 1) hn

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds
