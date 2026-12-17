module

public import Proofs.toeplitz_weighted_evaluation
public import Proofs.step_filtration_morphism
import Proofs.indicator_matrix_submodule

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

def approximation_step_frobenius_approximation_convergence (D : matrix_step_function_data_structure M k) (v : Fin k) (a : ℤ) : Submodule K M.W := submodule_of_sub ((D.z v).step a)

variable {D : matrix_step_function_data_structure M k} {b : Fin k → K}
theorem filtration_antitone_filtration_weighted_representation (v : Fin k) : Antitone (approximation_step_frobenius_approximation_convergence D v) := fun _ _ h => sub_unit_le_implies_mem ((D.z v).anti (Int.cast_le.2 h))
theorem filtration_vanishes_beyond_R (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : approximation_step_frobenius_approximation_convergence D v a = ⊥ := by
  have h : (D.z v).step a ≤ ⊥ := (D.int v).2.2 ▸ (D.z v).anti (by exact_mod_cast ha)
  exact bot_unique fun x hx => congrFun (show (fun _ : Unit => x) = 0 from h hx) ()

variable (hg : ∀ v, D.g v = one_point_to_matrix_matrix_step_filtration_foundations (b v : OnePoint K))
include hg
theorem b_is_injective : Function.Injective b := fun v w h => by_contra fun kernel_nonzero => by
  simpa [hg, one_point_to_matrix_matrix_step_filtration_foundations, h] using D.reduced_matrix_construction kernel_nonzero
theorem weight_decomposition_filtration_weighted_representation : D.polynomial_product_over_places = prod_linear_factors_filtration_weighted_representation b fun v => 2 * D.R v :=
  Finset.prod_congr rfl fun v _ => by simp [hg, matrix_row_to_poly, one_point_to_matrix_matrix_step_filtration_foundations, sub_eq_add_neg]
theorem membership_iff_all_components {e : ℕ} {x : Fin e → M.W} : x ∈ (D.step_infimum_submodule e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ approximation_step_frobenius_approximation_convergence D v (D.R v - (j : ℕ))) ∧ base_tag_true M.W (matrix_to_companion_matrix (one_point_to_matrix_matrix_step_filtration_foundations (b v : OnePoint K)) e) u = x := by
  rw [matrix_step_function_data_structure.step_infimum_submodule, ← Finset.inf_univ_eq_iInf, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_inf_mem_iff_submodule_lattice_operations_3]
  simp only [Finset.mem_univ, forall_const, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map, pi_sub_mem_iff, hg, approximation_step_frobenius_approximation_convergence, mem_constant_submodule_iff, Int.cast_sub, Int.cast_natCast]

theorem graded_piece_weight_bound {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.step_infimum_submodule e).1) {c : ℤ} (hc : c + e ≤ D.total_rank_sum + 1) :
    poly_degree_bound_structure b (approximation_step_frobenius_approximation_convergence D) c ((binomial_poly_def (prod_linear_factors_filtration_weighted_representation b D.R))⁻¹ • pair_shift K e x) := by
  refine ⟨fun v => ?_, fun s hs => scalar_mul_preserves_span_filtration_weighted_representation (inverse_unit_in_M (prod_linear_factors_eval_nonzero _ hs)) (has_eigenvalue_implies_in_eigenspace (vanishes_at_root s e x)),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (membership_iff_all_components hg).1 hx v
    obtain ⟨q, hq, e⟩ := prod_linear_factors_factor_at_root D.R (b_is_injective hg) v
    rw [eval_toeplitz_linear_factor, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert generator_in_filtration _ (inverse_unit_in_M hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', e, map_mul, map_pow, map_pow, eval_X_sub_C, neg_sub, zpow_sub₀ (ne_zero_filtration_weighted_representation _),
      zpow_natCast, zpow_natCast, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  · rw [finsupp_of_poly_eval, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine tensor_element_in_span (vanish_at_infty_of_degree_bound c (prod_linear_factors_ne_zero _ _) ?_) trivial
    rw [natDegree_X_pow, prod_linear_factors_nat_degree]
    have := j.2
    rw [matrix_step_function_data_structure.total_rank_sum] at hc
    omega

theorem graded_piece_in_generated {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.step_infimum_submodule e).1) {c : ℤ} (hc : c + e ≤ D.total_rank_sum + 1) :
    pair_shift K e x ∈ gen b (approximation_step_frobenius_approximation_convergence D) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (eval_ne_zero_of_ne_zero (prod_linear_factors_ne_zero b D.R)))).1
    (Submodule.subset_span (graded_piece_weight_bound hg hx hc))

theorem extension_in_generated {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.depth_height_bound e e').1) {c : ℤ}
    (hc : c + e ≤ D.total_rank_sum + 1) : pair_shift K e' x ∈ gen b (approximation_step_frobenius_approximation_convergence D) c := by
  have left_kernel_of_one_minus_eps : (D.depth_height_bound e e').1 ≤ ((gen b (approximation_step_frobenius_approximation_convergence D) c).restrictScalars K).comap (pair_shift K e') := by
    rw [matrix_step_function_data_structure.depth_height_bound, ← Finset.sup_univ_eq_iSup, matroid_structure_entropy_decomposition_determinant_2.Sub.finset_sup_sub_coe]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi : e + (X ^ (i : ℕ) : K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]; omega
    rw [Submodule.mem_comap, eval_toeplitz_poly_smul hi]
    exact Submodule.smul_mem (gen b (approximation_step_frobenius_approximation_convergence D) c) _ (graded_piece_in_generated hg hγ hc)
  exact left_kernel_of_one_minus_eps hx

theorem diagonal_in_generated {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.bounded_submodule_family e e).1) {c : ℤ} (hc : c + e ≤ D.total_rank_sum + 1) :
    pair_shift K e y ∈ gen b (approximation_step_frobenius_approximation_convergence D) c := by
  have h := extension_in_generated hg (c := c) (by omega) (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.1 hy) (by omega)
  rw [weight_decomposition_filtration_weighted_representation hg, eval_toeplitz_poly_smul (by simp [prod_linear_factors_nat_degree, matrix_step_function_data_structure.total_rank_sum, Finset.mul_sum])] at h
  exact (Submodule.smul_mem_iff _ (eval_ne_zero_of_ne_zero (prod_linear_factors_ne_zero _ _))).1 h

theorem coeff_mem_degree_bound {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ fiber_weighted_sum (b v) (approximation_step_frobenius_approximation_convergence D v))
    (h : ∑ j : Fin e, binomial_poly_def ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = binomial_poly_def (prod_linear_factors_filtration_weighted_representation b D.R) • w) (j : Fin e) :
    u j ∈ approximation_step_frobenius_approximation_convergence D v (D.R v - (j : ℕ)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, e⟩ := prod_linear_factors_factor_at_root D.R (b_is_injective hg) v
  have hr := dual_filtration_annihilation (filtration_antitone_filtration_weighted_representation v) ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine taylor_coeff_vanishing (c := b v) (fun j => φ (u j)) j
    (root_multiplicity_from_valuation (mul_mem (eval_C_mem_subalgebra_at_point (b v) q) hr) ?_)
  have hu : teichm_ller_lift (b v) ^ D.R v = teichm_ller_lift (b v) ^ ((j : ℕ) + 1) * teichm_ller_lift (b v) ^ ((D.R v : ℤ) - (j : ℕ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (ne_zero_filtration_weighted_representation _)]
    congr 1; push_cast; ring
  rw [← dual_lift_on_sum, h, map_smul, e, map_mul, map_pow, eval_X_sub_C, hu, smul_eq_mul]
  ring

variable [IsAlgClosed K]
theorem exists_preimage_under_degree {c : ℤ} {w} (hw : poly_degree_bound_structure b (approximation_step_frobenius_approximation_convergence D) c w) {e : ℕ} (he : (D.total_rank_sum : ℤ) < c + e) :
    ∃ x ∈ (D.step_infimum_submodule e).1, pair_shift K e x = binomial_poly_def (prod_linear_factors_filtration_weighted_representation b D.R) • w := by
  have hP := eval_ne_zero_of_ne_zero (prod_linear_factors_ne_zero b D.R)
  obtain ⟨e', y, hy⟩ := pi_T_nonzero_implies_sigma (w := binomial_poly_def (prod_linear_factors_filtration_weighted_representation b D.R) • w) fun s => by
    by_cases hs : ∀ v, s ≠ b v
    · exact scalar_mul_preserves_span_filtration_weighted_representation (eval_C_mem_subalgebra_at_point s _) (hw.off s hs)
    · obtain ⟨v, rfl⟩ : ∃ v, s = b v := by simpa using hs
      obtain ⟨q, -, e⟩ := prod_linear_factors_factor_at_root D.R (b_is_injective hg) v
      rw [e, mul_comm, map_mul, mul_smul, map_pow, eval_X_sub_C]
      exact scalar_mul_preserves_span_filtration_weighted_representation (eval_C_mem_subalgebra_at_point _ q) (bounded_filtration_in_eigenspace  (filtration_vanishes_beyond_R v) (hw.node v))
  obtain ⟨x, hx⟩ := extend_evaluation_vector y (prod_linear_factors_ne_zero b D.R) (c := c) (e := e) (by rwa [prod_linear_factors_nat_degree])
    (by rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty)
  refine ⟨x, (membership_iff_all_components hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hd : IsUnit (matrix_to_companion_matrix (one_point_to_matrix_matrix_step_filtration_foundations (b v : OnePoint K)) e).det :=
    (charpoly_det_nonzero (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero) e).isUnit
  have hu : base_tag_true M.W (matrix_to_companion_matrix (one_point_to_matrix_matrix_step_filtration_foundations (b v : OnePoint K)) e)
      (base_tag_true M.W (matrix_to_companion_matrix (one_point_to_matrix_matrix_step_filtration_foundations (b v : OnePoint K)) e)⁻¹ x) = x := by
    rw [matrix_apply_mul, Matrix.mul_nonsing_inv _ hd, mulVec_one_x]
  exact ⟨_, coeff_mem_degree_bound hg v (hw.node v) (by rw [← eval_toeplitz_linear_factor, hu, hx, hy]), hu⟩

theorem mem_step_from_gen {c : ℤ} {w} (hw : w ∈ gen b (approximation_step_frobenius_approximation_convergence D) c) {s : K} {x : M.W} (hx : approximation_at_point_probabilistic_independence_bounds s w x) :
    x ∈ submodule_of_sub ((D.mk_step_function_data.support_pair (s, 1)).step c) := by
  refine mem_fiber_set (D.make_bound_element (D.top_index c)) ((Submodule.span_le (p := clear _)).2 (fun w hw => ?_) hw) hx
  obtain ⟨y, hy, e⟩ := exists_preimage_under_degree hg hw (e := D.top_index c) (by rw [matrix_step_function_data_structure.top_index, Int.ceil_intCast]; omega)
  exact ⟨_, prod_linear_factors_ne_zero b D.R, _, y, D.single_lower_le_upper_bound le_rfl hy, e.symm⟩

theorem gen_from_step_converse {c : ℤ} {s : K} {x : M.W} (hx : x ∈ submodule_of_sub ((D.mk_step_function_data.support_pair (s, 1)).step c)) :
    ∃ w ∈ gen b (approximation_step_frobenius_approximation_convergence D) c, approximation_at_point_probabilistic_independence_bounds s w x := by
  rw [D.step_commutes_with_scaling_step_submodule_rank_defects, D.bound_element_eval_nonzero_point _ (by simp)] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun e ()) ▸ vanishes_at_root s _ y⟩
  rcases le_or_gt (c + D.top_index c) (D.total_rank_sum + 1) with hc | hc
  · exact diagonal_in_generated hg hy hc
  · have h₀ : D.top_index c = 0 := by rw [matrix_step_function_data_structure.top_index, Int.ceil_intCast] at hc ⊢; omega
    have : IsEmpty (Fin (D.top_index c)) := h₀ ▸ Fin.isEmpty
    simp [finsupp_of_poly_eval]

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
