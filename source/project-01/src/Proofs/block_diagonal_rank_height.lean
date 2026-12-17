module

public import Proofs.submodule_height_bounds
public import Proofs.truncated_binomial_matrix
public import Proofs.prime_factor_eisenstein
import Proofs.subobject_product_swap
import Proofs.submodule_reindex_membership
import Proofs.block_diagonal_submodule

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {A : adelic_structure} (d : entropy_structure A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
  [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem rank_block_diagonal (t : J → Matrix κ ι ℤ) :
    matrix_map_int_to_ring ℚ (blockDiagonal t) = blockDiagonal fun j => matrix_map_int_to_ring ℚ (t j) := blockDiagonal_map t _ Int.cast_zero

theorem smith_normal_form_block_diagonal_integer {S : J → A.M.Sub ι} (hS : ∀ j, A.sub_module_closure_inductive (S j)) (t : J → Matrix κ ι ℤ) :
    d.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S) (blockDiagonal t) = ∑ j, d.atom_2 (S j) (t j) := by
  have h_zero_locus_prop : mapped_sub (blockDiagonal t) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => mapped_sub (t j) (S j) := by
    rw [mapped_sub, rank_block_diagonal, span_map_blockDiagonal]
  have existence_of_differentiable_determinant_function : psi_bot_comap (blockDiagonal t) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => psi_bot_comap (t j) (S j) := by
    rw [psi_bot_comap, rank_block_diagonal, ← submodule_iinf_bot, comap_blockDiagonal, ← submodule_iinf_inf_distrib]
  have local_relative_measure : ∀ ℓ, A.local_relative_measure ℓ (blockDiagonal t) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S) = ∑ j, A.local_relative_measure ℓ (t j) (S j) := fun ℓ => by
    rw [adelic_structure.local_relative_measure, show matroid_structure_entropy_decomposition_determinant_2.Sub.map _ _ = _ from h_zero_locus_prop, lattice_map_prod, lattice_map_prod, span_map_blockDiagonal, distance_structure_entropy_decomposition_determinant.rel_pi_sum_decomposition]
    exact ENNReal.toReal_sum fun j _ => bilinear_pairing_finite ℓ (d.summable _ _ (hS j))
  have tau : A.moment_matrix (blockDiagonal t) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S) = ∑ j, A.moment_matrix (t j) (S j) := by
    simp only [adelic_structure.moment_matrix, local_relative_measure, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun j _ => summable_log_adic_invariant (d.summable _ _ (hS j))
  rw [entropy_structure.atom_2, h_zero_locus_prop, existence_of_differentiable_determinant_function, tau, d.degree_subprod_eq_sum hS, d.degree_subprod_eq_sum fun j => vanishing_integer_map _ (hS j),
    d.degree_subprod_eq_sum fun j => vanishing_map_forward _ (hS j)]
  simp only [entropy_structure.atom_2, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem smith_normal_form_block_diagonal_rational {S : J → A.M.Sub ι} (hS : ∀ j, A.sub_module_closure_inductive (S j)) (t : J → Matrix κ ι ℚ) :
    d.entropy_adjusted_by_matrix (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S) (blockDiagonal t) = ∑ j, d.entropy_adjusted_by_matrix (S j) (t j) := by
  let N : ℤ := product_of_denominators_entropy_decomposition_determinant (blockDiagonal t)
  have hN₀ : N ≠ 0 := Int.natCast_ne_zero.2 (denom_positive _).ne'
  let t' : J → Matrix κ ι ℤ := fun j => of fun k i => clear_denominators_matrix (blockDiagonal t) (k, j) (i, j)
  have cast : ∀ j, matrix_map_int_to_ring ℚ (t' j) = (N : ℚ) • t j := fun j => by
    ext k i
    simpa [N, t'] using congrFun (congrFun (scale_by_denominator (blockDiagonal t)) (k, j)) (i, j)
  rw [d.degree_scaling_log_correction (vanishing_finite_family hS) hN₀ (t' := blockDiagonal t')
    (by rw [rank_block_diagonal, ← blockDiagonal_smul]; exact congrArg _ (funext cast)), smith_normal_form_block_diagonal_integer d hS,
    span_map_blockDiagonal, finite_strict_complete_distance.entropy_pi_eq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (d.degree_scaling_log_correction (hS j) hN₀ (cast j)).symm

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem single_column_height_bound (h₀ : A.sub_module_closure_inductive S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit} (hU : A.sub_module_closure_inductive U)
    {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : matrix_bounded_by_entropy_decomposition_determinant t (q / c : ℚ)) :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - finite_strict_complete_distance.r_log_bound U) * Real.log c + finite_strict_complete_distance.r_log_bound U * Real.log q +
      d.entropy_adjusted_by_matrix S₀ t - d.entropy_with_trivial_index S₀ t U + 3 * entropy_bound_m (2 * Fintype.card ι + 1) := by
  have e : fromCols (c • t) (q • (1 : Matrix Unit Unit ℚ)) = c • fromCols t ((q / c) • 1) := by
    ext k (i | i) <;> simp [mul_div_cancel₀ _ hc.ne']
  have top : (sub_equiv_congr S₀ U).map (fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ))) = ⊤ := by
    rw [sub_map_fromCols, ht, top_sup_eq]
  have h := (abs_le.1 (d.distance_bound_with_log_correction h₀ ht hU (div_pos hq hc) hn)).2
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.2 hq).ne' hc'.ne'] at h
  rw [e, d.degree_rational_scaling (vanishing_product h₀ hU) _ hc.ne', top, show finite_strict_complete_distance.r_log_bound (⊤ : A.M.Sub Unit) = 1 from A.mass,
    abs_of_pos hc']
  linarith

theorem multi_column_height_bound {Γ : A.M.Sub ι'} (hΓ : A.sub_module_closure_inductive Γ) (h₀ : A.sub_module_closure_inductive S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    {U : J → A.M.Sub Unit} (hU : ∀ j, A.sub_module_closure_inductive (U j)) {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ}
    (hc : ∀ j, c j ≠ 0) (hg : ∀ j, matrix_bounded_by_entropy_decomposition_determinant (g j) 1) (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((sub_equiv_congr Γ (matrix_step_filtration_foundations.singletons_iInf U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.entropy_adjusted_by_matrix (sub_equiv_congr Γ (matrix_step_filtration_foundations.singletons_iInf U)) (fromCols r (q • 1)) ≤ ∑ j, d.entropy_adjusted_by_matrix (sub_equiv_congr S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * entropy_bound_m ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  have hS := vanishing_product hΓ (vanishing_pi_subunit hU)
  let B : J → Matrix (ι ⊕ Unit) (ι' ⊕ J) ℚ := fun j => fromBlocks (g j) 0 0 (indicator_matrix_entropy_decomposition_determinant_2 ℚ fun _ => j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := of fun p => B p.2 p.1
  let T : J → Matrix Unit (ι ⊕ Unit) ℚ := fun j => fromCols (c j • t) (q • 1)
  have row_at_label : blockDiagonal T * G = indicator_matrix_entropy_decomposition_determinant_2 ℚ (Prod.snd : Unit × J → J) * fromCols r (q • 1) := by
    ext ⟨k, j⟩ i
    have : (blockDiagonal T * G) (k, j) i = (T j * B j) k i := by
      simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, G]
    rw [this, indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2, fromCols_mul_fromBlocks]
    cases i <;> simp [hr, indicator_matrix_entropy_decomposition_determinant_2, one_apply, eq_comm]
  have norm : matrix_bounded_by_entropy_decomposition_determinant G 1 := fun p => entropy_matrix_height_bounds.fromBlocks_height_bound (hg p.2) entropy_matrix_height_bounds.zero_matrix_height_bound entropy_matrix_height_bounds.zero_matrix_height_bound
    (fun k i => by rw [indicator_matrix_entropy_decomposition_determinant_2]; split_ifs <;> simp) p.1
  have le : (sub_equiv_congr Γ (matrix_step_filtration_foundations.singletons_iInf U)).map G ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => sub_equiv_congr S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_sub_iSup.2 fun j => ?_
    change H_det_one A.M.W (B j) x ∈ _
    rw [matrix_toLin_fromBlocks, mulVec_zero_2, mulVec_zero_2, add_zero, zero_add, indicator_matrix_vec_mul]
    exact ⟨map_commutes_homogeneous_component_linear_forms_and_integrality_conditions j ⟨_, hx.1, rfl⟩, entropy_matrix_height_bounds.pi_sub_mem_iff.1 hx.2 j⟩
  have top' : (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => sub_equiv_congr S₀ (U j)).map (blockDiagonal T) = ⊤ := by
    rw [span_map_blockDiagonal, ← submodule_iinf_top]
    congr 1
    funext j
    rw [sub_map_fromCols, submodule_map_smul_matrix_eq (hc j).isUnit, ht, top_sup_eq]
  have snd : Function.Injective (Prod.snd : Unit × J → J) := Prod.snd_injective
  have mon := d.product_powers (vanishing_finite_family fun j => vanishing_product h₀ (hU j)) hS (t := blockDiagonal T) (t' := blockDiagonal T * G)
    one_pos norm le (by rw [sub_self, sub_comap_zero]; exact le_top)
    (by rw [top', row_at_label, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, top, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_eq_top (indicator_matrix_injective_left_inverse snd)])
  have perm := d.d_invariant_under_equiv (Equiv.refl _) (Equiv.uniqueProd J Unit).symm hS (fromCols r (q • 1))
  rw [analytic_chart_data_structure.equiv_refl_map] at perm
  rw [smith_normal_form_block_diagonal_rational d fun j => vanishing_product h₀ (hU j), row_at_label, indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2, Real.log_one, mul_zero, add_zero, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at mon
  exact perm.ge.trans mon

omit [DecidableEq J] in
theorem unique_threshold_index (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, matrix_bounded_by_entropy_decomposition_determinant t (q / c j : ℚ) := by
  obtain ⟨q, hq⟩ := Finite.exists_le fun p : J × ι => |t () p.2| * c p.1
  refine ⟨max q 1, lt_max_of_lt_right one_pos, fun j k i => ?_⟩
  rw [← Rat.cast_abs, Rat.cast_le, le_div_iff₀ (hc j)]
  exact le_max_of_le_left (hq (j, i))

end eisenstein_lattice_construction
end entropy_decomposition_determinant
