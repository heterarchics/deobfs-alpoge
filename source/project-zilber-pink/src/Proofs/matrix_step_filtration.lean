module
public import Proofs.basis_function_increment

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

section multilinear_decomposition_property
variable {u : Matrix (Fin 2) (Fin 2) K}

private def corner_pair (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (matrix_row_to_poly u 0 ^ (j : ℕ) * matrix_row_to_poly u 1 ^ (e - 1 - j)).coeff i

private theorem coeff_product_upper_triangular (hu : u 0 1 = 0) (i j n : ℕ) : (matrix_row_to_poly u 0 ^ j * matrix_row_to_poly u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (matrix_row_to_poly u 1 ^ n).coeff (i - j) else 0 := by
  rw [show matrix_row_to_poly u 0 ^ j = C (u 0 0 ^ j) * X ^ j by simp [matrix_row_to_poly, hu, mul_pow], mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem trunc_commutes (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * left_J_negation u e = corner_pair u q e * trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc, boole_mul, mul_boole]
  rw [Finset.sum_eq_single ⟨i, i.2.trans_le h⟩ (by grind) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (by grind) (by simp)]
    simp [left_J_negation, corner_pair]
  · rw [Finset.sum_eq_zero (by grind)]
    simp only [left_J_negation, coeff_product_upper_triangular hu, ite_eq_right_iff]
    omega

private theorem det_nonzero_matrix_step_filtration_foundations (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (corner_pair u q e).det ≠ 0 := by
  obtain ⟨h_val_bound_10, hd_one_one⟩ : u 0 0 ≠ 0 ∧ u 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, hu] using hd
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    simp [corner_pair, coeff_product_upper_triangular hu, coeff_zero_eq_eval_zero]
    simp [matrix_row_to_poly, h_val_bound_10, hd_one_one]
  · intro i j hij
    simp only [corner_pair, coeff_product_upper_triangular hu, ite_eq_right_iff]
    exact fun h' => absurd h' (not_le.2 hij)

private theorem map_submodule_le (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (singletons_iInf fun i : Fin q => X i).map (corner_pair u q e) ≤ singletons_iInf fun i : Fin q => X i := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [pi_mem_iff_forall] at hx ⊢
  intro i
  simp only [mulVec_apply_x, ← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : (k : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hk (hx k))
  · simp [corner_pair, coeff_product_upper_triangular hu, hk]
    exact Submodule.zero_mem _

private theorem height_decreases_under_upper_triangular_mult (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.bounded_function_def (u * g) q X ≤ 𝔟.bounded_function_def g q X := by
  classical
  have h_valuation_bounds : (u * g).det ≠ 0 := by simp [hd, hg]
  set D : M.Sub (Fin q) := singletons_iInf fun i : Fin q => X i
  set A : ℕ → M.Sub (Fin q) := fun e => ((𝔟.b e).preimage_2 (left_J_negation (u * g) e)).map (trunc K q e)
  have hA : Monotone A := 𝔟.monotone_truncation_map h_valuation_bounds q
  set F : ℕ → M.Sub (Fin q) := fun e => D ⊓ A e
  have hF : Monotone F := fun a b h => inf_le_inf_left D (hA h)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ e, finite_strict_complete_distance.theta_log_map (F e) ≤ 𝔟.bounded_function_def g q X := fun e => by
    refine (finite_strict_complete_distance.val_strictMono_x.monotone (hF (Nat.le_add_right e q))).trans ?_
    rw [← finite_strict_complete_distance.rank_map_of_ker_trivial (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_bot_preimage_eq_bot (Matrix.nonsing_inv_mul _ (det_nonzero_matrix_step_filtration_foundations hu hd q (e + q)).isUnit))]
    refine finite_strict_complete_distance.val_strictMono_x.monotone ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_le _ _ _).trans ?_)
    refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans (map_submodule_le hu q _ hX))
    simp only [A, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, mul_anti, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
    rw [← trunc_commutes hu (Nat.le_add_left q e), ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_preimage_map_le _ _)).trans (le_iSup_of_le (e + q) le_rfl)
  obtain ⟨b, hb, hlim⟩ := finite_strict_complete_distance.rank_monotone_limit_exists F hF ⟨_, Set.forall_mem_range.2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩
  rw [integral_element_structure.bounded_function_def, inf_comm]
  erw [valued_complete_lattice.inf_distrib_iSup_directed hA.directed_le D]
  exact (finite_strict_complete_distance.val_strictMono_x.monotone (iSup_le hb)).trans (le_of_tendsto' hlim homogeneous_poly_eval_bound_galois_valuation_analytic_structure)

private theorem height_ineq_column_scaling (𝔟 : integral_element_structure M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.bounded_function_def g' q X ≤ 𝔟.bounded_function_def g q X := by
  have hgu : IsUnit g.det := hg.isUnit
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    simp only [Matrix.mul_apply, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv g hgu]; simp
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hgu] using height_decreases_under_upper_triangular_mult 𝔟 hg hu (by simp [hg, hg']) q hX

theorem integral_element_structure.height_eq_column_scaling (𝔟 : integral_element_structure M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.bounded_function_def g' q X = 𝔟.bounded_function_def g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1] at hg'
  refine le_antisymm (height_ineq_column_scaling 𝔟 hg hg' h q hX) (height_ineq_column_scaling 𝔟 hg' hg (a := a⁻¹) ?_ q hX)
  simp [h, smul_smul, ha]
end multilinear_decomposition_property

theorem hom_commutes_with_sup {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (singletons_iInf A) = singletons_iInf (M := N) fun j => φ.app Unit (A j) := by
  simp only [singletons_iInf, ← Finset.inf_univ_eq_iInf, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_finset_inf_hom_submodule_lattice_action_3]
  congr 1; funext j; exact φ.reindex_t_app _ _

theorem integral_element_structure.hom_preserves_matrix_operation (𝔟 : integral_element_structure M) {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).bounded_function_def g q (fun i => φ.app Unit (X i)) = 𝔟.bounded_function_def g q X := by
  simp only [integral_element_structure.bounded_function_def, integral_element_structure.hom_app_fin 𝔟 φ hφ, ← hom_commutes_with_sup φ fun i : Fin q => X i, ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3]
  exact measurable_card_app_eq φ hφ _ _

private theorem linear_index_bound {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m := by
  nlinarith [j.2, r.2]

private theorem pull_mem_iff {p m : ℕ} (a : compatible_family_truncated_gauge_approximation M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, linear_index_bound j r⟩) ∈ (a m).1 := by
  simp only [compatible_family_truncated_gauge_approximation.pull, finite_strict_complete_distance.mem_iInf_submodule_iff_matroid_filtration_valuation, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x]
  refine forall_congr' fun r => ?_
  have hn : (p * m + p - 1 - r) / p = m := by
    exact Nat.div_eq_of_lt_le (by grind) (by grind)
  have hact : multiplicative_action_instance M.W (one_point_case_split_teichmuller_lift_aggregation K p r (p * m)) x =
      (fun j : Fin m => x ⟨p * j + r, linear_index_bound j r⟩) ∘ Fin.cast hn := by
    funext j
    rw [mulVec_apply_x, Finset.sum_eq_single ⟨p * (Fin.cast hn j) + r, linear_index_bound _ r⟩]
    · simp [one_point_case_split_teichmuller_lift_aggregation]
    · intro i _ hi
      simp only [one_point_case_split_teichmuller_lift_aggregation, ite_smul, one_smul, zero_smul, ite_eq_right_iff]
      grind
    · simp
  rw [hact]
  clear hact
  generalize (p * m + p - 1 - r) / p = n at hn ⊢
  subst hn
  rfl

theorem integral_element_structure.pull_matrix_decomposition (𝔟 : integral_element_structure M) (Λ : chain_threshold_structure K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).bounded_function_def (one_point_matrix_matrix_step_filtration_foundations s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.bounded_function_def (one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  set q := Λ.q
  set J := 𝔟.cons_vector (one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s))
  let e : Fin m × Fin q ≃ Fin (q * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m q))
  have he : ∀ y : Fin m × Fin q, ((e y : Fin (q * m)) : ℕ) = q * y.1 + y.2 := fun y => by
    simp [e, finProdFinEquiv_apply_val, add_comm]
  have hS : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (ite_choice K e.symm) (compatible_family_truncated_gauge_approximation.pull q J (q * m) ⊓ singletons_iInf fun i : Fin (q * m) => X i) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun r : Fin q => J m ⊓ singletons_iInf fun j : Fin m => X (q * j + r) := by
    ext y
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup, pull_mem_iff, pi_mem_iff_forall,
      Function.comp_apply]
    have hy : ∀ (j : Fin m) (r : Fin q) (h), y (e.symm ⟨q * j + r, h⟩) = y (j, r) := fun j r h => by
      congr 1; rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [he])
    simp only [hy]
    rw [forall_and, ← e.forall_congr_right]
    simp [he, forall_comm (α := Fin m)]
  simp only [integral_element_structure.bounded_function_def, integral_element_structure.pull_factors_through]
  rw [← finite_strict_complete_distance.rank_eq_of_equiv_reindex e.symm, hS, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank]

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
