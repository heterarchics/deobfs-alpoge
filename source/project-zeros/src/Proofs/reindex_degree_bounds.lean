module

public import Proofs.node_poly_submodule_lift
public import Proofs.shear_matrix_node_polynomials
public import Proofs.unipotent_matrix_action
public import Proofs.taylor_node_polynomial
public import Proofs.matrix_surjectivity_support
public import Proofs.degree_height_inequality
public import Proofs.field_extension_coefficients
public import Proofs.additive_combinatorics_sieve_8
public import Proofs.submodule_shift_polynomial
public import Proofs.submodule_coloring_predicate
public import Proofs.entropy_degree_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace pullback_submodule_and_distance_bounds

open spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.polynomial_coefficient_matrix_and_unipotent

variable {k : ℕ}

def fin_product_equiv_pullback_submodule_and_distance_bounds (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R).trans Fin.revPerm

theorem fin_product_equiv_val {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((fin_product_equiv_pullback_submodule_and_distance_bounds R p : Fin (2 * R * k)) : ℕ) = 2 * R * k - 1 - (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R p : ℕ) := by
  simp [fin_product_equiv_pullback_submodule_and_distance_bounds, Fin.val_rev]
  omega

theorem reindex_equiv_apply {W : Type*} [AddCommGroup W] [Module ℚ W] {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → W) (j : κ) : base_tag_true W (equivalence_permutation_matrix ℚ e) x j = x (e.symm j) := by
  rw [entropy_decomposition_determinant.mulVec_apply_x, Finset.sum_eq_single (e.symm j)]
  · simp [equivalence_permutation_matrix]
  · intro i _ hi
    have : e i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [equivalence_permutation_matrix, this]
  · simp

theorem reindex_last_apply {W : Type*} [AddCommGroup W] [Module ℚ W] (d : ℕ) (y : Fin (d + 1) → W) (u : Unit) :
    base_tag_true W (row_vector_from_pair ((1 : ℚ), 0) (d + 1)) y u = y (Fin.last d) := by
  rw [entropy_decomposition_determinant.mulVec_apply_x, Finset.sum_eq_single (Fin.last d)]
  · simp [row_vector_from_pair]
  · intro i _ hi
    have hi' : (i : ℕ) < d := Fin.val_lt_last hi
    simp [row_vector_from_pair]
    left
    omega
  · simp

theorem reindex_vanishes_beyond_degree {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R p : ℕ) → x p = 0) (m : Fin (2 * R * k))
    (hm : d < (m : ℕ)) : base_tag_true W (matrix_map_int_to_ring ℚ (polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R)) x m = 0 := by
  rw [entropy_decomposition_determinant.mulVec_apply_x]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases lt_or_ge (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R p : ℕ) m with h | h
  · simp [matrix_map_int_to_ring, matrix_entry_zero_below_index node h]
  · simp [hx p (by omega)]

theorem reindex_at_degree_eq_original {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R p : ℕ) → x p = 0) (hd : d < 2 * R * k) :
    base_tag_true W (matrix_map_int_to_ring ℚ (polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R)) x ⟨d, hd⟩ = x ((fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R).symm ⟨d, hd⟩) := by
  rw [entropy_decomposition_determinant.mulVec_apply_x, Finset.sum_eq_single ((fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R).symm ⟨d, hd⟩)]
  · have h1 := matrix_entry_one_at_index node ((fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R).symm ⟨d, hd⟩)
    rw [Equiv.apply_symm_apply] at h1
    simp [matrix_map_int_to_ring, h1]
  · intro p _ hp
    have kernel_nonzero_2 : (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R p : ℕ) ≠ d := fun h => hp (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
    rcases lt_or_gt_of_ne kernel_nonzero_2 with h | h
    · simp [matrix_map_int_to_ring, matrix_entry_zero_below_index node (n := ⟨d, hd⟩) h]
    · simp [hx p h]
  · simp

theorem pullback_degree_identity {A : matroid_structure_entropy_decomposition_determinant_3} (E : bounded_matrix_family A k) (node : Fin k → ℤ) (hg : ∀ v, E.parameterized_level_map v = foldr_update (node v))
    {R : ℕ} (hR : ∀ v, E.R v = R) {n : ℕ} (hn : n < 2 * R * k) :
    additive_combinatorics_sieve.chain_equals n (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_product_equiv_pullback_submodule_and_distance_bounds R) (pull node R (step_sub_module E.z R))) =
      (E.step_infimum_submodule (2 * R * k - 1 - n + 1)).map (row_vector_from_pair ((1 : ℚ), 0) (2 * R * k - 1 - n + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * R * k - 1 - n = d := ⟨_, rfl⟩
  rw [hd]
  have term_tbjopz : d < 2 * R * k := by omega
  have hP := pull_evaluation_identity E node hg hR
  have hsymm : (fin_product_equiv_pullback_submodule_and_distance_bounds R).symm ⟨n, hn⟩ = (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R).symm ⟨d, term_tbjopz⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [fin_product_equiv_val, Equiv.apply_symm_apply]
    simp only
    omega
  ext c
  rw [additive_combinatorics_sieve.membership_unit_iff hn, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  constructor
  · rintro ⟨g, h_g_dominates, h0, hc⟩
    obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 h_g_dominates
    have hxv : ∀ p, d < (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R p : ℕ) → x p = 0 := fun p hp => by
      have h := h0 (fin_product_equiv_pullback_submodule_and_distance_bounds R p) (by rw [fin_product_equiv_val]; omega)
      rwa [reindex_equiv_apply, Equiv.symm_apply_apply] at h
    rw [hP, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x] at hx
    refine ⟨fun m => base_tag_true A.M.W (matrix_map_int_to_ring ℚ (polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R)) x (Fin.castLE term_tbjopz m),
      (membership_truncation_equiv E node hg hR term_tbjopz _ (reindex_vanishes_beyond_degree node x hxv)).1 hx, ?_⟩
    funext u
    rw [reindex_last_apply, ← hc, reindex_equiv_apply, hsymm, ← reindex_at_degree_eq_original node x hxv term_tbjopz]
    rfl
  · rintro ⟨y', hy', hc⟩
    let y : Fin (2 * R * k) → A.M.W := fun m => if h : (m : ℕ) ≤ d then y' ⟨m, by omega⟩ else 0
    have hyv : ∀ m : Fin (2 * R * k), d < (m : ℕ) → y m = 0 := fun m hm => by
      simp [y, not_le.2 hm]
    have pred_trace : (fun m : Fin (d + 1) => y (Fin.castLE term_tbjopz m)) = y' := by
      funext m
      have hm : (m : ℕ) ≤ d := Nat.lt_succ_iff.1 m.isLt
      simp [y, hm]
    have hy : y ∈ (E.step_infimum_submodule (2 * R * k)).1 := (membership_truncation_equiv E node hg hR term_tbjopz y hyv).2 (pred_trace ▸ hy')
    obtain ⟨x, hxB, hxv⟩ := matrix_surjectivity_with_support node y d hyv
    refine ⟨base_tag_true A.M.W (equivalence_permutation_matrix ℚ (fin_product_equiv_pullback_submodule_and_distance_bounds R)) x,
      matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, by rw [hP, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, hxB]; exact hy, rfl⟩, fun j hj => ?_, ?_⟩
    · rw [reindex_equiv_apply]
      refine hxv _ ?_
      have h := fin_product_equiv_val (R := R) ((fin_product_equiv_pullback_submodule_and_distance_bounds R).symm j)
      rw [Equiv.apply_symm_apply] at h
      omega
    · rw [reindex_equiv_apply, hsymm, ← reindex_at_degree_eq_original node x hxv term_tbjopz, hxB, ← hc, reindex_last_apply]
      simp [y]
      rfl

theorem degree_upper_bound_pullback_submodule_and_distance_bounds : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (node : Fin k → ℤ)
    (R : ℕ), 1 ≤ k → Function.Injective node → (∀ v, E.parameterized_level_map v = foldr_update (node v)) → (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.support_pair (1, 0)) ≤ -d.deg (pull node R (step_sub_module E.z R)) + C * k * R * Real.log (2 * k * R) := by
  refine ⟨4, fun A d k E node R hk _ hg hR hR1 => ?_⟩
  have hN2 : 2 ≤ 2 * R * k := by
    calc 2 = 2 * 1 * 1 := rfl
      _ ≤ 2 * R * k := by gcongr
  have sup_tangent_det_pos : A.sub_module_closure_inductive (pull node R (step_sub_module E.z R)) :=
    matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_preimage _ (matroid_structure_entropy_decomposition_determinant_3.sub_preserves fun v => matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property fun m => (E.fin v).2 _)
  have h_poly_weight_bounded : A.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_product_equiv_pullback_submodule_and_distance_bounds R) (pull node R (step_sub_module E.z R))) := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ sup_tangent_det_pos
  have threshold_le_u := additive_combinatorics_sieve.degree_sum_lower_bound d h_poly_weight_bounded
  rw [d.reindex _ _ sup_tangent_det_pos] at threshold_le_u
  have eval_linear_fiber_at_infinity : E.twisted_all_steps_in_complement ((1 : ℚ), 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, E.cast v, hg v, foldr_update, matrix_map_int_to_ring]
  have norm_sum_bound_2 : ∑ n ∈ Finset.range (2 * R * k),
      d.deg (additive_combinatorics_sieve.chain_equals n (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_product_equiv_pullback_submodule_and_distance_bounds R) (pull node R (step_sub_module E.z R)))) =
        ∑ j ∈ Finset.range (2 * R * k), d.deg ((E.support_pair ((1 : ℚ), 0)).step ((E.total_rank_sum : ℝ) - (j : ℕ))) := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => d.deg ((E.support_pair ((1 : ℚ), 0)).step ((E.total_rank_sum : ℝ) - (j : ℕ))))]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [pullback_degree_identity E node hg hR hn, matrix_submodule_construction.step_as_level_map E.tomatrix_step_function_data_structure eval_linear_fiber_at_infinity]
  have h_matrix_eq : 2 * E.total_rank_sum = 2 * R * k := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hq : int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ)) = ((1 : ℚ), (0 : ℚ)) := by simp [int_pair_to_rat_pair]
  have hD := additive_combinatorics_sieve.degree_height_bounds.d_of_step_decomposition d E (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left (hq ▸ eval_linear_fiber_at_infinity)
  rw [hq, Finset.sum_neg_distrib, h_matrix_eq] at hD
  have hc1 : 1 ≤ Nat.clog 2 (2 * R * k) := Nat.clog_pos (by norm_num) hN2
  have house_pow_le_pow_house : 2 ^ (Nat.clog 2 (2 * R * k) - 1) < 2 * R * k := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN2
    simpa [Nat.pred_eq_sub_one] using this
  have nonvanishing_log_representation : ((Nat.clog 2 (2 * R * k) : ℝ) - 1) * Real.log 2 < Real.log ((2 * R * k : ℕ) : ℝ) := by
    have h := Real.log_lt_log (by positivity)
      (show ((2 : ℝ) ^ (Nat.clog 2 (2 * R * k) - 1)) < ((2 * R * k : ℕ) : ℝ) by exact_mod_cast house_pow_le_pow_house)
    rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at h
    exact h
  have linear_le_tower : Real.log 2 ≤ Real.log ((2 * R * k : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have h_reduction_bound : ((2 * R * k : ℕ) : ℝ) = 2 * k * R := by push_cast; ring
  have hconst : ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2 ≤
      4 * k * R * Real.log (2 * k * R) := by
    calc ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2
        = ((2 * R * k : ℕ) : ℝ) * ((Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2) := by ring
      _ ≤ ((2 * R * k : ℕ) : ℝ) * (2 * Real.log ((2 * R * k : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sub_mul, one_mul] at nonvanishing_log_representation
        linarith
      _ = 4 * k * R * Real.log (2 * k * R) := by rw [h_reduction_bound]; ring
  linarith

theorem sum_reindex_Ioc (f : ℝ → ℝ) (R : ℕ) :
    ∑ m : Fin (2 * R), f ((R : ℝ) - (m : ℕ)) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f (i : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => f ((R : ℝ) - (m : ℕ)))]
  refine Finset.sum_nbij' (fun m : ℕ => (R : ℤ) - m) (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hm ⊢
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro m _
    simp
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Ioc] at hi
    omega
  · intro m _
    push_cast
    rfl

theorem degree_pullback_neg_sum {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k) {R : ℕ} (hR : ∀ v, E.R v = R) :
    d.deg (step_sub_module E.z R) = -∑ v, d.D (E.z v) := by
  have hw : ∀ v (m : Fin (2 * R)), A.sub_module_closure_inductive ((E.z v).step ((R : ℝ) - (m : ℕ))) := fun v m => (E.fin v).2 _
  rw [step_sub_module, d.degree_subprod_eq_sum (fun v => matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property (hw v)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hint : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) R := hR v ▸ E.int v
  rw [d.degree_union_sum (hw v), additive_combinatorics_sieve.degree_as_negated_step_sum d (E.fin v) hint, neg_neg]
  exact sum_reindex_Ioc (fun a => d.deg ((E.z v).step a)) R

end pullback_submodule_and_distance_bounds

end spectral_character_approximation.arithmetic_geometry_heights
