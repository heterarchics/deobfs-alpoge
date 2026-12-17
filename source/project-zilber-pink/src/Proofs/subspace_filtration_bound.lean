module
public import Proofs.separated_section
public import Proofs.submodule_matrix_factorization
public import Proofs.symmetric_two_point_measure

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open normed_smul_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4 finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem indep_subspaces_measure_multiplicative {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    theta_log_map (S ⊓ T) = theta_log_map S * theta_log_map T := by
  have e : S.pair_map_from_product T = (S ⊓ T).map (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : K)) := by
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hx
      refine ⟨fun _ => x ((), ()), ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 h1 (), ?_⟩, funext fun _ => by simp [mulVec_apply_x]⟩
      simpa [multiplicative_action_instance, Fintype.sum_prod_type] using matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 h2) ()
    · obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hx
      exact ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun _ => by simpa [mulVec_apply_x] using h1,
        matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun _ => by simpa [multiplicative_action_instance, Fintype.sum_prod_type] using h2)⟩
  rw [← h S T (.gen hS) (.gen hT), e, card_map_injective_submodule_equiv_and_matrix_3]
  intro x hx
  funext u
  simpa [mulVec_apply_x] using congrFun hx ((), ())

theorem sub_unit_property (U : M.Sub Unit) : is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.lift_equiv U : M.F) 1 := by
  refine ⟨fun a => ?_, by norm_num [step_function_structure_entropy_decomposition_determinant.indicator_step_value], by norm_num [step_function_structure_entropy_decomposition_determinant.indicator_step_value]⟩
  have key (n : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_value, Int.cast_nonpos, Int.ceil_le, Int.cast_zero, by simpa using key 1]

theorem one_point_scalar_action (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    multiplicative_action_instance M.W (row_vector_from_pair (scaled_y0 v) 2) (multiplicative_action_instance M.W (left_J_negation (one_point_matrix_matrix_step_filtration_foundations v) 2) y) = fun _ => c • y 0 := by
  induction v using OnePoint.rec <;> [refine ⟨-1, by simp, ?_⟩; refine ⟨1, one_ne_zero, ?_⟩] <;>
    exact fun y => funext fun _ => by
      simp [mulVec_apply_x, row_vector_from_pair, left_J_negation, matrix_row_to_poly, one_point_matrix_matrix_step_filtration_foundations, scaled_y0, Fin.sum_univ_two, Polynomial.coeff_X,
        Polynomial.coeff_one]

theorem subspace_bound_via_step {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (row_vector_from_pair (scaled_y0 v) 2) ≤ U) :
    X ≤ (singletons_iInf fun j : Fin 2 => (step_function_structure_entropy_decomposition_determinant.lift_equiv U).step ((1 : ℕ) - j)).map (left_J_negation (one_point_matrix_matrix_step_filtration_foundations v) 2) := by
  obtain ⟨c, hc, homogeneous_form_eval_diophantine_approximation_main_2⟩ := one_point_scalar_action (M := M) v
  have hs : left_J_negation (one_point_matrix_matrix_step_filtration_foundations v) 2 * (left_J_negation (one_point_matrix_matrix_step_filtration_foundations v) 2)⁻¹ = 1 := by
    refine Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ?_)
    induction v using OnePoint.rec <;> simp [Matrix.det_fin_two, left_J_negation, matrix_row_to_poly, one_point_matrix_matrix_step_filtration_foundations,
        Polynomial.coeff_one]
  calc X = (X.map (left_J_negation (one_point_matrix_matrix_step_filtration_foundations v) 2)⁻¹).map (left_J_negation (one_point_matrix_matrix_step_filtration_foundations v) 2) := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hs, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ ≤ _ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (le_iInf fun j => ?_)
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ?_
  fin_cases j
  · intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    have key : multiplicative_action_instance M.W (left_J_negation (one_point_matrix_matrix_step_filtration_foundations v) 2)⁻¹ x 0 = c⁻¹ • multiplicative_action_instance M.W (row_vector_from_pair (scaled_y0 v) 2) x () := by
      have e := congrFun (homogeneous_form_eval_diophantine_approximation_main_2 (multiplicative_action_instance M.W (left_J_negation (one_point_matrix_matrix_step_filtration_foundations v) 2)⁻¹ x)) ()
      rw [witt_matrix_action_mul (left_J_negation (one_point_matrix_matrix_step_filtration_foundations v) 2), hs, gl_rep_one] at e
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    convert U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩) using 1
    · norm_num [step_function_structure_entropy_decomposition_determinant.indicator_step_value]
    · funext u
      simpa [multiplicative_action_instance, Fin.sum_univ_two] using key
  · simp [step_function_structure_entropy_decomposition_determinant.indicator_step_value]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem subspace_bound_via_finset_step (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (row_vector_from_pair (scaled_y0 v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (row_vector_from_pair (scaled_y0 s) 2) ≤ (limit_of_frobenius_twists p N (fun v => step_function_structure_entropy_decomposition_determinant.lift_equiv (Λ v)) s).step (N.card - 1) := by
  let D : matrix_step_function_data_structure M N.card :=
    { g := fun i => one_point_matrix_matrix_step_filtration_foundations (N.equivFin.symm i).1
      det := fun i => by induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [one_point_matrix_matrix_step_filtration_foundations,
          Matrix.det_fin_two_of]
      reduced_matrix_construction := one_point_cross_ratio_nonzero N
      z := fun i => step_function_structure_entropy_decomposition_determinant.lift_equiv (Λ (N.equivFin.symm i).1)
      R := fun _ => 1
      int := fun _ => sub_unit_property _ }
  have hN : ∀ v, v ∈ N ↔ v ∈ Set.range fun i => (N.equivFin.symm i).1 := fun v =>
    ⟨fun boolean_component_weight => ⟨N.equivFin ⟨v, boolean_component_weight⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩
  have hg : ∀ i, D.linear_combination_of_evaluations i (scaled_y0 (N.equivFin.symm i).1) = 0 := fun i => by
    simp only [matrix_step_function_data_structure.linear_combination_of_evaluations, D]
    induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [one_point_matrix_matrix_step_filtration_foundations, scaled_y0]
  have hidx : D.property_R_monotone_with_params (N.card - 1) = 2 := by
    simp [matrix_step_function_data_structure.property_R_monotone_with_params, matrix_step_function_data_structure.is_real_vector, D]
  have hs : scaled_y0 s ≠ 0 := by induction s using OnePoint.rec <;> simp [scaled_y0, Prod.ext_iff]
  rw [zeta_equals_divisor_eval_general p N _ s D _ hN hg (fun _ => rfl), matrix_step_function_data_structure.step_of_eval_map_decomposition, hidx, matrix_step_function_data_structure.div_pow_map_eq_map D 2 hs]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (le_trans (le_iInf fun i => subspace_bound_via_step (h _ (N.equivFin.symm i).2)) (D.single_lower_le_upper_bound le_rfl))

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def identity_submodule (M : finite_strict_complete_distance.{0} K) : (lift_additivity_formula M).Sub (Fin 2) :=
  (flat (M := M.tomatroid_structure_entropy_decomposition_determinant_4)).symm (Sub.vec_single_of_vanishing (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def row_update_single (M : finite_strict_complete_distance.{0} K) (s : OnePoint K) : (lift_additivity_formula M).Sub Unit := (identity_submodule M).map (row_vector_from_pair (scaled_y0 s) 2)

def fin_enum_to_poly_ring (s : OnePoint K) : Fin 2 → K := ![(scaled_y0 s).2, (scaled_y0 s).1]

private theorem flat_subspace_is_top (s : OnePoint K) : flat (row_update_single M s : (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property (Fin 2)).Sub Unit) =
    (⊤ : M.Sub Unit).vec_single_of_vanishing fun q : Unit × Fin 2 => fin_enum_to_poly_ring s q.2 := by
  refine (matroid_structure_entropy_decomposition_determinant_4.flat_map_eq (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (row_vector_from_pair (scaled_y0 s) 2) (identity_submodule M)).trans ?_
  rw [identity_submodule, flat.apply_symm_apply, matroid_structure_entropy_decomposition_determinant_4.Sub.map_pow_commute_mul_vec]
  congr 1
  funext ⟨u, k⟩
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, block_diagonal_matrix_entropy_decomposition_determinant, row_vector_from_pair, fin_enum_to_poly_ring, Fintype.sum_prod_type]

theorem flat_subspace_membership {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (row_update_single M s).1 ↔ ∃ w : M.W, x = fun _ k => fin_enum_to_poly_ring s k • w := by
  show (fun p : Unit × Fin 2 => x p.1 p.2) ∈ (flat (row_update_single M s : (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property (Fin 2)).Sub Unit)).1 ↔ _
  rw [flat_subspace_is_top, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit]
  simp [funext_iff]

theorem distinct_points_determinant_nonzero_one_point_lattice_measure_convolution {s s' : OnePoint K} (h : s ≠ s') : fin_enum_to_poly_ring s 0 * fin_enum_to_poly_ring s' 1 - fin_enum_to_poly_ring s 1 * fin_enum_to_poly_ring s' 0 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [fin_enum_to_poly_ring, scaled_y0,
      sub_eq_zero, eq_comm]

theorem flat_subspaces_at_distinct_points_are_trivial {s s' : OnePoint K} (h : s ≠ s') : row_update_single M s ⊓ row_update_single M s' = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := flat_subspace_membership.1 hx.1
  obtain ⟨w', hw'⟩ := flat_subspace_membership.1 hx.2
  have e0 := congrFun (congrFun hw' ()) 0
  have e1 := congrFun (congrFun hw' ()) 1
  have hw : (fin_enum_to_poly_ring s 0 * fin_enum_to_poly_ring s' 1 - fin_enum_to_poly_ring s 1 * fin_enum_to_poly_ring s' 0) • w = 0 := by
    rw [sub_smul, mul_smul, mul_smul, smul_comm (fin_enum_to_poly_ring s 0), smul_comm (fin_enum_to_poly_ring s 1), e0, e1,
      smul_comm (fin_enum_to_poly_ring s' 1), sub_self]
  rw [smul_eq_zero_iff_right (distinct_points_determinant_nonzero_one_point_lattice_measure_convolution h)] at hw
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 (by simp [hw]; rfl)

theorem flat_subspace_measure_half (hM : M.lift_sum_formula = 1) (s : OnePoint K) : theta_log_map (row_update_single M s) = 1 / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, fin_enum_to_poly_ring s k = 1 := by
    induction s using OnePoint.rec <;> simp [fin_enum_to_poly_ring, scaled_y0, Fin.exists_fin_two]
  rw [show theta_log_map (M := lift_additivity_formula M) (row_update_single M s) = theta_log_map (M := M) (flat (row_update_single M s : (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property (Fin 2)).Sub Unit)) / 2
    from rank_halved_under_quadratic_extension _, flat_subspace_is_top, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing, card_map_injective_submodule_equiv_and_matrix_3, finite_strict_complete_distance.rank_top_formula, hM]
  · norm_num
  · intro x hx
    funext u
    simpa [mulVec_apply_x, hk] using congrFun hx ((), k)

theorem derived_module_dimension_one (hM : M.lift_sum_formula = 1) : (lift_additivity_formula M).lift_sum_formula = 1 := by
  rw [finite_strict_complete_distance.lift_sum_formula, show theta_log_map (M := lift_additivity_formula M) (⊤ : (lift_additivity_formula M).Sub Unit) =
    theta_log_map (M := M) (flat (⊤ : (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property (Fin 2)).Sub Unit)) / 2 from rank_halved_under_quadratic_extension _, OrderIso.map_top, finite_strict_complete_distance.rank_top_formula, hM]
  norm_num

theorem flat_subspace_stable_under_endomorphism (f : Module.End K M.W) (s : OnePoint K) : (row_update_single M s).filter_structure_shift_lift_convexity (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := flat_subspace_membership.1 hx
  exact flat_subspace_membership.2 ⟨f w, funext fun _ => funext fun k => map_smul f (fin_enum_to_poly_ring s k) w⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
