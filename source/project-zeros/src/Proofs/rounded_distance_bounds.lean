module

public import Proofs.approximation_transfer_2
public import Proofs.approx_disjoint_step
public import Proofs.height_additivity_supports
public import Proofs.step_projection_volume
public import Proofs.pi_map_submodule_rank
public import Proofs.filtration_step_complementarity
public import Proofs.sup_convolution_approximation
public import Proofs.normed_cone_structure
public import Proofs.admissible_density_projection
public import Proofs.convex_cone_partial_sums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.rounded_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem distance_bound_under_scaling (R : ℕ) (a b : w.A.M.F) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R a) (matrix_step_filtration_foundations.trunc_id_of_bounded R b) ≤ dist a b + 2 := by
  have hm : Real.sqrt (top_val (w.A.M.Sub Unit)) = 1 := by rw [submodule_index_one]; simp
  have ha := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (a.is_rat_trunc (R : ℝ≥0))
  have hb := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (b.is_rat_trunc (R : ℝ≥0))
  have hc : dist (a.is_rat_trunc (R : ℝ≥0)) (b.is_rat_trunc (R : ℝ≥0)) ≤ dist a b := by
    simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (L := w.A.M.Sub Unit) (R : ℝ≥0)).dist_le_mul a b
  rw [hm, mul_one] at ha hb
  unfold matrix_step_filtration_foundations.trunc_id_of_bounded
  refine (dist_triangle4 _ (a.is_rat_trunc (R : ℝ≥0)) (b.is_rat_trunc (R : ℝ≥0)) _).trans ?_
  rw [dist_comm _ (a.is_rat_trunc (R : ℝ≥0))]
  linarith

theorem step_preserved_under_rounding {J : Finset pair_index_type_entropy_decomposition_determinant} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F J) Unit (u.step t)) (t : ℝ) :
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F J) Unit ((matrix_step_filtration_foundations.trunc_id_of_bounded R u).step t) := by
  rw [(matrix_step_filtration_foundations.trunc_satisfies_bound R u).1 t, filtration_bounds_and_binomial_weights.trunc_step_eq_ceil]
  split_ifs
  · exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top Unit
  · exact hu _
  · exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit

theorem dist_sum_decomposition_bound_rounded_distance_bounds {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) {A : product_finite_type → Γ} {X : product_finite_type → Δ} (h_mul_le_16 : uniform_random_variable (shifted_pair A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) (hy' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' v) R')
    (hs : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, stabilizer_of_coloring A (y v)) (hX : ∀ v, stabilizer_of_coloring X (y' v)) {I I' : Finset pair_index_type_entropy_decomposition_determinant}
    (hAI : DependsOn A (I : Set pair_index_type_entropy_decomposition_determinant)) (hXI : DependsOn X (I' : Set pair_index_type_entropy_decomposition_determinant)) (hd : Disjoint I I') :
    dist ((build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) y R hy).mk_step_function_data.support_pair
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) y' R' hy').mk_step_function_data.support_pair
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hyI : ∀ v, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (y v) := fun v => (hA v).indep_implies_determined hAI
  have disjoint_stabilizer : ∀ v, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (y' v) := fun v => (hX v).indep_implies_determined hXI
  choose J u hu left_kernel_of_one_minus_eps hw using fun v =>
    disjoint_stabilizer_approximation.exists_approx_disjoint_step (w := w) (A := I') (hyI v) (ε := 1 / 4) (by norm_num)
  set J₁ := Finset.univ.biUnion J with hJ₁
  choose J' u' hu' hJ' hw' using fun v =>
    disjoint_stabilizer_approximation.exists_approx_disjoint_step (w := w) (A := I ∪ J₁) (disjoint_stabilizer v) (ε := 1 / 4) (by norm_num)
  set J₂ := Finset.univ.biUnion J' with h_compat_4
  have j1_disjoint_iprime : ∀ n ∈ J₁, n ∉ I' := by
    intro n hn h_infinite_place_3
    obtain ⟨v, -, boolean_component_weight⟩ := Finset.mem_biUnion.1 hn
    exact Finset.disjoint_left.1 (left_kernel_of_one_minus_eps v) boolean_component_weight (Finset.mem_sdiff.2 ⟨h_infinite_place_3, Finset.disjoint_right.1 hd h_infinite_place_3⟩)
  have disjoint_j1_j2 : Disjoint J₁ J₂ := by
    refine Finset.disjoint_left.2 fun n hn hn₂ => ?_
    obtain ⟨v, -, boolean_component_weight⟩ := Finset.mem_biUnion.1 hn₂
    exact Finset.disjoint_left.1 (hJ' v) boolean_component_weight
      (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hn, j1_disjoint_iprime n hn⟩)
  have hw₁ : ∀ v t, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F J₁) Unit ((u v).step t) := fun v t =>
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.mono (fun U hU => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen (membership_monotone_in_index_probabilistic_independence_bounds (Finset.subset_biUnion_of_mem J (Finset.mem_univ v)) hU))
      (hw v t)
  have hw₂ : ∀ v t, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F J₂) Unit ((u' v).step t) := fun v t =>
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.mono (fun U hU => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen (membership_monotone_in_index_probabilistic_independence_bounds (Finset.subset_biUnion_of_mem J' (Finset.mem_univ v)) hU))
      (hw' v t)
  set z : Fin k → w.A.M.F := fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (u v) with z_def_2
  set z' : Fin k → w.A.M.F := fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R' (u' v) with z_def_5
  have hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R := fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R (u v)
  have hz' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z' v) R' := fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R' (u' v)
  have hzs : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v ⊞₂ z' v) (R + R') := fun v => (hz v).box (hz' v)
  have det_nonzero : ∀ v, dist (y v) (z v) ≤ 9 / 4 := fun v => by
    have h := distance_bound_under_scaling R (y v) (u v)
    rw [(hy v).trunc_id_of_bounded] at h
    linarith [hu v]
  have dist_yz_bound : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := distance_bound_under_scaling R' (y' v) (u' v)
    rw [(hy' v).trunc_id_of_bounded] at h
    linarith [hu' v]
  set p : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with min_fac_def
  have hp : p ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have := existence_special_eigenvector.1
    rw [e1, e2] at this
    simp at this
  set E := build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) z R hz with hE
  set E' := build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) z' R' hz' with h_k_exists_2
  set E'' := build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
    (fun v => z v ⊞₂ z' v) (R + R') hzs with h_inclusion_matrix
  have bound_add_diophantine_approximation_bounds_7 : E''.mk_step_function_data.support_pair p = E.mk_step_function_data.support_pair p ⊞₂ E'.mk_step_function_data.support_pair p :=
    matroid_structure_entropy_decomposition_determinant_3.height_additivity_on_disjoint_supports w.A E E' E'' J₁ J₂ disjoint_j1_j2 (fun v a => step_preserved_under_rounding R (hw₁ v) a)
      (fun v a => step_preserved_under_rounding R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
    (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set dyadic_divisibility := build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) y R hy with h_d_eq_eval
  set hy_third_component := build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) y' R' hy' with h_dual_alg_eq
  have h1 : dist (D.mk_step_function_data.support_pair p) (E''.mk_step_function_data.support_pair p) ≤ k * (9 / 2) := by
    refine (matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D E'' rfl p hp).trans ?_
    calc ∑ v, dist (D.z v) (E''.z v) ≤ ∑ _v : Fin k, (9 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (y v ⊞₂ y' v) (z v ⊞₂ z' v) ≤ 9 / 2
          linarith [normed_smul_metric_space.op_lipschitz (y v) (y' v) (z v) (z' v), det_nonzero v, dist_yz_bound v]
      _ = k * (9 / 2) := by simp
  have h2 : dist (E.mk_step_function_data.support_pair p) (dyadic_divisibility.mk_step_function_data.support_pair p) ≤ k * (9 / 4) := by
    refine (matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances E dyadic_divisibility rfl p hp).trans ?_
    calc ∑ v, dist (E.z v) (dyadic_divisibility.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z v) (y v) ≤ 9 / 4
          rw [dist_comm]; exact det_nonzero v
      _ = k * (9 / 4) := by simp
  have h3 : dist (E'.mk_step_function_data.support_pair p) (hy_third_component.mk_step_function_data.support_pair p) ≤ k * (9 / 4) := by
    refine (matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances E' hy_third_component rfl p hp).trans ?_
    calc ∑ v, dist (E'.z v) (hy_third_component.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z' v) (y' v) ≤ 9 / 4
          rw [dist_comm]; exact dist_yz_bound v
      _ = k * (9 / 4) := by simp
  have h4 := normed_smul_metric_space.op_lipschitz (E.mk_step_function_data.support_pair p) (E'.mk_step_function_data.support_pair p) (dyadic_divisibility.mk_step_function_data.support_pair p) (hy_third_component.mk_step_function_data.support_pair p)
  have h5 := dist_triangle (D.mk_step_function_data.support_pair p) (E''.mk_step_function_data.support_pair p) (dyadic_divisibility.mk_step_function_data.support_pair p ⊞₂ hy_third_component.mk_step_function_data.support_pair p)
  rw [bound_add_diophantine_approximation_bounds_7] at h1 h5
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  show dist (D.mk_step_function_data.support_pair p) (dyadic_divisibility.mk_step_function_data.support_pair p ⊞₂ hy_third_component.mk_step_function_data.support_pair p) ≤ 10 * k
  linarith

end spectral_character_approximation.rounded_distance_bounds
