module
public import Proofs.projection_contraction_props
public import Proofs.field_element_sum
public import Proofs.rat_integral_functional
public import Proofs.convex_sum_pairing_bounds
public import Proofs.cat0_midpoint_bounds
public import Proofs.continuous_lub_embedding_2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem independent_family_sum_decomposition {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} {Γ : ι → Type}
    {Z : ∀ j, product_finite_type → Γ j} {I : ι → Finset pair_index_type_entropy_decomposition_determinant} (not_indep_x : ∀ j, DependsOn (Z j) (I j : Set pair_index_type_entropy_decomposition_determinant))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    kernel_quotient_path_construction W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => kernel_quotient_path_construction W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← W_const_eq_zero (W := W) ()]
    exact W_eq_of_mutual_equiv (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set pair_index_type_entropy_decomposition_determinant) := by
      intro x y hxy
      funext j
      exact not_indep_x j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (indep_pair_map_add_and_orthogonal (W := W) (indep_of_disjoint_index_sets (not_indep_x a) hdl hdis)).1]
    apply W_eq_of_mutual_equiv
    · intro ω ω' e
      simp only [shifted_pair, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

private theorem loc_of_pointwise_loc {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, product_finite_type → Γ j}
    (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

private theorem dist_scaled_linear_map (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product)
    (t : ℝ≥0) : dist ((w.pair_equiv_fin_mul p).base_point (t • w.W.F x)) ((w.pair_equiv_fin_mul p).base_point (t • w.W.F x')) =
      t * dist (w.W.F x) (w.W.F x') := by
  by_cases ht : t = 0
  · subst ht
    rw [((w.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound (w.W.F x) (w.W.F x)).2.2.2.1,
      ((w.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound (w.W.F x') (w.W.F x)).2.2.2.1]
    simp
  · have h_t_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    obtain ⟨K, hK⟩ := hx
    obtain ⟨K', hK'⟩ := hx'
    have hxs : (x.scaling t).is_admissible_path_admissible_path_inner_product := ⟨K, hK.scaling h_t_pos⟩
    have hxs' : (x'.scaling t).is_admissible_path_admissible_path_inner_product := ⟨K', hK'.scaling h_t_pos⟩
    have hsx := w.W.scale t x ht ⟨K, hK⟩
    have support_finite_3 := w.W.scale t x' ht ⟨K', hK'⟩
    rw [← hsx, ← support_finite_3, w.tomasking_structure.pl_preserves_distance p hxs hxs', zero_component_implies_identity_additive_combinatorics_sieve (w.W.F_d_vanishes hxs).1,
      zero_component_implies_identity_additive_combinatorics_sieve (w.W.F_d_vanishes hxs').1, hsx, support_finite_3, normed_smul_metric_space.dist_smul_nnreal]

private theorem sum_bounded_by_combined_b (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {n : (w.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hn : (w.pair_equiv_fin_mul p).lub_value n = 0) {N : ℕ} {Γ : Type} {Z : Fin N → product_finite_type → Γ} {I : Fin N → Finset pair_index_type_entropy_decomposition_determinant}
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (not_indep_x : ∀ j, DependsOn (Z j) (I j : Set pair_index_type_entropy_decomposition_determinant))
    (l : List (Fin N)) (hl : l.Nodup) :
    (l.map fun j => (w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (Z j)) n).sum ≤
      (w.pair_equiv_fin_mul p).b ((l.map fun j => kernel_quotient_path_construction w.W (Z j)).foldr (· ⊞₂ ·) 0) n := by
  induction l with
  | nil => simp [theory_with_continuous_lub.prime_pl_coeff_zero]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    have ht : kernel_quotient_path_construction w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) =
        (l.map fun j => kernel_quotient_path_construction w.W (Z j)).foldr (· ⊞₂ ·) 0 := independent_family_sum_decomposition w.W not_indep_x hd l hl'.2
    have h_analytic_on_ball : Loc (Z a) := ⟨I a, not_indep_x a⟩
    have h_lower_endpoint_bound : Loc (fun ω (j : {j // j ∈ l}) => Z j.1 ω) := by
      refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => not_indep_x j.1 fun i hi => hxy i ?_⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j.1, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
    have hb := bilinear_subadditivity_additive_combinatorics_sieve (w.pair_equiv_fin_mul p) (w.W.F_d_vanishes (kernel_quotient_valid h_analytic_on_ball)).1 (w.W.F_d_vanishes (kernel_quotient_valid h_lower_endpoint_bound)).1
      (dist_scaled_linear_map w p (kernel_quotient_valid h_analytic_on_ball) (kernel_quotient_valid h_lower_endpoint_bound)) hn
    have hb' : (w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (Z a)) n + (w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n ≤
        (w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (Z a) ⊞₂ kernel_quotient_path_construction w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n := hb
    have ih_result_3 := ih hl'.2
    rw [← ht] at ih_result_3
    rw [List.map_cons, List.sum_cons, List.map_cons, List.foldr_cons, ← ht]
    linarith

theorem averaged_lower_bound (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) (n : (w.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (hn : (w.pair_equiv_fin_mul p).lub_value n = 0)
    {N : ℕ} {Γ : Type} [Fintype Γ] (Y : Fin N → product_finite_type → Γ) (hY : uniform_random_variable fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n filtration_data_field_galois_approximation.o +
      10 ^ 6 * w.supported_by_K_only * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h_obtained_3, h_ae_linear⟩ := indep_pi_iff.mp hY
  have h_local_analytic_frac : ∀ j, Loc (Y j) := fun j => (h_obtained_3 j).1
  have h_exp_growth : Loc (fun ω j => Y j ω) := loc_of_pointwise_loc h_local_analytic_frac
  have h_def_eq_2 : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have height_product_bound_height_invariance_and_dependence : span_of_finset_pairwise (Finset.univ : Finset (Fin N)) (fun j => kernel_quotient_path_construction w.W (Y j)) = kernel_quotient_path_construction w.W (fun ω j => Y j ω) := by
    rw [← scale_one_gives_second w.W h_ae_linear h_local_analytic_frac]
    unfold matrix_patch
    simp
  obtain ⟨g, I, hd, not_indep_x⟩ := h_ae_linear.cardinality_injection_bound
  set n' := (w.universal_parametrization_main p).map_X_group_action_on_points g n
  have hn' : (w.pair_equiv_fin_mul p).lub_value n' = 0 := by
    rw [← hn]
    exact (w.universal_parametrization_main p).lub_value g n.pt.2
  have hlist := sum_bounded_by_combined_b w p hn' hd not_indep_x (Finset.univ : Finset (Fin N)).toList (Finset.nodup_toList _)
  have e1 : ∀ j, (w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (loc_action g (Y j))) n' = (w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (Y j)) n := fun j => by
    rw [← W_equivariance g (h_local_analytic_frac j), admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    exact w.tomasking_structure.S_b_invariant p g _ n
  have e2 : g • span_of_finset_pairwise Finset.univ (fun j => kernel_quotient_path_construction w.W (Y j)) =
      ((Finset.univ : Finset (Fin N)).toList.map fun j => kernel_quotient_path_construction w.W (loc_action g (Y j))).foldr (· ⊞₂ ·) 0 := by
    rw [smul_finite_sum]
    unfold span_of_finset_pairwise
    congr 1
    apply List.map_congr_left
    intro j _
    exact W_equivariance g (h_local_analytic_frac j)
  simp only [e1] at hlist
  rw [Finset.sum_map_toList, ← e2, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, w.tomasking_structure.S_b_invariant p g _ n, height_product_bound_height_invariance_and_dependence] at hlist
  have h0 : (kernel_quotient_path_construction w.W (fun ω j => Y j ω)).step_mean = 0 := (w.W.F_d_vanishes (kernel_quotient_valid h_exp_growth)).1
  have hnb : norm_from_origin (kernel_quotient_path_construction w.W (fun ω j => Y j ω)) ≤ √(N * T) := by
    have h2 := norm_sq_W_eq_H (W := w.W) hY.1
    rw [h_def_eq_2] at h2
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hdn : 0 ≤ dist n filtration_data_field_galois_approximation.o := dist_nonneg
  have hbv : (w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (fun ω j => Y j ω)) n ≤ √(N * T) * dist n filtration_data_field_galois_approximation.o := by
    calc (w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (fun ω j => Y j ω)) n ≤ |(w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (fun ω j => Y j ω)) n| :=
          le_abs_self _
      _ ≤ norm_from_origin (kernel_quotient_path_construction w.W (fun ω j => Y j ω)).is_rat_of * dist n filtration_data_field_galois_approximation.o := (w.pair_equiv_fin_mul p).bilinear_form_bounded_by_norm_times_distance _ n
      _ = norm_from_origin (kernel_quotient_path_construction w.W (fun ω j => Y j ω)) * dist n filtration_data_field_galois_approximation.o := by rw [zero_component_implies_identity_additive_combinatorics_sieve h0]
      _ ≤ √(N * T) * dist n filtration_data_field_galois_approximation.o := mul_le_mul_of_nonneg_right hnb hdn
  have hθs : N * θ ≤ ∑ j : Fin N, (w.pair_equiv_fin_mul p).b (kernel_quotient_path_construction w.W (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have supported_by_k_3 : 0 ≤ w.supported_by_K_only := le_trans (by positivity) w.card_D_le_bound
  have h_eps_sq_pos : 0 < ε ^ 2 := by positivity
  have nonvanishing_log_representation : 0 ≤ Real.log (100 * N * (T + 1) / ε ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_eps_sq_pos]
    nlinarith
  have sum_bound : 0 ≤ 10 ^ 6 * w.supported_by_K_only * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) supported_by_k_3) (by positivity))
      (by linarith)) hε.le) nonvanishing_log_representation
  have hε0 : 0 ≤ 10 * N * ε * dist n filtration_data_field_galois_approximation.o := by positivity
  have exp_nilpotent_intertiner : (√(N * T) + 10 * N * ε) * dist n filtration_data_field_galois_approximation.o = √(N * T) * dist n filtration_data_field_galois_approximation.o + 10 * N * ε * dist n filtration_data_field_galois_approximation.o := by
    ring
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
