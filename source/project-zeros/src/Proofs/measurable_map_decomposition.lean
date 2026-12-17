module

public import Proofs.weighted_sum_construction_2
public import Proofs.universality_distance_bounds
public import Proofs.midpoint_norm_bounds
public import Proofs.energy_residual_bounds
public import Proofs.reduction_distance_bounds
public import Proofs.filtration_error_terms
public import Proofs.cardinality_subset_bound
public import Proofs.continuous_lub_embedding
public import Proofs.normed_cone_structure
public import Proofs.projection_orth_decomp
public import Proofs.independent_family_props
public import Proofs.independent_family_isomorphism
public import Proofs.parallelogram_law_distance
public import Proofs.convex_sum_pairing_bounds
public import Proofs.quotient_seminorm_projection

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace shifted_evaluation_bounds

variable {E : main_structure_spectral_character_approximation L}

theorem dense_map_preserves_approx {Γ Δ : Type} {Y : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : measurable_wrt Y Z) {y : E.w.W.M.F} (hy : stabilizer_of_coloring Y y) :
    stabilizer_of_coloring Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem le_of_sq_le_and_one_le {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) (hy : 1 ≤ y) : x ≤ y := by
  by_contra hc
  push_neg at hc
  have h1 : 1 < x := lt_of_le_of_lt hy hc
  nlinarith

theorem norm_subadditive_norm_group_action_properties (x y : E.w.W.M.F) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h := op_lipschitz x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem b_triangle_inequality (E : main_structure_spectral_character_approximation L) (y x x' : E.w.W.M.F) :
    E.S.b y (E.S.base_point x) - 2 * norm_from_origin y * dist x.is_rat_of x'.is_rat_of ≤ E.S.b y (E.S.base_point x') := by
  have h0 : E.S.pair_equiv_fin_mul.lub_value (E.S.pair_equiv_fin_mul.base_point x) = 0 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound x x).2.1
  have k_nonneg : E.S.pair_equiv_fin_mul.lub_value (E.S.pair_equiv_fin_mul.base_point x') = 0 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound x' x').2.1
  have hd : dist (E.S.pair_equiv_fin_mul.base_point x) (E.S.pair_equiv_fin_mul.base_point x') ≤ dist x.is_rat_of x'.is_rat_of := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound x x').1
  have hl := E.S.pair_equiv_fin_mul.b_lipschitz_in_n_continuous_lub_embedding_3 y h0 k_nonneg
  have hy : 0 ≤ norm_from_origin y := dist_nonneg
  have : 2 * norm_from_origin y * dist (E.S.pair_equiv_fin_mul.base_point x) (E.S.pair_equiv_fin_mul.base_point x') ≤ 2 * norm_from_origin y * dist x.is_rat_of x'.is_rat_of :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have := (abs_le.mp hl).2
  show E.S.pair_equiv_fin_mul.b y (E.S.pair_equiv_fin_mul.base_point x) - _ ≤ E.S.pair_equiv_fin_mul.b y (E.S.pair_equiv_fin_mul.base_point x')
  linarith

theorem X_prime_agrees_on_equal_data (F : E.filtration_data_diophantine_approximation_main_10) (j : Fin F.S.r) (ω : product_finite_type) :
    F.X.X' j ω = corrected_difference_map F j ω + modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (F.X.U ω j) := by
  unfold corrected_difference_map
  exact (sub_add_cancel _ _).symm

theorem base_point_satisfies_property (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable (F.X.X 0) := by
  have h := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
  have h1 := uniform_random_variable.fst_2 (uniform_random_variable.snd h)
  exact (indep_pi_iff.1 h1).1 ⟨0, by omega⟩

theorem X_prime_measurable (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  uniform_random_variable.fst_2 (F.X.measurable_split_coordinates F.S.r le_rfl)

theorem pair_map_satisfies_property (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable fun ω (j : Fin F.S.r) => (corrected_difference_map F j ω, F.X.U ω j) := by
  have h := F.X.measurable_split_coordinates F.S.r le_rfl
  let e : ((i : Fin F.S.r) → vec_mod_q E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → vec_mod_q E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) ≃
      ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N j) × vec_mod_q E.w.D F.S.frame_determinant_bounded) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → vec_mod_q E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : uniform_random_variable (shifted_pair (fun ω (j : Fin F.S.r) => (corrected_difference_map F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    independent_family_measure.indep_equiv_map h e
  exact uniform_random_variable.fst_2 h2

theorem dist_xi_zeta_bound : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    dist (F.u ⊞₂ weighted_sum_of_corrected_maps F) (scaled_composite_construction F ⊞₂ weighted_sum_of_corrected_maps F) ^ 2 ≤
      (E.A : ℝ) ^ 2 * (8 * F.S.r * (10 * E.sc.T ^ 2) * (3 * (E.sc.e * E.sc.T ^ 2))) := by
  classical
  obtain ⟨c₁, h₁⟩ := distance_bound_exists_constant (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (by omega)
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ jac_det_field (by omega : c₁ + 10 ≠ 0)).trans hZc
  have h_moller : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (filtration_truncation.spectral_index_splitting.card_le_Z E).trans hZT
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [main_structure_spectral_character_approximation.A, Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le h_z_nonneg.le)]
  have h_poly_coeff_nonneg : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have norm_inv_two_complex_le_one : 2 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.m_ge_one.trans F.m_leq_D_n
  have h_main_2 : ∀ j, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j⟩
  have h_sieve_bound_4 : ∀ i : Fin F.S.r, is_admissible_packing E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have h_sigma_exists : ∀ i : Fin F.S.r, 0 ≤ F.σ i := by
    intro i
    have h1 := F.sigma_antitone (show (i : ℕ) ≤ F.r by have := i.isLt; omega)
    rw [F.flow_inv_invariant F.r le_rfl] at h1
    exact h1
  have u_maximal : uniform_random_variable fun ω (j : Fin F.S.r) => (corrected_difference_map F j ω, F.X.U ω j) := pair_map_satisfies_property F
  have h_indep_subset : ∀ i : Fin F.S.r, uniform_random_variable fun ω => (corrected_difference_map F i ω, F.X.U ω i) := fun i =>
    (indep_pi_iff.1 u_maximal).1 i
  have card_u_le_card_z : ∀ i : Fin F.S.r, uniform_random_variable (corrected_difference_map F i) := fun i => uniform_random_variable.fst_2 (h_indep_subset i)
  have u_le_u_sq : ∀ i : Fin F.S.r, uniform_random_variable fun ω => F.X.U ω i := fun i => uniform_random_variable.snd (h_indep_subset i)
  have hUX' : ∀ i : Fin F.S.r, uniform_random_variable (F.X.X' i) := fun i =>
    (indep_pi_iff.1 (X_prime_measurable F)).1 i
  have h_measurable_bounded : ∀ i : Fin F.S.r, measurable_wrt (F.X.X' i) fun ω => (corrected_difference_map F i ω, F.X.U ω i) := by
    intro i ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [X_prime_agrees_on_equal_data F i ω, X_prime_agrees_on_equal_data F i ω', h1, h2]
  set a : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.sieve_map_definition (F.e i) (F.S.N i) (F.X.X' i) with ha
  set a' : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.sieve_map_definition (F.e i) F.S.frame_determinant_bounded (fun ω => F.X.U ω i) with ha'
  set s : Fin F.S.r → ℝ≥0 := fun i => (F.σ i / E.A).toNNReal with hs
  set b : Fin F.S.r → E.w.W.M.F := fun i => s i • kernel_quotient_path_construction E.w.W (corrected_difference_map F i) with hb
  set c : Fin F.S.r → E.w.W.M.F := fun i => a' i ⊞₂ b i with hc
  have haN : ∀ i, is_nonpositive_on_special_set (a i) := fun i => E.ℛ.apply_satisfies (F.X.X' i) (h_main_2 i) (h_sieve_bound_4 i) (hUX' i)
  have a_exists : ∀ i, is_nonpositive_on_special_set (a' i) := fun i => E.ℛ.apply_satisfies _ (h_main_2 i) F.good_sequence_properties (u_le_u_sq i)
  have h_b_le_n : ∀ i, is_nonpositive_on_special_set (b i) := fun i => (loc_implies_of_construction (card_u_le_card_z i).1 : is_nonpositive_on_special_set (kernel_quotient_path_construction E.w.W (corrected_difference_map F i))).smul _
  have pow_le_house_pow : ∀ i, is_nonpositive_on_special_set (c i) := fun i => (E.w.toExt.norm_add_nonneg_smul).2.1 _ _ (a_exists i) (h_b_le_n i)
  have haF : ∀ i, stabilizer_of_coloring (fun ω => (corrected_difference_map F i ω, F.X.U ω i)) (a i) := fun i =>
    dense_map_preserves_approx (h_measurable_bounded i) (E.ℛ.fix (F.X.X' i) (h_main_2 i) (h_sieve_bound_4 i) (hUX' i))
  have h_all_in_f : ∀ i, stabilizer_of_coloring (fun ω => (corrected_difference_map F i ω, F.X.U ω i)) (a' i) := fun i =>
    dense_map_preserves_approx (fun ω ω' h => congrArg Prod.snd h) (E.ℛ.fix _ (h_main_2 i) F.good_sequence_properties (u_le_u_sq i))
  have hbF : ∀ i, stabilizer_of_coloring (fun ω => (corrected_difference_map F i ω, F.X.U ω i)) (b i) := fun i =>
    (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (dense_map_preserves_approx (fun ω ω' h => congrArg Prod.fst h) (W_Z_satisfies_predicate (card_u_le_card_z i).1))
  have hcF : ∀ i, stabilizer_of_coloring (fun ω => (corrected_difference_map F i ω, F.X.U ω i)) (c i) := fun i =>
    (fixed_set_of_cocycle_nonempty_closed _).1.box _ (h_all_in_f i) _ (hbF i)
  have h_indep_family_2 : (1 : ℝ) ≤ 2 * E.sc.T ^ 2 := by nlinarith
  have hrd : ∀ i (q : ℕ) [NeZero q] (X : product_finite_type → vec_mod_q E.w.D q), is_admissible_packing E.w E.sc F.m' q → uniform_random_variable X →
      norm_from_origin (E.ℛ.sieve_map_definition (F.e i) q X) ≤ 2 * E.sc.T ^ 2 := by
    intro i q _ X hq hX
    have h := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.norm_sq_bound_single E.ℛ hc1 norm_inv_two_complex_le_one (h_main_2 i) hq hX
    refine le_of_sq_le_and_one_le dist_nonneg (h.trans ?_) h_indep_family_2
    nlinarith
  have hna : ∀ i, norm_from_origin (a i) ≤ 10 * E.sc.T ^ 2 := fun i => (hrd i _ _ (h_sieve_bound_4 i) (hUX' i)).trans (by nlinarith)
  have h_le_add_eq : ∀ i, norm_from_origin (a' i) ≤ 2 * E.sc.T ^ 2 := fun i => hrd i _ _ F.good_sequence_properties (u_le_u_sq i)
  have hnb : ∀ i, norm_from_origin (b i) ≤ E.sc.T := by
    intro i
    have hq := (h_sieve_bound_4 i).2
    have hF := main_structure_spectral_character_approximation.residual_squared_equals_log_card E (corrected_difference_map F i) (card_u_le_card_z i)
    have hcard : Real.log (Fintype.card (vec_mod_q E.w.D (F.S.N i))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N i) := by
      have : (Fintype.card (vec_mod_q E.w.D (F.S.N i)) : ℝ) = ((F.S.N i : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [vec_mod_q, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    have h_kernel_bound_2 : norm_from_origin (kernel_quotient_path_construction E.w.W (corrected_difference_map F i)) ≤ E.sc.T :=
      le_of_sq_le_and_one_le dist_nonneg (by rw [hF, hcard]; exact hq) analytic_approx
    have hs1 : (s i : ℝ) ≤ 1 := by
      simp only [hs, Real.coe_toNNReal']
      refine max_le ?_ zero_le_one
      rw [div_le_one h_poly_coeff_nonneg, hA]
      exact F.filtration_bound i
    show norm_from_origin (s i • kernel_quotient_path_construction E.w.W (corrected_difference_map F i)) ≤ E.sc.T
    rw [normed_smul_metric_space.norm_smul_nnreal]
    calc (s i : ℝ) * norm_from_origin (kernel_quotient_path_construction E.w.W (corrected_difference_map F i)) ≤ 1 * E.sc.T :=
          mul_le_mul hs1 h_kernel_bound_2 dist_nonneg zero_le_one
      _ = E.sc.T := one_mul _
  have hnc : ∀ i, norm_from_origin (c i) ≤ 10 * E.sc.T ^ 2 := by
    intro i
    have h := norm_subadditive_norm_group_action_properties (E := E) (a' i) (b i)
    have := h_le_add_eq i
    have := hnb i
    show norm_from_origin (a' i ⊞₂ b i) ≤ _
    nlinarith
  have h_nb : ∀ i, norm_from_origin (b i) ≤ 10 * E.sc.T ^ 2 := fun i => (hnb i).trans (by nlinarith)
  have hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := fun i => h₁ E h_approx_condition F i
  have hd' : ∀ i, dist (a' i ⊞₂ b i) (c i) ≤ 0 := fun i => by simp [hc]
  have h1 := midpoint_norm_and_distance_bounds.product_midpoint_dist_bound E.w (fun i ω => (corrected_difference_map F i ω, F.X.U ω i)) u_maximal a b c
    (10 * E.sc.T ^ 2) (3 * (E.sc.e * E.sc.T ^ 2)) haN h_b_le_n pow_le_house_pow haF hbF hcF hna h_nb hnc hd
  have h2 := midpoint_norm_and_distance_bounds.product_midpoint_dist_bound E.w (fun i ω => (corrected_difference_map F i ω, F.X.U ω i)) u_maximal a' b c
    (10 * E.sc.T ^ 2) 0 a_exists h_b_le_n pow_le_house_pow h_all_in_f hbF hcF (fun i => (h_le_add_eq i).trans (by nlinarith)) h_nb hnc hd'
  rw [mul_zero] at h2
  have h_pow_le_pow_48 : dist (span_of_finset_pairwise Finset.univ a' ⊞₂ span_of_finset_pairwise Finset.univ b) (span_of_finset_pairwise Finset.univ c) = 0 := by
    have := sq_nonneg (dist (span_of_finset_pairwise Finset.univ a' ⊞₂ span_of_finset_pairwise Finset.univ b) (span_of_finset_pairwise Finset.univ c))
    have h3 : dist (span_of_finset_pairwise Finset.univ a' ⊞₂ span_of_finset_pairwise Finset.univ b) (span_of_finset_pairwise Finset.univ c) ^ 2 = 0 := le_antisymm h2 this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
  rw [Fintype.card_fin] at h1
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ i : Fin F.S.r, (F.σ i).toNNReal = E.A * s i := by
    intro i
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (h_sigma_exists i), Real.coe_toNNReal _ (div_nonneg (h_sigma_exists i) h_poly_coeff_nonneg.le)]
    field_simp
  have hτ : weighted_sum_of_corrected_maps F = E.A • span_of_finset_pairwise Finset.univ b := by
    rw [additive_combinatorics_sieve.scalar_mul_sum_commutes]
    unfold weighted_sum_of_corrected_maps
    congr 1
    funext i
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting i, ← smul_smul]
  have hu : F.u = E.A • span_of_finset_pairwise Finset.univ a := rfl
  have h_u_exists_3 : scaled_composite_construction F = E.A • span_of_finset_pairwise Finset.univ a' := rfl
  have hX : F.u ⊞₂ weighted_sum_of_corrected_maps F = E.A • (span_of_finset_pairwise Finset.univ a ⊞₂ span_of_finset_pairwise Finset.univ b) := by
    rw [hu, hτ, smul_dist_add]
  have hX' : scaled_composite_construction F ⊞₂ weighted_sum_of_corrected_maps F = E.A • (span_of_finset_pairwise Finset.univ a' ⊞₂ span_of_finset_pairwise Finset.univ b) := by
    rw [h_u_exists_3, hτ, smul_dist_add]
  rw [hX, hX', normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
  have distance_triangle_ineq := dist_triangle (span_of_finset_pairwise Finset.univ a ⊞₂ span_of_finset_pairwise Finset.univ b) (span_of_finset_pairwise Finset.univ c)
    (span_of_finset_pairwise Finset.univ a' ⊞₂ span_of_finset_pairwise Finset.univ b)
  rw [dist_comm (span_of_finset_pairwise Finset.univ c), h_pow_le_pow_48, add_zero] at distance_triangle_ineq
  have h0 := dist_nonneg (x := span_of_finset_pairwise Finset.univ a ⊞₂ span_of_finset_pairwise Finset.univ b) (y := span_of_finset_pairwise Finset.univ a' ⊞₂ span_of_finset_pairwise Finset.univ b)
  have hsq : dist (span_of_finset_pairwise Finset.univ a ⊞₂ span_of_finset_pairwise Finset.univ b) (span_of_finset_pairwise Finset.univ a' ⊞₂ span_of_finset_pairwise Finset.univ b) ^ 2 ≤
      dist (span_of_finset_pairwise Finset.univ a ⊞₂ span_of_finset_pairwise Finset.univ b) (span_of_finset_pairwise Finset.univ c) ^ 2 :=
    pow_le_pow_left₀ h0 distance_triangle_ineq 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hsq.trans h1) (sq_nonneg _)

end shifted_evaluation_bounds

open shifted_evaluation_bounds in
theorem step_shift_composition (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point (F.u ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point (corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := shifted_evaluation_bounds.dist_xi_zeta_bound (L := L)
  obtain ⟨c₂, h₂⟩ := main_structure_spectral_character_approximation.exists_uniform_residual_bound (L := L)
  refine ⟨0, c₁ + c₂ + 2 * k + 10, ?_⟩
  intro E hE F _
  have hd := h₁ E (hE.mono (by omega)) F
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.weighted_step_function F.v) (F.X.X 0) F.existence_of_threshold_c_top (base_point_satisfies_property F)
  obtain ⟨hcR, hZc, -⟩ := hE
  set x := F.u ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F with hx
  set x' := corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F with hx'
  have hb := b_triangle_inequality E F.B x x'
  have h_val_ideal : dist x.is_rat_of x'.is_rat_of ≤ dist x x' := entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (additive_combinatorics_sieve.Field.metric_distance_parallelogram_law.trivial_sub_count_one E.w.tomasking_structure) x x'
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := by linarith
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [main_structure_spectral_character_approximation.A, Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le h_z_nonneg.le)]
  have h_set_eq_2 : E.Z ^ (2 * k + 4) ≤ E.sc.T := (pow_le_pow_right₀ jac_det_field (by omega)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ jac_det_field (by omega)).trans h_set_eq_2
  have hr : (F.S.r : ℝ) ≤ E.sc.T := by
    rw [F.r_eq]; exact ((Nat.cast_le.2 F.r_le).trans F.m_le_z_2).trans hZT
  have he0 : 0 < E.sc.e := E.sc.chain_edge_lengths_positive
  have he : E.sc.e * E.sc.T ^ 8 ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have h2 : E.sc.T ^ 8 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx (by omega)
    calc E.sc.e * E.sc.T ^ 8 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin F.B := dist_nonneg
  have hnB : norm_from_origin F.B ≤ E.Z := (pow_le_pow_iff_left₀ quadratic_form_real_part_nonnegativity h_z_nonneg.le two_ne_zero).1 hB
  set D := dist x x' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have local_cont_diff_congruence_2 : D ^ 2 ≤ (E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4) := by
    calc D ^ 2 ≤ _ := hd
      _ = _ := by rw [hA]; ring
  have h2 : 2 * norm_from_origin F.B * dist x.is_rat_of x'.is_rat_of ≤ 2 * E.Z * D := by
    have := mul_le_mul hnB h_val_ideal dist_nonneg h_z_nonneg.le
    nlinarith
  have hM : 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤ 1 := by
    have sc_t_sq_ge_960 : (960 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
    calc 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤
          E.sc.T ^ 2 * E.sc.T * E.sc.T * E.sc.e * E.sc.T ^ 4 := by gcongr
      _ = E.sc.e * E.sc.T ^ 8 := by ring
      _ ≤ 1 := he
  have h3 : 2 * E.Z * D ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    set w := (E.Z ^ k)⁻¹ with hw
    have hw0 : 0 < w := by positivity
    have aeval_eq_x : (E.Z ^ k) ^ 2 * w ^ 2 = 1 := by
      rw [← mul_pow, hw, mul_inv_cancel₀ (by positivity), one_pow]
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    calc (2 * E.Z * D) ^ 2 = 4 * E.Z ^ 2 * D ^ 2 := by ring
      _ ≤ 4 * E.Z ^ 2 * ((E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4)) := by gcongr
      _ = E.g.β ^ 2 * (960 * ((E.Z ^ k) ^ 2 * E.Z ^ 4) * F.S.r * E.sc.e * E.sc.T ^ 4) * w ^ 2 := by
        linear_combination (-(960 * E.g.β ^ 2 * E.Z ^ 4 * F.S.r * E.sc.e * E.sc.T ^ 4)) * aeval_eq_x
      _ ≤ E.g.β ^ 2 * 1 * w ^ 2 := by
        gcongr
        rw [show (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) by ring]
        exact hM
      _ = (E.g.β * w) ^ 2 := by ring
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds

end
