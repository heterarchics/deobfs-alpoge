module

public import Proofs.cone_decomposition_validity
public import Proofs.sieve_weighted_measure
public import Proofs.matrix_transfer_construction
public import Proofs.cone_construction_properties
public import Proofs.finset_sum_pair_ops
public import Proofs.conditional_expectation
public import Proofs.coordinate_projection_lattice
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_rename_partition
public import Proofs.uniform_random_var_equiv
public import Proofs.rational_approximation_projection
public import Proofs.additive_comb_sieve
public import Proofs.perm_group_action_commutes
public import Proofs.major_arc_bound
public import Proofs.poly_approx_dist_bound
public import Proofs.outer_measure_lifting

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

section CharP

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem slice_preserves_goodness {F : product_finite_type → σ → ZMod (p ^ n)} (hF : uniform_random_variable F) (α : σ) : uniform_random_variable fun ω => F ω α :=
  ((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 α

private theorem monotonicity_of_entropy_bound_zeta_approximation_and_discrepancy {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α))
    (hB : ∀ α, decreasing_truncated_sequence_prop n (B α)) (hle : ∀ α m μ, A α m μ ≤ B α m μ) {F : product_finite_type → σ → ZMod (p ^ n)}
    (hF : uniform_random_variable F) {Γ : Type} {V : product_finite_type → Γ} (hV : Loc V) :
    inner_product_form (cone_module_from_family S n A F) (kernel_quotient_path_construction W V) ≤ inner_product_form (cone_module_from_family S n B F) (kernel_quotient_path_construction W V) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ α m μ, B α m μ ≤ ρ := by
    choose b hb using fun α => (hB α).2.1
    exact ⟨∑ α, b α, fun α m μ =>
      (hb α m μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  obtain ⟨I₁, hI₁⟩ := hF.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_kernel_quotient_2 : DependsOn (shifted_pair F V) ((I₁ ∪ I₂ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.span_depends_on hI₁ hI₂
  obtain ⟨C, J, nonneg_product, hC, h_nonneg_prod_3⟩ := exists_power_r_divisors (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_depends_on_9 : DependsOn C (J : Set pair_index_type_entropy_decomposition_determinant) := independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_nonneg_prod_3
  have h_indep_shifted_15 : Indep C (shifted_pair F V) := indep_of_disjoint_index_sets h_depends_on_9 h_kernel_quotient_2 nonneg_product.symm
  have hCF : Indep C F :=
    h_indep_shifted_15.mono (independent_family_measure.indep_self C) (independent_family_measure.indep_left F V)
  have h_exists_17 : Indep C V :=
    h_indep_shifted_15.mono (independent_family_measure.indep_self C) (independent_family_measure.indep_right F V)
  have h_proper_analytic_action_2 : uniform_random_variable (shifted_pair C F) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hC, hF, hCF⟩
  obtain ⟨G, h_zero_2⟩ : ∃ G : product_finite_type → σ → ZMod (p ^ n), G = fun ω => F ω - C ω := ⟨_, rfl⟩
  have galois_equivariance : uniform_random_variable (shifted_pair G C) := by
    have h := uniform_random_variable.add_shift h_proper_analytic_action_2.swap (fun c => -c)
    rw [h_zero_2]
    simpa only [sub_eq_add_neg] using h
  have h_obtained_15 : uniform_random_variable (shifted_pair C G) := galois_equivariance.swap
  have hG : uniform_random_variable G := galois_equivariance.fst_2
  have h_indep_22 : Indep G C := galois_equivariance.indep_2
  have h_indep_41 : Indep F C := hCF.symm
  have sum_equals_f : (fun ω => G ω + C ω) = F := by
    funext ω
    rw [h_zero_2]
    exact sub_add_cancel (F ω) (C ω)
  have h_sum_eq_f : (fun ω => C ω + G ω) = F := by
    funext ω
    rw [h_zero_2]
    exact add_sub_cancel (C ω) (F ω)
  have h_norm_convergence := transform_preserves_validity S hA
  have hNB := transform_preserves_validity S hB
  have nonpositive_on_cone : is_nonpositive_on_special_set (cone_module_from_family S n B G) := hNB.apply_satisfies G hG
  have h_stabilizer_fixed_pt_21 : stabilizer_of_coloring G (cone_module_from_family S n B G) := transform_output_property S hB hG
  have nonpositive_special_set : is_nonpositive_on_special_set (cone_module_from_family S n B F) := hNB.apply_satisfies F hF
  have stabilizer_fixed_point_11 : stabilizer_of_coloring F (cone_module_from_family S n B F) := transform_output_property S hB hF
  have h_height_bound_17 : stabilizer_of_coloring V (kernel_quotient_path_construction W V) := W_Z_satisfies_predicate ⟨I₂, hI₂⟩
  have h_n_ne_zero_2 : is_nonpositive_on_special_set (cone_module_from_family S n A C) := h_norm_convergence.apply_satisfies C hC
  have hfC : stabilizer_of_coloring C (cone_module_from_family S n A C) := transform_output_property S hA hC
  have h_total_deg_zero : stabilizer_of_coloring C (ρ • kernel_quotient_path_construction W C) := sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hC.1) ρ
  have hpos : 0 ≤ inner_product_form (cone_module_from_family S n B G) (kernel_quotient_path_construction W V) := by
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
    show 0 ≤ inner_product_form (kernel_quotient_path_construction W V) (span_of_finset_pairwise Finset.univ fun α => mollifier_function_construction S n (B α) fun ω => G ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (pairing_finset_sum (kernel_quotient_path_construction W V) Finset.univ _)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
    exact S_P_pos S (hB α) (slice_preserves_goodness hG α) (h_height_bound_17.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ⟨I₂, hI₂⟩)
  have h1 : inner_product_form (cone_module_from_family S n A F) (kernel_quotient_path_construction W V) ≤ inner_product_form (cone_module_from_family S n A F ⊞₂ cone_module_from_family S n B G) (kernel_quotient_path_construction W V) := by
    have hb := normed_smul_metric_space.additive_pairing (kernel_quotient_path_construction W V) (cone_module_from_family S n A F) (cone_module_from_family S n B G)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (cone_module_from_family S n A F), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (cone_module_from_family S n B G),
      normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V)] at hb
    linarith
  have h2 : cone_module_from_family S n A F ⊞₂ cone_module_from_family S n B G = cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B G := by
    have h := cone_monotone_in_A S hA hB (fun α i μ _ => hle α i μ) C G h_obtained_15
    rw [h_sum_eq_f] at h
    exact h
  have h0 : inner_product_form (ρ • kernel_quotient_path_construction W C) (kernel_quotient_path_construction W V) = 0 :=
    inner_indep_families_zero h_exists_17 (is_nonpositive_on_special_set.smul (loc_implies_of_construction hC.1) ρ) h_total_deg_zero h_height_bound_17
  have h3 : inner_product_form (cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B G) (kernel_quotient_path_construction W V) ≤
      inner_product_form ((cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B G) ⊞₂ ρ • kernel_quotient_path_construction W C) (kernel_quotient_path_construction W V) := by
    have hb := normed_smul_metric_space.additive_pairing (kernel_quotient_path_construction W V) (cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B G) (ρ • kernel_quotient_path_construction W C)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B G), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (ρ • kernel_quotient_path_construction W C),
      normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V)] at hb
    linarith
  have e1 : (cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B G) ⊞₂ ρ • kernel_quotient_path_construction W C =
      cone_module_from_family S n A C ⊞₂ (cone_module_from_family S n B G ⊞₂ ρ • kernel_quotient_path_construction W C) := by
    rw [normed_smul_metric_space.op_commutativity (cone_module_from_family S n A C) (cone_module_from_family S n B G), ← (dist_add_indep_eq h_indep_22 nonpositive_on_cone h_stabilizer_fixed_pt_21 hfC h_total_deg_zero).2]
    exact sieve_projection_bounds.indep_mixture_commutativity h_indep_22 nonpositive_on_cone h_stabilizer_fixed_pt_21 hfC h_total_deg_zero
  have e2 : cone_module_from_family S n B G ⊞₂ ρ • kernel_quotient_path_construction W C = cone_module_from_family S n B F ⊞₂ ρ • kernel_quotient_path_construction W C := by
    have h := cone_bounded_by_scalar_cone_evaluation_decomposition_2 S hB (fun α μ _ => hρ α 0 μ) G C galois_equivariance
    rw [sum_equals_f] at h
    exact h.symm
  have eval_rename_sum_inr_eq_aeval_map : cone_module_from_family S n A C ⊞₂ (cone_module_from_family S n B F ⊞₂ ρ • kernel_quotient_path_construction W C) =
      cone_module_from_family S n B F ⊞₂ (cone_module_from_family S n A C ⊞₂ ρ • kernel_quotient_path_construction W C) :=
    (sieve_projection_bounds.indep_mixture_commutativity h_indep_41 nonpositive_special_set stabilizer_fixed_point_11 hfC h_total_deg_zero).symm
  have h_obtain_5 : kernel_quotient_path_construction W C = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J) :=
    (partition_block.Is.top h_nonneg_prod_3).symm.trans
      (partition_block.Is.top ((independent_family_measure.is_iff_ker_eq_independent_family_measure_3).2 (ker_indicator_eq_partition J)))
  have hX : is_nonpositive_on_special_set (cone_module_from_family S n A C ⊞₂ ρ • kernel_quotient_path_construction W C) := by
    have hk := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via (W := W) (hfC.indep_implies_determined h_depends_on_9)
    have h_renaming_stab_bounds : exists_renaming_stabilizer_probabilistic_independence_bounds_3 (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) :=
      ⟨J, (W_Z_satisfies_predicate (independent_family_measure.reindex_is_local J)).indep_implies_determined (independent_family_measure.depends_on_projection J)⟩
    have h := (normed_add_smul_orthogonal_both (pairing_holds J) ⟨loc_implies_of_construction (independent_family_measure.reindex_is_local J), h_renaming_stab_bounds⟩
      ⟨coordinate_projection_support.indexed_family_is_closed J, ⟨J, coordinate_projection_support.indexed_family_in_target_set J⟩⟩ h_n_ne_zero_2 hk ρ).1
    rw [h_obtain_5]
    exact h
  have stabilizer_sum_mem : stabilizer_of_coloring C (cone_module_from_family S n A C ⊞₂ ρ • kernel_quotient_path_construction W C) := sieve_projection_bounds.indep_add_mem hfC h_total_deg_zero
  have h5 : inner_product_form (cone_module_from_family S n B F ⊞₂ (cone_module_from_family S n A C ⊞₂ ρ • kernel_quotient_path_construction W C)) (kernel_quotient_path_construction W V) = inner_product_form (cone_module_from_family S n B F) (kernel_quotient_path_construction W V) := by
    rw [normed_smul_metric_space.op_commutativity]
    exact modular_pair_constructions.indep_add_left_cancels h_indep_shifted_15 hX stabilizer_sum_mem (stabilizer_fixed_point_11.mono (independent_family_measure.indep_left F V))
      (h_height_bound_17.mono (independent_family_measure.indep_right F V))
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, h5] at h3
  rw [h2] at h1
  linarith

theorem matrix_transform_entropy_bound {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α))
    (hs : decreasing_truncated_sequence_prop n s) (hle : ∀ α m μ, a α m μ ≤ s m μ) (g : Matrix σ σ ℤ)
    (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) {Γ : Type}
    {V : product_finite_type → Γ} (hV : Loc V) :
    inner_product_form (cone_module_from_family S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (kernel_quotient_path_construction W V) ≤
      inner_product_form (cone_module_from_family S n (fun _ => s) E) (kernel_quotient_path_construction W V) := by
  have det_bound_divisibility : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have h_det_eq_4 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [det_bound_divisibility, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  have h_mul_vec_zero : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))) := (Matrix.isUnit_iff_isUnit_det _).2 h_det_eq_4
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_det_eq_4]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_det_eq_4] }
  have h_witt_in_filter : uniform_random_variable fun ω => e (E ω) := hE.comp (equiv_is_valid e)
  have h_forall_zmod : ∀ v : σ → ZMod (p ^ n),
      spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.matrix_transfer_sieve_cone_convolution_main_constructions (fun x : Unit × σ => x.2) (h_mul_vec_zero.unit : Matrix σ σ (ZMod (p ^ n))) v =
        g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v := by
    intro v
    funext t
    simp only [spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.matrix_transfer_sieve_cone_convolution_main_constructions]
    split_ifs with h
    · have hc : h.choose.2 = t := h.choose_spec
      simp only [hc, IsUnit.unit_spec, Matrix.mulVec, dotProduct]
    · exact absurd ⟨((), t), rfl⟩ h
  have hgl := spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.invertible_matrix_transfer_cone_invariant S (κ := Unit) (e := fun x : Unit × σ => x.2)
    (fun x y h => Prod.ext (Subsingleton.elim _ _) h) (A := fun _ => s) (fun _ => hs)
    (fun _ _ _ => rfl) h_mul_vec_zero.unit hE
  simp only [h_forall_zmod] at hgl
  calc inner_product_form (cone_module_from_family S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (kernel_quotient_path_construction W V)
      ≤ inner_product_form (cone_module_from_family S n (fun _ => s) fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (kernel_quotient_path_construction W V) :=
        monotonicity_of_entropy_bound_zeta_approximation_and_discrepancy S ha (fun _ => hs) hle h_witt_in_filter hV
    _ = inner_product_form (cone_module_from_family S n (fun _ => s) E) (kernel_quotient_path_construction W V) := by rw [hgl]

end CharP

section Frame

private theorem matrix_action_preserves_goodness {p : ℕ} [Fact p.Prime] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (g : Matrix σ σ ℤ) (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    uniform_random_variable fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω := by
  have det_bound_divisibility : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have h_det_eq_4 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [det_bound_divisibility, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_det_eq_4]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_det_eq_4] }
  exact hE.comp (equiv_is_valid e)

end Frame

section Rat

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ]

theorem approximate_transform_entropy_bound {sc : sieve_parameter_context} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (hle : ∀ α m μ, a α m μ ≤ s m μ)
    (J : ∀ α, w.field_sieve_data sc (q' α) (a α)) (J' : ∀ α, w.field_sieve_data sc (q α) s) (g : Matrix σ σ ℤ)
    (integer_primitive : ∀ P ∈ sc.ω.S, IsUnit ((g.det : ℤ) : ZMod (P : ℕ))) {X : ∀ α, product_finite_type → ZMod (q α)}
    {X' : ∀ α, product_finite_type → ZMod (q' α)} (hX : uniform_random_variable fun ω α => X α ω) (hX' : uniform_random_variable fun ω α => X' α ω)
    (h_idempotent_eq : ∀ α, probability_x (fun ω => lift_vec_to_O (X' α) ω ≠ ∑ β, g α β * lift_vec_to_O (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : product_finite_type → Γ}
    (hV : Loc V) (special_repr_impl : H V ≤ sc.T) :
    inner_product_form (w.multi_sieve_apply J X') (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ≤
      inner_product_form (w.multi_sieve_apply J' X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) + 1000 * sc.e * sc.T * Fintype.card σ := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h1 : w.multi_sieve_apply J X' = 0 := by
      unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply span_of_finset_pairwise
      simp [Finset.univ_eq_empty]
    have h2 : w.multi_sieve_apply J' X = 0 := by
      unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply span_of_finset_pairwise
      simp [Finset.univ_eq_empty]
    rw [h1, h2]
    simp
  obtain ⟨α₀⟩ := hσ
  have hs : decreasing_truncated_sequence_prop sc.n s := (J' α₀).iterative_join
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have sqrt_sq_eq : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have t_positive : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_mul_le_26 : 1 ≤ √sc.T := by nlinarith only [sqrt_sq_eq, t_positive, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_mul_le_26, t_positive, sqrt_sq_eq]
  have h_norm_sq_eq_h : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ^ 2 = H V := norm_sq_W_eq_H hV
  have symplectic_denominator_bound_polynomial : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) := norm_nonneg_normed_cone_structure_3 _
  have bounded_integer_matrix_span : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ≤ √sc.T := by nlinarith only [h_norm_sq_eq_h, special_repr_impl, sqrt_sq_eq, symplectic_denominator_bound_polynomial, t_positive]
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨δ, h_delta_def⟩ : ∃ d : ℝ, d = 66 * (Fintype.card σ : ℝ) * sc.e * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) :=
    ⟨_, rfl⟩
  have hδ : 0 ≤ δ := by rw [h_delta_def]; positivity
  have hA := spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds.dist_bound_for_polynomial_approximation w J hX' hN
  have hB := spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds.dist_bound_for_polynomial_approximation w J' hX hN
  have hP : sc.ω.weight_exception_sum_bound (1 / 4) fun P =>
      ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun ω α => E α ω) →
        (∀ α, probability_x (fun ω => E α ω ≠ slice_by_fixed_q _ (lift_vec_to_O (X α)) ω) ≤ sc.τ) →
        inner_product_form (w.A.field_map P (w.multi_sieve_apply J X')) (kernel_quotient_path_construction (w.A.res P) V) ≤
          1 * inner_product_form (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n s (E α)) (kernel_quotient_path_construction (w.A.res P) V) + δ := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hA hB) (by norm_num) ?_
    rintro P h_weighted_homog_sum ⟨shift_span_pair_third, theta_in_nonunits⟩ E trunc_error_bound sorted_enumeration_tail
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
    obtain ⟨Ê, h_prob_indep_18, h_error_bound, h_lift_error⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds.lifting_modular_vectors_with_error g h_weighted_homog_sum hX h_idempotent_eq hq
    obtain ⟨G, hG⟩ : ∃ G : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
        G = fun α ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) α := ⟨_, rfl⟩
    have h_unipotent_radical_subgroup : uniform_random_variable fun ω α => G α ω := by
      rw [hG]
      exact matrix_action_preserves_goodness g (integer_primitive P h_weighted_homog_sum) h_prob_indep_18
    have const_fn_bound : ∀ α, probability_x (fun ω => G α ω ≠ slice_by_fixed_q _ (lift_vec_to_O (X' α)) ω) ≤ sc.τ := by
      rw [hG]
      exact h_lift_error
    have prob_mismatch_bound : ∀ α, probability_x (fun ω => Ê α ω ≠ slice_by_fixed_q _ (lift_vec_to_O (X α)) ω) ≤ sc.τ := fun α =>
      (h_error_bound α).trans (by linarith)
    have d1 := shift_span_pair_third G h_unipotent_radical_subgroup const_fn_bound
    have d2 := theta_in_nonunits Ê h_prob_indep_18 prob_mismatch_bound
    have d3 := theta_in_nonunits E trunc_error_bound sorted_enumeration_tail
    have hrf : w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) = kernel_quotient_path_construction (w.A.res P) V := projection_commutes_with_local_section P hV
    have h_norm_eq : norm_from_origin (kernel_quotient_path_construction (w.A.res P) V) = norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) := by
      rw [← hrf, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
    have hermitian_matrix_eq : (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a α) (G α)) =
        (w.core P).core_morphism_map (cone_module_from_family (w.sys P h7) sc.n a fun ω =>
          g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) := by
      rw [hG]
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7, cone_module_from_family, additive_combinatorics_sieve.core_linear_map]
    have imag_lower_bound : (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n s (Ê α)) =
        (w.core P).core_morphism_map (cone_module_from_family (w.sys P h7) sc.n (fun _ => s) fun ω β => Ê β ω) := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7, cone_module_from_family, additive_combinatorics_sieve.core_linear_map]
    have hmono := matrix_transform_entropy_bound (w.sys P h7) (fun α => (J α).iterative_join) hs hle g (integer_primitive P h_weighted_homog_sum) h_prob_indep_18 hV
    have h_finrank_mono : inner_product_form (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a α) (G α)) (kernel_quotient_path_construction (w.A.res P) V) ≤
        inner_product_form (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n s (Ê α)) (kernel_quotient_path_construction (w.A.res P) V) := by
      rw [hermitian_matrix_eq, imag_lower_bound, ← (w.core P).localized_construction hV, ((w.core P).embedding_preserves_gram_and_norm _ _).1, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
      exact hmono
    have L : ∀ x y : (w.A.res P).M.F, inner_product_form x (kernel_quotient_path_construction (w.A.res P) V) ≤
        inner_product_form y (kernel_quotient_path_construction (w.A.res P) V) + norm_from_origin (kernel_quotient_path_construction (w.A.res P) V) * dist x y := fun x y => by
      have h1 := inner_lipschitz_in_second_arg (kernel_quotient_path_construction (w.A.res P) V) x y
      rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction (w.A.res P) V), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction (w.A.res P) V)] at h1
      exact sub_le_iff_le_add'.mp h1
    have l1 := L (w.A.field_map P (w.multi_sieve_apply J X')) (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a α) (G α))
    have choice_q_H_pi_bound := L (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n s (Ê α)) (w.A.field_map P (w.multi_sieve_apply J' X))
    have choice_H_pi_plus_terms_le_2T := L (w.A.field_map P (w.multi_sieve_apply J' X)) (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n s (E α))
    rw [h_norm_eq] at l1 choice_q_H_pi_bound choice_H_pi_plus_terms_le_2T
    rw [dist_comm] at choice_q_H_pi_bound
    have m1 := mul_le_mul_of_nonneg_left d1 symplectic_denominator_bound_polynomial
    have double_poly_map := mul_le_mul_of_nonneg_left d2 symplectic_denominator_bound_polynomial
    have implication_chain_3 := mul_le_mul_of_nonneg_left d3 symplectic_denominator_bound_polynomial
    rw [h_delta_def]
    nlinarith only [l1, choice_q_H_pi_bound, choice_H_pi_plus_terms_le_2T, m1, double_poly_map, implication_chain_3, h_finrank_mono]
  have key := spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds.major_arc_bound_outer_measure_approximation_bounds w J' hX hq hN hV special_repr_impl (w.multi_sieve_apply J X') zero_le_one hδ hP
  have hb : (Fintype.card σ : ℝ) * sc.e * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ≤ (Fintype.card σ : ℝ) * sc.e * sc.T :=
    mul_le_mul_of_nonneg_left (bounded_integer_matrix_span.trans hsq) (by positivity)
  have hp : 0 ≤ sc.e * sc.T * (Fintype.card σ : ℝ) := by positivity
  rw [h_delta_def] at key
  nlinarith only [key, hb, hp]

end Rat

end spectral_character_approximation.jacobian_chart_compatibility_lifting
