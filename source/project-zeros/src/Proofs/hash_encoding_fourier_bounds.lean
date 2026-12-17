module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.box_character_product
public import Proofs.modular_approximation_bounds
public import Proofs.zmod_density_equidistribution
public import Proofs.density_equidistribution_bounds
public import Proofs.crt_independence
public import Proofs.convex_sum_pairing_bounds
public import Proofs.measurable_indicator_integrability
public import Proofs.independence_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.measure_hash_encoding_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

private theorem filter_measure_monotone_filter_measure_lattice {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

private theorem measure_le_sum_of_measures {ι : Type} [Fintype ι] (A : ι → product_finite_type → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold probability_x
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem measurable_map_composition_measure_hash_encoding_bounds {Γ Δ : Type} (f : Γ → Δ) (Z : product_finite_type → Γ) : measurable_wrt (fun o => f (Z o)) Z :=
  fun ω ω' h => by simp only [h]

private theorem encoding_injective_measure_hash_encoding_bounds {Pl h_pl_type σ : Type} (e : root_continuity_and_factorization Pl h_pl_type σ) : Function.Injective (pl_or_aux_to_sigma e) := by
  rintro (a | a) (b | b) h <;> simp only [pl_or_aux_to_sigma, Sum.elim_inl, Sum.elim_inr, root_continuity_and_factorization.lo] at h
  · have := e.injective h; simp only [Sum.inl.injEq, Prod.mk.injEq] at this; rw [this.1]
  · exact absurd (e.injective h) (by simp)
  · exact absurd (e.injective h) (by simp)
  · have := e.injective h; simp only [Sum.inr.injEq] at this; rw [this]

private theorem ratio_bound_eight {T : ℝ} (hT : 100 ≤ T) {k c : ℕ} (orthogonality_condition : k + 2 ≤ c) :
    2 * T * (T ^ c)⁻¹ ≤ (T ^ k)⁻¹ := by
  have analytic_approx : 1 ≤ T := by linarith
  have h_pow_pos_2 : 0 < T ^ c := by positivity
  have h_rpow_nonneg_8 : 0 < T ^ k := by positivity
  have hk : T ^ k * T ^ 2 ≤ T ^ c := by rw [← pow_add]; exact pow_le_pow_right₀ analytic_approx orthogonality_condition
  rw [← div_eq_mul_inv, div_le_iff₀ h_pow_pos_2]
  calc 2 * T ≤ T ^ 2 := by nlinarith
    _ = (T ^ k)⁻¹ * (T ^ k * T ^ 2) := by field_simp
    _ ≤ (T ^ k)⁻¹ * T ^ c := mul_le_mul_of_nonneg_left hk (by positivity)

private theorem hash_product_decomposition {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] {submodule_reindex_membership : product_finite_type → ι → ZMod m} (h_applied_2 : uniform_random_variable submodule_reindex_membership) :
    kernel_quotient_path_construction W submodule_reindex_membership = span_of_finset_pairwise Finset.univ fun x => kernel_quotient_path_construction W (fun o => submodule_reindex_membership o x) := by
  obtain ⟨hu, hI⟩ := (indep_pi_iff (E := fun x o => submodule_reindex_membership o x)).1 h_applied_2
  have h := scale_one_gives_second W hI fun x => (hu x).1
  simp only [additive_combinatorics_sieve.matrix_patch, Pi.one_apply, one_smul] at h
  exact h.symm

private theorem hash_approximation_existence {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {N' q : ι → ℕ} [∀ x, NeZero (N' x)] [∀ x, NeZero (q x)] {m : ℕ} [NeZero m]
    {p_adic_polynomial_bound_closure : product_finite_type → ∀ x, ZMod (N' x)} {closed_ball_in_X : product_finite_type → ∀ x, ZMod (q x)} (hU : uniform_random_variable (shifted_pair p_adic_polynomial_bound_closure closed_ball_in_X))
    {submodule_reindex_membership : product_finite_type → ι → ZMod m} (h_applied_2 : uniform_random_variable submodule_reindex_membership) {τ : ℝ}
    (hE : ∀ x, probability_x (fun o => submodule_reindex_membership o x ≠ ((closed_ball_in_X o x).val : ZMod m)) ≤ τ) (hm : ∀ x, m ≤ q x)
    (h₁ : ∑ x, (m : ℝ) / q x ≤ 1) (h₂ : ∑ x, (τ + (m : ℝ) / q x) ≤ 1) :
    ∃ block_index_injection : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 block_index_injection ∧ dist (kernel_quotient_path_construction W (shifted_pair p_adic_polynomial_bound_closure closed_ball_in_X)) (kernel_quotient_path_construction W submodule_reindex_membership ⊞₂ block_index_injection) ≤
      2 * sqrt_three_tau_power_plus_tau_h (∑ x, (m : ℝ) / q x) (Real.log (Fintype.card (∀ x, ZMod (q x)))) +
      2 * sqrt_three_tau_power_plus_tau_h (∑ x, (τ + (m : ℝ) / q x)) (Real.log (Fintype.card (ι → ZMod m))) := by
  obtain ⟨h_mem_z, h_bounded_2, h_support_subset_6⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨poly_map, Qh, h_adjoin_le_q, h_ae_linear, h_approx_cond_14⟩ := field_ext_pigeonhole_decoding (X := fun x o => closed_ball_in_X o x) h_bounded_2 h_mem_z.1 h_support_subset_6.symm hm
  set F : product_finite_type → ι → ZMod m := fun o x => poly_map x o with h_theta_zero_linear
  set saturation_connectedness_transfer : product_finite_type → ∀ x, Fin (q x / m) := fun o x => Qh x o with h_equivariance
  let eval_preserved_under_equivalence : (∀ x, ZMod m × Fin (q x / m)) ≃ (ι → ZMod m) × (∀ x, Fin (q x / m)) :=
    { toFun := fun f => (fun x => (f x).1, fun x => (f x).2)
      invFun := fun p x => (p.1 x, p.2 x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have affine_theta_formula : uniform_random_variable (shifted_pair F saturation_connectedness_transfer) := independent_family_measure.indep_equiv_map h_adjoin_le_q eval_preserved_under_equivalence
  have moller_column_decomposition := matrix_split_data.decomposition_distance_bound_via_entropy W h_bounded_2 affine_theta_formula h_approx_cond_14 h₁
  have h_indep_shifted : Indep p_adic_polynomial_bound_closure (shifted_pair F saturation_connectedness_transfer) :=
    h_ae_linear.symm.mono (independent_family_measure.indep_self p_adic_polynomial_bound_closure) (fun ω ω' h => congrArg (fun t => (t.2.1, t.2.2)) h)
  have indep_equivariance : Indep F saturation_connectedness_transfer := (indep_pair_iff_probabilistic_independence_bounds_3.1 affine_theta_formula).2.2
  have h_indep_shifted_12 : Indep F (shifted_pair p_adic_polynomial_bound_closure saturation_connectedness_transfer) := (Indep.associativity_x h_indep_shifted indep_equivariance).2
  have h_ey_le_n3 : Indep p_adic_polynomial_bound_closure saturation_connectedness_transfer := h_indep_shifted.mono (independent_family_measure.indep_self p_adic_polynomial_bound_closure) (independent_family_measure.indep_right F saturation_connectedness_transfer)
  have h_loc_8 : Loc (shifted_pair p_adic_polynomial_bound_closure saturation_connectedness_transfer) := (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_mem_z, independent_family_measure.pair_independent_snd affine_theta_formula, h_ey_le_n3⟩).1
  have e1 : kernel_quotient_path_construction W (shifted_pair p_adic_polynomial_bound_closure closed_ball_in_X) = kernel_quotient_path_construction W p_adic_polynomial_bound_closure ⊞₂ kernel_quotient_path_construction W closed_ball_in_X := (indep_pair_map_add_and_orthogonal (W := W) h_support_subset_6).1
  have e2 : kernel_quotient_path_construction W p_adic_polynomial_bound_closure ⊞₂ kernel_quotient_path_construction W (shifted_pair F saturation_connectedness_transfer) = kernel_quotient_path_construction W F ⊞₂ kernel_quotient_path_construction W (shifted_pair p_adic_polynomial_bound_closure saturation_connectedness_transfer) := by
    rw [← (indep_pair_map_add_and_orthogonal (W := W) h_indep_shifted).1, ← (indep_pair_map_add_and_orthogonal (W := W) h_indep_shifted_12).1]
    exact W_eq_of_mutual_equiv (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
      (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
  have hFE : probability_x (fun o => F o ≠ submodule_reindex_membership o) ≤ ∑ x, (τ + (m : ℝ) / q x) := by
    refine (filter_measure_monotone_filter_measure_lattice fun o ho => Function.ne_iff.1 ho).trans ((measure_le_sum_of_measures _).trans
      (Finset.sum_le_sum fun x _ => ?_))
    have a := matrix_split_data.triangle_inequality_discrepancy (fun o => F o x) (fun o => ((closed_ball_in_X o x).val : ZMod m)) (fun o => submodule_reindex_membership o x)
    have b : probability_x (fun o => F o x ≠ ((closed_ball_in_X o x).val : ZMod m)) ≤ (m : ℝ) / q x :=
      matrix_split_data.single_family_approximation_error_bound (Z := closed_ball_in_X) (F := F) (Q := saturation_connectedness_transfer) h_approx_cond_14 x
    have c := hE x
    linarith
  have hr : ∀ Y : product_finite_type → ι → ZMod m, (Set.range Y).ncard ≤ Fintype.card (ι → ZMod m) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have g_nonzero_tau : 0 ≤ ∑ x, (τ + (m : ℝ) / q x) := le_trans (independent_family_measure.nonneg_modular_update_probability _) hFE
  have modular_difference_expression_derivative := dist_bound_by_agreement_fraction W (independent_family_measure.indep_fst affine_theta_formula).1 h_applied_2.1 (hr F) (hr submodule_reindex_membership) g_nonzero_tau h₂ hFE
  refine ⟨kernel_quotient_path_construction W (shifted_pair p_adic_polynomial_bound_closure saturation_connectedness_transfer), stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (W_Z_satisfies_predicate (W := W) h_loc_8) h_loc_8, ?_⟩
  calc dist (kernel_quotient_path_construction W (shifted_pair p_adic_polynomial_bound_closure closed_ball_in_X)) (kernel_quotient_path_construction W submodule_reindex_membership ⊞₂ kernel_quotient_path_construction W (shifted_pair p_adic_polynomial_bound_closure saturation_connectedness_transfer))
      ≤ dist (kernel_quotient_path_construction W (shifted_pair p_adic_polynomial_bound_closure closed_ball_in_X)) (kernel_quotient_path_construction W p_adic_polynomial_bound_closure ⊞₂ kernel_quotient_path_construction W (shifted_pair F saturation_connectedness_transfer)) +
        dist (kernel_quotient_path_construction W p_adic_polynomial_bound_closure ⊞₂ kernel_quotient_path_construction W (shifted_pair F saturation_connectedness_transfer)) (kernel_quotient_path_construction W submodule_reindex_membership ⊞₂ kernel_quotient_path_construction W (shifted_pair p_adic_polynomial_bound_closure saturation_connectedness_transfer)) := dist_triangle _ _ _
    _ ≤ (dist (kernel_quotient_path_construction W p_adic_polynomial_bound_closure) (kernel_quotient_path_construction W p_adic_polynomial_bound_closure) + dist (kernel_quotient_path_construction W closed_ball_in_X) (kernel_quotient_path_construction W (shifted_pair F saturation_connectedness_transfer))) +
        (dist (kernel_quotient_path_construction W F) (kernel_quotient_path_construction W submodule_reindex_membership) + dist (kernel_quotient_path_construction W (shifted_pair p_adic_polynomial_bound_closure saturation_connectedness_transfer)) (kernel_quotient_path_construction W (shifted_pair p_adic_polynomial_bound_closure saturation_connectedness_transfer))) := by
        refine add_le_add ?_ ?_
        · rw [e1]; exact op_lipschitz _ _ _ _
        · rw [e2]; exact op_lipschitz _ _ _ _
    _ ≤ _ := by simp only [dist_self, zero_add, add_zero]; exact add_le_add moller_column_decomposition modular_difference_expression_derivative

open Classical in
theorem main_hash_finding_theorem (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      sc.ω.weight_exception_sum_bound (sc.T ^ c₁)⁻¹ fun P => ∀ (h_card_bound_8 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => zmod_shift_add (B' o) (Z o) α) →
          ∃ block_index_injection : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 block_index_injection ∧
            dist (w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')))
              ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
                (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e.lo π)))
                (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ block_index_injection)) ≤
              (sc.T ^ c₁)⁻¹ := by
  refine ⟨19 * (c₁ + 1) + 2, ?_⟩
  intro c hc w sc g sieve_card_bound h_beta_in_g Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hcs B' Z hU
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hinj := encoding_injective_measure_hash_encoding_bounds e
  set is_good_bilinear_set : product_finite_type → Box Q := fun o => zmod_shift_add (B' o) (Z o) with h_special_eigvec
  let eqv : (Box Q × Box N) ≃ (Box Q × Box N) :=
    { toFun := fun V => (zmod_shift_add V.1 V.2, V.2)
      invFun := fun V => (fun α => V.1 α - ((V.2 α).val : ZMod (Q α)), V.2)
      left_inv := fun V => Prod.ext (funext fun α => by simp [zmod_shift_add]) rfl
      right_inv := fun V => Prod.ext (funext fun α => by simp [zmod_shift_add]) rfl }
  have threshold_bound_indexing_construction : uniform_random_variable (shifted_pair is_good_bilinear_set Z) := independent_family_measure.indep_equiv_map hU eqv
  obtain ⟨-, h_mem_z, h_indep_59⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨h_bounded_2, -, h_omega_bound_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 threshold_bound_indexing_construction
  have z_l_product_formula : uniform_random_variable (zmod_from_box_at_index e Z) := is_rat_approximation_projection_norm_quasirandom_bounds.independence_preservation_under_embedding.independence_preserved_under_injection N (pl_or_aux_to_sigma e) hinj (fun β o => Z o β) h_mem_z
  have h_degree_bound_10 : uniform_random_variable (zmod_from_box_at_index e is_good_bilinear_set) := is_rat_approximation_projection_norm_quasirandom_bounds.independence_preservation_under_embedding.independence_preserved_under_injection Q (pl_or_aux_to_sigma e) hinj (fun β o => is_good_bilinear_set o β) h_bounded_2
  have indep_zmod_box : Indep (zmod_from_box_at_index e Z) (zmod_from_box_at_index e B') :=
    h_indep_59.symm.mono (fun ω ω' h => congrArg (fun z x => z (pl_or_aux_to_sigma e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (pl_or_aux_to_sigma e x)) h)
  have h_indep_zmod : Indep (zmod_from_box_at_index e Z) (zmod_from_box_at_index e is_good_bilinear_set) :=
    h_omega_bound_2.symm.mono (fun ω ω' h => congrArg (fun z x => z (pl_or_aux_to_sigma e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (pl_or_aux_to_sigma e x)) h)
  have h_measure_bound_5 : uniform_random_variable (shifted_pair (zmod_from_box_at_index e Z) (zmod_from_box_at_index e is_good_bilinear_set)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨z_l_product_formula, h_degree_bound_10, h_indep_zmod⟩
  have h_flatness_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B') =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (zmod_from_box_at_index e Z) (zmod_from_box_at_index e is_good_bilinear_set)) := by
    rw [← (indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) indep_zmod_box).1]
    refine W_eq_of_mutual_equiv ?_ ?_
    · intro ω ω' h
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [zmod_from_box_at_index, h_special_eigvec, zmod_shift_add] at e1 e2 ⊢
      rw [e1] at e2
      exact add_right_cancel e2
    · intro ω ω' h
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [zmod_from_box_at_index, h_special_eigvec, zmod_shift_add] at e1 e2 ⊢
      rw [e1, e2]
  have h_card_le_injective : (Fintype.card (Pl ⊕ h_pl_type) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Pl ⊕ h_pl_type) ≤ Fintype.card σ := Fintype.card_le_of_injective _ hinj
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hcs.card_le
    have h3 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Fintype.card (Pl ⊕ h_pl_type) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h1
      _ ≤ sc.T := h2.trans h3
  have h_scaling_factor : sc.τ ≤ (sc.T ^ c)⁻¹ := by
    have he0 := sc.chain_edge_lengths_positive
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le analytic_approx
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]; linarith [sc.linear_log_cubic_bound, (div_le_one valuation_subring_integral).mpr (show (1 : ℝ) ≤ sc.T from analytic_approx)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.tau_le_bound_2, sieve_card_bound.1.1]
  have beta_in_t : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) sieve_card_bound.2.2.2.1
    exact pow_le_pow_left₀ valuation_subring_integral.le (by nlinarith) c
  have h_log_cubed_eq_2 := ratio_bound_eight hT (show 19 * (c₁ + 1) + 2 ≤ c by omega)
  have h_pow_bound_14 : (sc.T ^ (19 * (c₁ + 1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have h_inv_nonneg_5 : 0 ≤ (sc.T ^ c)⁻¹ := by positivity
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.zero_of_all sc.ω fun P hP => hP) (by positivity) fun P hP _ => ?_
  intro h_card_bound_8 _ E hE
  have h_weighted_homog_sum := sc.scaled_component_has P hP
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
  have h_strict_witness : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0.le h_weighted_homog_sum.2 _
  have h_m_ne_zero_2 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (sc.T ^ c)⁻¹ * Q α := by
    intro α
    have hQ := hcs.q_lower_bound_4 α
    calc (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
      _ ≤ sc.Y ^ sc.n := h_strict_witness
      _ = (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * sc.T ^ c) := by field_simp
      _ ≤ (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ c) := by
          have : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_strict_witness
          gcongr
      _ ≤ (sc.T ^ c)⁻¹ * Q α := by gcongr
  have integrality_iff_real_cast : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ (sc.T ^ c)⁻¹ := fun α => by
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α)))]
    exact h_m_ne_zero_2 α
  have remainder_bound : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
    have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Q α := by nlinarith [h_m_ne_zero_2 α]
    exact_mod_cast h2
  have h_sum_bound_23 : ∑ x : Pl ⊕ h_pl_type, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (pl_or_aux_to_sigma e x) ≤ sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ h_pl_type, (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => integrality_iff_real_cast _
      _ = Fintype.card (Pl ⊕ h_pl_type) * (sc.T ^ c)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right h_card_le_injective h_inv_nonneg_5
  have h_sum_eq_3 : ∑ x : Pl ⊕ h_pl_type, (sc.τ + (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (pl_or_aux_to_sigma e x)) ≤
      2 * sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ h_pl_type, 2 * (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => by linarith [integrality_iff_real_cast (pl_or_aux_to_sigma e x)]
      _ = Fintype.card (Pl ⊕ h_pl_type) * (2 * (sc.T ^ c)⁻¹) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (2 * (sc.T ^ c)⁻¹) := mul_le_mul_of_nonneg_right h_card_le_injective (by positivity)
      _ = 2 * sc.T * (sc.T ^ c)⁻¹ := by ring
  have hs1 : sc.T * (sc.T ^ c)⁻¹ ≤ 2 * sc.T * (sc.T ^ c)⁻¹ := by nlinarith
  have trunc_error_bound := (indep_pi_iff.1 hE.1).1
  have h_applied_2 : uniform_random_variable (fun o x => E (pl_or_aux_to_sigma e x) o) :=
    is_rat_approximation_projection_norm_quasirandom_bounds.independence_preservation_under_embedding.independence_preserved_under_injection (fun _ => (P : ℕ) ^ sc.n) (pl_or_aux_to_sigma e) hinj E hE.1
  have h_poly_comb_prop : ∀ x, probability_x (fun o => (fun o x => E (pl_or_aux_to_sigma e x) o) o x ≠
      ((zmod_from_box_at_index e is_good_bilinear_set o x).val : ZMod ((P : ℕ) ^ sc.n))) ≤ sc.τ := by
    intro x
    refine le_trans (filter_measure_monotone_filter_measure_lattice ?_) (hE.2 (pl_or_aux_to_sigma e x))
    intro o ho he
    apply ho
    show E (pl_or_aux_to_sigma e x) o = _
    rw [he]
    exact Int.cast_natCast _
  obtain ⟨block_index_injection, explicit_5x5_matrix, hdist⟩ := hash_approximation_existence (w.core P).W' h_measure_bound_5 h_applied_2 h_poly_comb_prop (fun x => remainder_bound _)
    (h_sum_bound_23.trans (hs1.trans (h_log_cubed_eq_2.trans h_pow_bound_14))) (h_sum_eq_3.trans (h_log_cubed_eq_2.trans h_pow_bound_14))
  refine ⟨block_index_injection, explicit_5x5_matrix, ?_⟩
  rw [h_flatness_2, additive_combinatorics_sieve.amfm_entropy_decomposition.map_commutes_with_tower_amfm_entropy_decomposition w P h_measure_bound_5.1, ← (w.core P).localized_construction h_measure_bound_5.1, (w.core P).core_map_is_isometry.dist_eq]
  have height_product_bound_height_invariance_and_dependence : span_of_finset_pairwise Finset.univ (Sum.elim
      (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e.lo π)))
      (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) (E (e (Sum.inr i))))) =
      kernel_quotient_path_construction (w.core P).W' (fun o x => E (pl_or_aux_to_sigma e x) o) := by
    rw [hash_product_decomposition _ h_applied_2]
    congr 1
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← additive_combinatorics_sieve.approximation_error_and_energy_bounds.scalar_mult_labeling_count (w.sys P h_card_bound_8) w.rational_linear_map_integrality (trunc_error_bound (e.lo π)) 1, one_smul]; rfl
    · simp only [Sum.elim_inr]
      rw [← additive_combinatorics_sieve.approximation_error_and_energy_bounds.scalar_mult_labeling_count (w.sys P h_card_bound_8) w.rational_linear_map_integrality (trunc_error_bound (e (Sum.inr i))) 1, one_smul]; rfl
  rw [height_product_bound_height_invariance_and_dependence]
  refine hdist.trans ?_
  have h_height_bound_6 : (100 : ℝ) ≤ sc.T ^ (c₁ + 1) := le_trans hT (le_self_pow₀ analytic_approx (by omega))
  have hTS : sc.T ≤ sc.T ^ (c₁ + 1) := le_self_pow₀ analytic_approx (by omega)
  have hS0 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have h_intro_var_32 : (sc.T ^ (c₁ + 1))⁻¹ ^ 19 = (sc.T ^ (19 * (c₁ + 1)))⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm]
  have iterated_tower_bounds_2 : sc.T ^ 2 ≤ (sc.T ^ (c₁ + 1)) ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le hTS 2
  have norm_le_one_2 := (matrix_split_data.entropy_bound_by_log_and_card h_degree_bound_10 valuation_subring_integral.le (fun x => (hcs.log_q_bound_4 _).trans (by linarith)) h_card_le_injective).2
  have h_log_decomposition : Real.log ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_weighted_homog_sum.2) (Nat.cast_nonneg _)) sc.log_bound_34
  have h_infimum := (matrix_split_data.entropy_bound_by_log_and_card (q := fun _ : Pl ⊕ h_pl_type => (P : ℕ) ^ sc.n) h_applied_2 valuation_subring_integral.le (fun _ => h_log_decomposition) h_card_le_injective).2
  have from_membership := matrix_split_data.upper_bound_zmod_density_equidistribution h_height_bound_6 (Finset.sum_nonneg fun x _ => by positivity)
    (h_sum_bound_23.trans (hs1.trans (h_log_cubed_eq_2.trans h_intro_var_32.symm.le))) (Real.log_natCast_nonneg _) (norm_le_one_2.trans iterated_tower_bounds_2)
  have transfer_prop_a := matrix_split_data.upper_bound_zmod_density_equidistribution h_height_bound_6 (Finset.sum_nonneg fun x _ => by have := sc.tau_positive_2; positivity)
    (h_sum_eq_3.trans (h_log_cubed_eq_2.trans h_intro_var_32.symm.le)) (Real.log_natCast_nonneg _) (h_infimum.trans iterated_tower_bounds_2)
  have term_nairsn : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) (by positivity)
  have c6_norm_bound : (sc.T ^ (c₁ + 1))⁻¹ ^ 6 ≤ (sc.T ^ (c₁ + 1))⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hc0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  calc _ ≤ (sc.T ^ (c₁ + 1))⁻¹ ^ 6 + (sc.T ^ (c₁ + 1))⁻¹ ^ 6 := add_le_add from_membership transfer_prop_a
    _ ≤ (sc.T ^ c₁)⁻¹ := by linarith

end spectral_character_approximation.global_zeta_properties.measure_hash_encoding_bounds
