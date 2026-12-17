module

public import Proofs.combined_shifted_map_entropy
public import Proofs.decomposition_approximation
public import Proofs.binary_op_additivity
public import Proofs.smoothed_dist_bounds
public import Proofs.independent_sum_decompose
public import Proofs.convex_sum_pairing_bounds
public import Proofs.quotient_seminorm_projection
public import Proofs.normed_cone_structure
public import Proofs.independent_family_isomorphism
public import Proofs.independent_family_props

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.approximation_decomposition_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace negligibility_transfer

theorem neighborhood_transfer (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {Γ Δ : Type} {Y : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : measurable_wrt Y Z)
    {y : w.W.M.F} (hy : stabilizer_of_coloring Y y) : stabilizer_of_coloring Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem zero_is_negligible (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) : is_nonpositive_on_special_set (0 : w.W.M.F) := by
  have h0 : is_nonpositive_on_special_set (kernel_quotient_path_construction w.W (fun _ : product_finite_type => ())) := loc_implies_of_construction ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.norm_add_nonneg_smul).2.2 0 _ h0
  rwa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at this

theorem finite_sum_negligible (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, is_nonpositive_on_special_set (u i)) :
    is_nonpositive_on_special_set (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => exact zero_is_negligible w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.norm_add_nonneg_smul).2.1 _ _ (hu a) ih

theorem add_left_lipschitz (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : product_finite_type → Γ} {T' : product_finite_type → Δ}
    (hT : uniform_random_variable (shifted_pair T T')) {a b r : w.W.M.F} (ha : stabilizer_of_coloring T a) (hb : stabilizer_of_coloring T b) (hr : stabilizer_of_coloring T' r) (haN : is_nonpositive_on_special_set a)
    (h_b_le_n : is_nonpositive_on_special_set b) (hrN : is_nonpositive_on_special_set r) : dist (a ⊞₂ r) (b ⊞₂ r) = dist a b := by
  have h1 := (binary_op_additivity w hT ha hb hr hr haN h_b_le_n hrN hrN).2
  have h2 := (binary_op_additivity w hT ha ha hr hr haN haN hrN hrN).2
  have h3 := (binary_op_additivity w hT hb hb hr hr h_b_le_n h_b_le_n hrN hrN).2
  have e1 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure (a ⊞₂ r) (b ⊞₂ r)
  have e2 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure a b
  have i_two_ge_one := normed_smul_metric_space.norm_sq_eq_sq_norm (a ⊞₂ r)
  have alpha_plus_three_le_two_pow_i_two := normed_smul_metric_space.norm_sq_eq_sq_norm (b ⊞₂ r)
  have index_type_d_lower_bound_one := normed_smul_metric_space.norm_sq_eq_sq_norm a
  have k_times_index_type_d_bounded_by := normed_smul_metric_space.norm_sq_eq_sq_norm b
  have hsq : dist (a ⊞₂ r) (b ⊞₂ r) ^ 2 = dist a b ^ 2 := by linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq

end negligibility_transfer

open negligibility_transfer

theorem move : ∀ infinite_place_coefficient_data : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (Θ : ι → bounded_measurable_function L) (s : ℝ), (∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      dist (E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle)
        (E.A • (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁) ⊞₂
          (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
            (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle))) ≤ 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
  intro infinite_place_coefficient_data
  refine ⟨infinite_place_coefficient_data + 1, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF Θ s h_main_implication_2 hΘ hsA h_graded_ring_cond k₁
  obtain ⟨hU, h_k_upper_2⟩ := sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF
  obtain ⟨h_measurable_coords, hpr, -⟩ := h_k_upper_2 k₁
  obtain ⟨hm1, witt_map_eq, forall_m_in_finset_icc, -, -, l_maps_to_zero, -, h_sieve_bound_4, h_tau_result, -, -, -⟩ := hF
  set b₀ := block_diagonal_matrix_house_bound_infrastructure k₁ with hb₀
  set integer_monoid_algebra : product_finite_type → κ → vec_mod_q E.w.D q := fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o with center_support_prop
  set T : product_finite_type → vec_mod_q E.w.D q' × (κ → vec_mod_q E.w.D q) := shifted_pair (full_theorem_hypotheses_bundle b₀) integer_monoid_algebra with hT
  set T' : product_finite_type → {b // b ≠ b₀} → vec_mod_q E.w.D q' := fun o b => full_theorem_hypotheses_bundle b.1 o with hT'
  have h_proper_analytic_40 : uniform_random_variable (shifted_pair T T') := by
    let e : (ι → vec_mod_q E.w.D q') × (κ → vec_mod_q E.w.D q) ≃
        (vec_mod_q E.w.D q' × (κ → vec_mod_q E.w.D q)) × ({b // b ≠ b₀} → vec_mod_q E.w.D q') :=
      { toFun := fun p => ((p.1 b₀, p.2), fun b => p.1 b.1)
        invFun := fun r => (fun b => if h : b = b₀ then r.1.1 else r.2 ⟨b, h⟩, r.1.2)
        left_inv := fun p => by
          refine Prod.ext (funext fun b => ?_) rfl
          by_cases h : b = b₀
          · subst h; simp
          · simp [h]
        right_inv := fun r => by
          refine Prod.ext (Prod.ext (by simp) rfl) (funext fun b => ?_)
          simp [b.2] }
    exact independent_family_measure.indep_equiv_map hU e
  have hUT : uniform_random_variable T := uniform_random_variable.fst_2 h_proper_analytic_40
  have hUT' : uniform_random_variable T' := uniform_random_variable.snd h_proper_analytic_40
  have h_proper_analytic_4 : uniform_random_variable (full_theorem_hypotheses_bundle b₀) := uniform_random_variable.fst_2 hUT
  have card_u_le_card_z : uniform_random_variable integer_monoid_algebra := uniform_random_variable.snd hUT
  have h_proper_analytic_19 : uniform_random_variable (fun o b => full_theorem_hypotheses_bundle b o) := uniform_random_variable.fst_2 hU
  have b_in_k0 : ∀ b, uniform_random_variable (full_theorem_hypotheses_bundle b) := fun b => uniform_random_variable.stab_one h_proper_analytic_19 b
  have h_analytic_data : uniform_random_variable (fun o k => X k o) := uniform_random_variable.fst_2 forall_m_in_finset_icc
  have proper_analytic_6 : uniform_random_variable (X k₁) := (indep_pi_iff.1 h_analytic_data).1 k₁
  have hmn : m ≤ E.sc.n := by exact_mod_cast witt_map_eq.trans E.z_le_sc_n
  have h_main_2 : ∀ b, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_main_implication_2 b⟩
  have hfB : measurable_wrt (full_theorem_hypotheses_bundle b₀) T := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    exact h1
  have h_linear_indep : measurable_wrt integer_monoid_algebra T := by
    intro ω ω' h
    have h1 := congrArg Prod.snd h
    exact h1
  have hfK : measurable_wrt (X k₁) T := by
    intro ω ω' h
    apply h_measurable_coords ω ω'
    exact Prod.ext (hfB ω ω' h) (congrFun (h_linear_indep ω ω' h) k₁)
  have hfR : ∀ b, b ≠ b₀ → measurable_wrt (full_theorem_hypotheses_bundle b) T' := fun b hb ω ω' h => congrFun h ⟨b, hb⟩
  set x := E.ℛ.sieve_map_definition (Θ b₀) q' (full_theorem_hypotheses_bundle b₀) with hx
  set y := E.ℛ.sieve_map_definition (Θ b₀) q (X k₁) with hy
  set t := (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle with ht
  set shift_erase := span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ b₀) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) with h_prod_bound
  have hxF : stabilizer_of_coloring T x := neighborhood_transfer E.w hfB (E.ℛ.fix (full_theorem_hypotheses_bundle b₀) (h_main_2 b₀) h_tau_result h_proper_analytic_4)
  have primitive_recursive_primitive_recursive_approximation_3 : stabilizer_of_coloring T y := neighborhood_transfer E.w hfK (E.ℛ.fix (X k₁) (h_main_2 b₀) h_sieve_bound_4 proper_analytic_6)
  have h_analytic_4 : stabilizer_of_coloring T (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := neighborhood_transfer E.w h_linear_indep (W_Z_satisfies_predicate card_u_le_card_z.1)
  have htF : stabilizer_of_coloring T t := (fixed_set_of_cocycle_nonempty_closed T).1.smul _ _ h_analytic_4
  have h_linear_comb_def : stabilizer_of_coloring T' shift_erase := (fixed_set_of_cocycle_nonempty_closed T').1.span_of_finset_pairwise fun b hb =>
    neighborhood_transfer E.w (hfR b (Finset.mem_filter.1 hb).2) (E.ℛ.fix (full_theorem_hypotheses_bundle b) (h_main_2 b) h_tau_result (b_in_k0 b))
  have stabilizer_fixed_pt_16 : stabilizer_of_coloring T' (0 : E.w.W.M.F) := (fixed_set_of_cocycle_nonempty_closed T').1.zero
  have h_alpha_coord_eq : is_nonpositive_on_special_set x := E.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b₀) (h_main_2 b₀) h_tau_result h_proper_analytic_4
  have h_13 : is_nonpositive_on_special_set y := E.ℛ.apply_satisfies (X k₁) (h_main_2 b₀) h_sieve_bound_4 proper_analytic_6
  have applied_result : is_nonpositive_on_special_set t := (loc_implies_of_construction card_u_le_card_z.1 : is_nonpositive_on_special_set (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)).smul _
  have hrN : is_nonpositive_on_special_set shift_erase := finite_sum_negligible E.w _ _ fun b => E.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b) (h_main_2 b) h_tau_result (b_in_k0 b)
  have h_radius_ineq : is_nonpositive_on_special_set (0 : E.w.W.M.F) := zero_is_negligible E.w
  have hP : (x ⊞₂ shift_erase) ⊞₂ t = (x ⊞₂ t) ⊞₂ shift_erase := by
    have h := (binary_op_additivity E.w h_proper_analytic_40 hxF htF h_linear_comb_def stabilizer_fixed_pt_16 h_alpha_coord_eq applied_result hrN h_radius_ineq).1
    rwa [op_zero_right, op_zero_right] at h
  have hQ : y ⊞₂ (shift_erase ⊞₂ t) = (y ⊞₂ t) ⊞₂ shift_erase := by
    have h := (binary_op_additivity E.w h_proper_analytic_40 primitive_recursive_primitive_recursive_approximation_3 htF stabilizer_fixed_pt_16 h_linear_comb_def h_13 applied_result h_radius_ineq hrN).1
    rwa [op_zero_right, midpoint_zero_left, op_commutativity t shift_erase] at h
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [main_structure_spectral_character_approximation.A, Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le h_z_nonneg.le)]
  have h_poly_coeff_nonneg : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := beta_ne_zero.le.trans h_graded_ring_cond
  have eval2_homogeneous_scaling_compatible_embedding_lifting : s.toNNReal = E.A * (s / E.A).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ (div_nonneg hs0 h_poly_coeff_nonneg.le)]
    field_simp
  have hu : E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle = E.A • ((x ⊞₂ shift_erase) ⊞₂ t) := by
    have h_algebraic_indep : (Finset.univ : Finset ι) = insert b₀ (Finset.univ.filter fun b => b ≠ b₀) := by
      ext b; by_cases h : b = b₀ <;> simp [h]
    have hnot : b₀ ∉ Finset.univ.filter fun b => b ≠ b₀ := by simp
    have hsplit : span_of_finset_pairwise Finset.univ (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) = x ⊞₂ shift_erase := by
      rw [h_algebraic_indep]
      exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_sum_insert h_proper_analytic_19 _ (fun b => E.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b) (h_main_2 b) h_tau_result (b_in_k0 b))
        (fun b => E.ℛ.fix (full_theorem_hypotheses_bundle b) (h_main_2 b) h_tau_result (b_in_k0 b)) hnot
    rw [main_structure_spectral_character_approximation.weighted_sum_mf, show span_of_finset_pairwise Finset.univ (fun b => E.A • E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) =
        E.A • span_of_finset_pairwise Finset.univ (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) from (additive_combinatorics_sieve.scalar_mul_sum_commutes _ _ _).symm,
      hsplit, eval2_homogeneous_scaling_compatible_embedding_lifting, ← smul_smul, smul_dist_add E.A (x ⊞₂ shift_erase) t, ht]
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have hH : H integer_monoid_algebra ≤ E.sc.T ^ 2 := by
    have h_intro_var_19 : H integer_monoid_algebra = E.entropy_bound_diophantine_approximation_main_10 κ q := by
      rw [uniform_random_variable.H card_u_le_card_z, main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    rw [h_intro_var_19]
    calc E.entropy_bound_diophantine_approximation_main_10 κ q ≤ E.Z ^ infinite_place_coefficient_data := l_maps_to_zero
      _ ≤ E.Z ^ (infinite_place_coefficient_data + 1) := pow_le_pow_right₀ jac_det_field (by omega)
      _ ≤ E.sc.T := hE.2.1
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have height_bound_6 : ∀ τ j μ, Θ b₀ τ j μ ≤ (s / E.A).toNNReal := by
    intro τ j μ
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg hs0 h_poly_coeff_nonneg.le), le_div_iff₀ h_poly_coeff_nonneg]
    linarith [hΘ b₀ τ j μ]
  have hs1 : (s / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact (div_le_one h_poly_coeff_nonneg).2 hsA
  have h_destructured_2 : probability_x (fun o => E.w.twisted_module_map 1 (X k₁) o ≠
      1 * E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b₀) o + (fun z : κ → vec_mod_q E.w.D q => lift_vec_to_O (E.w.basis_poly_term 1) (z k₁)) (integer_monoid_algebra o)) ≤
      E.sc.τ / 8 := by
    have he : (fun o => E.w.twisted_module_map 1 (X k₁) o ≠
        1 * E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b₀) o + (fun z : κ → vec_mod_q E.w.D q => lift_vec_to_O (E.w.basis_poly_term 1) (z k₁)) (integer_monoid_algebra o)) =
        (fun o => E.w.twisted_module_map 1 (X k₁) o ≠ E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b₀) o + E.w.twisted_module_map 1 (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) o) := by
      funext o
      rw [one_mul]
    rw [he]
    linarith [E.sc.tau_positive_2]
  have h_approx_cond_14 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_bound_with_smoothing_factor_three E.ℛ hc1 (h_main_2 b₀) h_tau_result h_sieve_bound_4 hUT proper_analytic_6 hH height_bound_6 hs1 1
    (Or.inl rfl) (fun z : κ → vec_mod_q E.w.D q => lift_vec_to_O (E.w.basis_poly_term 1) (z k₁)) h_destructured_2
  have h_stabilizer_fixed_11 : stabilizer_of_coloring T (x ⊞₂ t) := (fixed_set_of_cocycle_nonempty_closed T).1.box _ hxF _ htF
  have h_stabilizer_fixed_4 : stabilizer_of_coloring T (y ⊞₂ t) := (fixed_set_of_cocycle_nonempty_closed T).1.box _ primitive_recursive_primitive_recursive_approximation_3 _ htF
  have nonpos_on_special_set : is_nonpositive_on_special_set (x ⊞₂ t) := (E.w.toExt.norm_add_nonneg_smul).2.1 _ _ h_alpha_coord_eq applied_result
  have nonpos_on_special_13 : is_nonpositive_on_special_set (y ⊞₂ t) := (E.w.toExt.norm_add_nonneg_smul).2.1 _ _ h_13 applied_result
  have hd : dist ((x ⊞₂ t) ⊞₂ shift_erase) ((y ⊞₂ t) ⊞₂ shift_erase) = dist (x ⊞₂ t) (y ⊞₂ t) :=
    add_left_lipschitz E.w h_proper_analytic_40 h_stabilizer_fixed_11 h_stabilizer_fixed_4 h_linear_comb_def nonpos_on_special_set nonpos_on_special_13 hrN
  have key : dist (E.A • ((x ⊞₂ shift_erase) ⊞₂ t)) (E.A • (y ⊞₂ (shift_erase ⊞₂ t))) ≤
      3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
    rw [normed_smul_metric_space.dist_smul_eq_mul_dist_v2, hP, hQ, hd, dist_comm]
    calc (E.A : ℝ) * dist (y ⊞₂ t) (x ⊞₂ t) ≤ E.A * (3 * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul_of_nonneg_left h_approx_cond_14 E.A.coe_nonneg
      _ = 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by ring
  rw [hu]
  exact key

end spectral_character_approximation.approximation_decomposition_bounds

end
