module

public import Proofs.combined_shifted_map_entropy
public import Proofs.galois_field_decomposition
public import Proofs.symmetric_approximation_bound
public import Proofs.good_approximation_existence
public import Proofs.diophantine_approximation_stability
public import Proofs.valuation_linear_bound
public import Proofs.decomposition_approximation
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_family_props
public import Proofs.convex_finsum_properties

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.approximation_decomposition_bounds.valuation_difference_bounds.uniform_exponent_and_approximation_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_error_bound_galois_average_bounds : ∀ infinite_place_coefficient_data k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (r : ℕ) (Θ : ι → bounded_measurable_function L) (s : ℝ), (∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) → (∀ b, E.closeness_condition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.good_norm_condition m r q → E.good_norm_condition m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁))) (E.S.residual_map (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
                          (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)) ≤ (E.Z ^ k)⁻¹ := by
  intro infinite_place_coefficient_data k
  obtain ⟨k', c₁, h₁⟩ := main_structure_spectral_character_approximation.main_approximation_theorem_diophantine_approximation_main_10 (L := L) (infinite_place_coefficient_data + 2) k
  obtain ⟨c₂, h₂⟩ := approximation_decomposition_bounds.existence_of_good_approximation_approximation_decomposition_bounds (L := L) infinite_place_coefficient_data
  obtain ⟨c₃, h₃⟩ := main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) infinite_place_coefficient_data
  obtain ⟨c₄, h₄⟩ := valuation_difference_bounds.filtration_convolution_bound (L := L) infinite_place_coefficient_data
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF r Θ s h_main_implication_2 val_approximation hS hS' hr hsA _ k₁
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_e4_ne_zero : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have vars_subset_s := approximation_decomposition_bounds.sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF
  obtain ⟨Ê, h_e_exists, h_hat_e⟩ := h₂ E h_prob_indep_bound_5 block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF r hS' k₁
  obtain ⟨hm1, witt_map_eq, hU, hι, -, h_bounded_scaling_eq, -, h_a_le_bound, h_witt_cong, -, -, -⟩ := id hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast witt_map_eq.trans E.z_le_sc_n
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have one_le_exp_beta : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) E.beta_T_bounds.1.2.2.2.1
  have h_poly_coeff_nonneg : (0 : ℝ) < (E.A : ℝ) := by
    rw [main_structure_spectral_character_approximation.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) h_z_nonneg.le)]
    exact mul_pos (by linarith) h_z_nonneg
  have param_size_degree_bound : E.parameter_size_constraints_complexity_degree_bounds m (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q := ⟨hm1, hmn, witt_map_eq, h_main_implication_2 _, h_a_le_bound⟩
  have param_size_bounds_5 : ∀ b, E.parameter_size_constraints_complexity_degree_bounds m (Θ b) q' := fun b => ⟨hm1, hmn, witt_map_eq, h_main_implication_2 b, h_witt_cong⟩
  have exp_lower_bound : ∀ b, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_main_implication_2 b⟩
  have h_degree_cond := h₄ E h_e4_ne_zero block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF Θ s h_main_implication_2 hsA (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) k₁ param_size_degree_bound
  have hUX : uniform_random_variable (fun o k => X k o) :=
    independent_family_measure.indep_fst (E := fun o k => X k o) (E' := fun o b => full_theorem_hypotheses_bundle b o) hU
  have h_proper_analytic_19 : uniform_random_variable (fun o b => full_theorem_hypotheses_bundle b o) :=
    independent_family_measure.pair_independent_snd (E := fun o k => X k o) (E' := fun o b => full_theorem_hypotheses_bundle b o) hU
  have four_k_eq : uniform_random_variable (X k₁) := (indep_pi_iff.mp hUX).1 k₁
  obtain ⟨h_witness_59, pairing_le_b⟩ := (indep_pi_iff (E := fun b => full_theorem_hypotheses_bundle b)).1 h_proper_analytic_19
  have h_val_bound_6 : uniform_random_variable (fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) :=
    independent_family_measure.pair_independent_snd (E := fun o b => full_theorem_hypotheses_bundle b o) (E' := fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) vars_subset_s.1
  set V : product_finite_type → (κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁} → vec_mod_q E.w.D q') :=
    fun o => ((fun k' => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k' o), fun b => full_theorem_hypotheses_bundle b.1 o) with h_eval_2
  let C_eps_plus_T_pow_plus_r2_term_plus_exp : vec_mod_q E.w.D q ≃ (Unit → vec_mod_q E.w.D q) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  have left_kernel_of_one_minus_eps : uniform_random_variable (fun o (_ : Unit) => X k₁ o) := independent_family_measure.indep_equiv_map four_k_eq C_eps_plus_T_pow_plus_r2_term_plus_exp
  let equiv_pair : vec_mod_q E.w.D (E.P ^ r) × ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁} → vec_mod_q E.w.D q')) ≃
      (Unit → vec_mod_q E.w.D (E.P ^ r)) × ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁} → vec_mod_q E.w.D q')) :=
    Equiv.prodCongr
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl } (Equiv.refl _)
  have hUV : uniform_random_variable (fun o => ((fun _ : Unit => Ê o), V o)) := independent_family_measure.indep_equiv_map h_e_exists equiv_pair
  haveI := E.w.toExt.is_dense_field_ext
  obtain ⟨𝒦, hK, y_hyp, -⟩ := exists_normed_set_containing_family (W := E.w.W) pairing_le_b (x := fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b))
    (fun b => ⟨E.ℛ.apply_satisfies _ (exp_lower_bound b) h_witt_cong (h_witness_59 b), E.ℛ.fix _ (exp_lower_bound b) h_witt_cong (h_witness_59 b)⟩)
  have is_unit_preserved_under_ring_map : (Finset.univ : Finset {b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁}).map (Function.Embedding.subtype _) =
      Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁ := by
    ext b; simp
  have hsub : span_of_finset_pairwise (Finset.univ : Finset {b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁}) (fun i => E.ℛ.sieve_map_definition (Θ i.1) q' (full_theorem_hypotheses_bundle i.1)) =
      span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) := by
    rw [← is_unit_preserved_under_ring_map, convex_finset_sum_and_digit_independence.sum_embedding_map hK (Function.Embedding.subtype _) (fun i _ => y_hyp _)]
    rfl
  have hcard : Real.log (Fintype.card (κ → vec_mod_q E.w.D q)) = E.entropy_bound_diophantine_approximation_main_10 κ q := by
    rw [spectral_character_approximation.main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have height_log_bound : Real.log (Fintype.card (κ → vec_mod_q E.w.D q)) ≤ E.Z ^ infinite_place_coefficient_data := hcard.trans_le h_bounded_scaling_eq
  have h_card_bound_29 : (Fintype.card {b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁} : ℝ) ≤ E.Z ^ infinite_place_coefficient_data :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hι
  have height_eq_one_when_in_ring : (s / (E.A : ℝ)).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one h_poly_coeff_nonneg).2 hsA)
  have h_t_apply : E.stewart_theorem_identity (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
      (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := by
    have h := h₃ E w_unipotent (ν := {b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁}) (μ := Unit) m (fun b => Θ b.1) (fun _ => q')
      (fun b => full_theorem_hypotheses_bundle b.1) (fun _ => κ → vec_mod_q E.w.D q) (fun _ o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) (fun _ => 1)
      (fun _ => (s / (E.A : ℝ)).toNNReal) h_card_bound_29
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ jac_det_field)
      (fun b => param_size_bounds_5 b.1) (fun b => h_witness_59 b.1) (fun _ => h_val_bound_6) (fun _ => height_log_bound) (fun _ => le_rfl) (fun _ => height_eq_one_when_in_ring)
    rw [← hsub]
    simpa [Finset.univ_unique, main_structure_spectral_character_approximation.combined_mf_from_families] using h
  have h_stabilizer_27 : stabilizer_of_coloring V (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
      (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := by
    have hb : stabilizer_of_coloring V (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b))) :=
      (fixed_set_of_cocycle_nonempty_closed V).1.span_of_finset_pairwise fun b hb => stabilizer_of_coloring.mono (E.ℛ.fix (full_theorem_hypotheses_bundle b) (exp_lower_bound b) h_witt_cong (h_witness_59 b)) fun ω ω' h =>
        congrFun (congrArg Prod.snd h) ⟨b, (Finset.mem_filter.1 hb).2⟩
    have hA : stabilizer_of_coloring V (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_val_bound_6.1) fun ω ω' h => congrArg Prod.fst h
    exact (fixed_set_of_cocycle_nonempty_closed V).1.box _ hb _ ((fixed_set_of_cocycle_nonempty_closed V).1.smul _ _ hA)
  have hres := h₁ E h_approx_condition (ν := Unit) m r (fun _ => Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) (fun _ => q) (fun _ => X k₁) (fun _ => Ê) V
    (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
      (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)
    (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ jac_det_field) witt_map_eq hr (fun _ => param_size_degree_bound)
    (fun _ => val_approximation _) (fun _ => hS) left_kernel_of_one_minus_eps hUV (fun _ => h_hat_e) h_t_apply h_degree_cond.2.2.2.2.2 h_stabilizer_27
  have hsum : E.product_construction_diophantine_approximation_main_10 (fun _ : Unit => Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) (fun _ => q) (fun _ => X k₁) = E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁) := by
    simp [main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, Finset.univ_unique]
  rw [hsum] at hres
  exact hres

end spectral_character_approximation.approximation_decomposition_bounds.valuation_difference_bounds.uniform_exponent_and_approximation_bounds

end
