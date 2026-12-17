module
public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.tower_map_additivity
public import Proofs.approximation_transfer_2
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def crt_projection_to_first (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 + ((p.2.val : ℕ) : ZMod n)

private theorem crt_projection_surjective (n m : ℕ) [NeZero n] [NeZero m] : uniform_fiber_cardinality (crt_projection_to_first n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // crt_projection_to_first n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp [crt_projection_to_first]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [crt_projection_to_first] at h
        apply Subtype.ext
        apply Prod.ext
        · show c - ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def combined_modular_function (θ : ℝ≥0) (F : ∀ α, approximation_data_field_sieve_construction w (ZMod (q α))) (α : σ) : approximation_data_field_sieve_construction w (ZMod (q α) × ZMod (q' α)) :=
  single_step 2 Prod.fst Prod.snd
    (perturbed_element_construction θ Prod.snd (preimage_2 (crt_projection_to_first (q α) (q' α)) (crt_projection_surjective (q α) (q' α)) (F α)))

private theorem product_filtration_evaluation_agreement (θ : ℝ≥0) (F : ∀ α, approximation_data_field_sieve_construction w (ZMod (q α)))
    (V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : uniform_random_variable V) :
    (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' (approximation_data_field_sieve_construction.iInf_mem_x F))).Y V =
      (preimage_2 (pi_prod_distrib (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (matrix_word_data.equiv_is_valid _)
        (approximation_data_field_sieve_construction.iInf_mem_x (combined_modular_function θ F))).Y V := by
  have hW : uniform_random_variable fun o α => ((V o).1 α, (V o).2 α) := independent_family_measure.indep_equiv_map hV pi_prod_distrib
  obtain ⟨h_unique_2, h_surj_4⟩ := indep_pi_iff.1 hW
  have hX : uniform_random_variable fun o α => (V o).1 α := independent_family_measure.indep_fst (E' := fun o => (V o).2) hV
  have hU : uniform_random_variable fun o α => (V o).2 α := independent_family_measure.pair_independent_snd (E := fun o => (V o).1) hV
  obtain ⟨h_det_unit, h_not_in_ideal_3⟩ := indep_pi_iff.1 hX
  obtain ⟨map_cast_mul, h_indep_subset⟩ := indep_pi_iff.1 hU
  have hS : ∀ α, uniform_random_variable fun o => crt_projection_to_first (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    composition_preserves_property_predicate_height_bounds (crt_projection_surjective (q α) (q' α)) _ (h_unique_2 α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α + (((V o).2 α).val : ZMod (q α))) ∈
      zero_valued_set w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨stabilizer_of_coloring.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (crt_projection_to_first (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hu : ∀ α, kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2 α) ∈
      zero_valued_set w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨stabilizer_of_coloring.mono (W_Z_satisfies_predicate (map_cast_mul α).1) (fun ω ω' h => congrArg Prod.snd h), tow_mean_of_local_zero _ (map_cast_mul α).1⟩
  have hx : ∀ α, kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1 α) ∈
      zero_valued_set w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨stabilizer_of_coloring.mono (W_Z_satisfies_predicate (h_det_unit α).1) (fun ω ω' h => congrArg Prod.fst h), tow_mean_of_local_zero _ (h_det_unit α).1⟩
  have hC := fun α => admissible_set_property w.A (fun o => ((V o).1 α, (V o).2 α))
  have h_main_8 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) =
      span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2 α) :=
    (product_of_local_spaces w.A h_indep_subset fun α => (map_cast_mul α).1).symm
  have h_bound_114 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) =
      span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1 α) :=
    (product_of_local_spaces w.A h_not_in_ideal_3 fun α => (h_det_unit α).1).symm
  have hP : uniform_random_variable fun o => pi_prod_distrib (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)) (V o) := hW
  show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 _ = (approximation_data_field_sieve_construction.iInf_mem_x fun α => scale_tower 2 _).Y _
  rw [← product_distribution_commutes 2 _ _ hP]
  show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 _ = step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 _
  congr 1
  show ((span_of_finset_pairwise Finset.univ (fun α => (F α).Y (fun o => (V o).1 α + (((V o).2 α).val : ZMod (q α)))) ⊞₂
      θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2)) ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1)) ⊞₂
      (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).2) = _
  rw [h_main_8, h_bound_114, probabilistic_independence_bounds.scalar_mul_sum_commutes, probabilistic_independence_bounds.scalar_mul_sum_commutes, probabilistic_independence_bounds.scalar_mul_sum_commutes,
    (product_dist_and_shift w.A h_surj_4 ha fun α => (hC α).smul θ _ (hu α)).2,
    (product_dist_and_shift w.A h_surj_4 (fun α => (hC α).box _ (ha α) _ ((hC α).smul θ _ (hu α)))
      fun α => (hC α).smul 2 _ (hx α)).2,
    (product_dist_and_shift w.A h_surj_4 (fun α => (hC α).box _ ((hC α).box _ (ha α) _ ((hC α).smul θ _ (hu α))) _
      ((hC α).smul 2 _ (hx α))) fun α => (hC α).smul 2 _ (hu α)).2]
  rfl

theorem dist_bound_implies_approximate_relation (θ : ℝ≥0) {F G : ∀ α, approximation_data_field_sieve_construction w (ZMod (q α))} {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : product_finite_type → ZMod (q α)) (X' : product_finite_type → ZMod (q' α)), uniform_random_variable (fun o => (Z o, X' o)) →
      dist (preserves_truncation Z (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂
          (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X'))) ((G α).Y Z) ≤ e α) :
    corner_distance_structure (push_product_fst_snd θ q' (approximation_data_field_sieve_construction.iInf_mem_x F)) (approximation_data_field_sieve_construction.iInf_mem_x G) (√(∑ α, e α ^ 2)) := by
  have h_push_eq : ∀ X : product_finite_type → (∀ α, ZMod (q α)), uniform_random_variable X →
      (push_product_fst_snd θ q' (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun α => push (combined_modular_function (q' := q') θ F α)).Y X := by
    intro X hX
    rw [← push_product_commutes (combined_modular_function (q' := q') θ F) X hX]
    show pushforward_map_predicate_height_bounds _ X = pushforward_map_predicate_height_bounds _ X
    unfold pushforward_map_predicate_height_bounds
    split_ifs with hU
    · rw [product_filtration_evaluation_agreement θ F _ hU.choose_spec]
    · rfl
  have box_extension_bound : ∀ α, corner_distance_structure (push (combined_modular_function (q' := q') θ F α)) (G α) (e α) := by
    intro α Z one_point_weighted_sum_probabilistic_independence_bounds
    obtain ⟨X', hX', h_ae_linear⟩ := exists_independent_rename (ZMod (q' α)) one_point_weighted_sum_probabilistic_independence_bounds.1
    have h_subset_4 : uniform_random_variable (shifted_pair Z X') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨one_point_weighted_sum_probabilistic_independence_bounds, hX', h_ae_linear.symm⟩
    rw [push_y_evaluates_component _ Z X' h_subset_4]
    exact h α Z X' h_subset_4
  intro X hX
  rw [h_push_eq X hX]
  exact corner_distance_structure.iInf_mem_x box_extension_bound X hX

end spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance
