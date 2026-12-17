module
public import Proofs.uniform_constant_bound
public import Proofs.approximation_transfer_2
public import Proofs.multicomplex_approximation
public import Proofs.independent_rename_partition
public import Proofs.good_regime_eventual_bounds
public import Proofs.ball_truncation_lattice
public import Proofs.lift_approximation
public import Proofs.kernel_equivariance_local
public import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_lattice_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

section Origin

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private lemma norm_eq_dist_to_zero_approximation_lattice_bounds (p : w.A.M.F) : norm_from_origin p = dist p 0 := by
  rw [← dist_op_right (0 : w.A.M.F) p, midpoint_zero_left, dist_comm]

private lemma entropy_of_empty_set_is_zero_approximation_lattice_bounds : H (coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset pair_index_type_entropy_decomposition_determinant)) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))),
      (probability_x fun ω => coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant) ω = c) = 1 := by
    intro c
    have : (fun ω => coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [probability_x]
  simp [hs]

private lemma constant_map_is_zero {Γ : Type} (Z : product_finite_type → Γ) : stabilizer_of_coloring Z (0 : w.A.M.F) := entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z

private lemma scaling_zero_gives_zero_norm (θ : ℝ≥0) : norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (0 : w.A.M.F)) = 0 := by
  have hB : (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant)).Is (coordinate_projection_probabilistic_independence_bounds (∅ : Finset pair_index_type_entropy_decomposition_determinant)) := by
    rw [independent_family_measure.is_iff_ker_eq_independent_family_measure_3]
    ext a b
    unfold entropy_decomposition_determinant.rescaled_eta
    exact Iff.rfl
  rw [eq_G_minus hB (constant_map_is_zero _) θ]
  have hneg : norm_from_origin (indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant (∅ : Finset pair_index_type_entropy_decomposition_determinant)) = 0 := by
    have h2 := (satisfies_with_energy (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (∅ : Finset pair_index_type_entropy_decomposition_determinant)).2
    rw [entropy_of_empty_set_is_zero_approximation_lattice_bounds] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant)) = indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant ∅ := by
    simp [partition_block.tag_negate, partition_block.identity_basis]
  refine le_antisymm ?_ (norm_nonneg_normed_cone_structure_3 _)
  calc norm_from_origin (preserves_truncation (coordinate_projection_probabilistic_independence_bounds ∅) (0 ⊞₂ θ • partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis ∅)))
      ≤ norm_from_origin (0 ⊞₂ θ • partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant))) := Lift.entropy_inequality_via_independence _ _
    _ ≤ norm_from_origin (0 : w.A.M.F) + norm_from_origin (θ • partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant (partition_block.identity_basis (∅ : Finset pair_index_type_entropy_decomposition_determinant))) :=
        entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.norm_subadditive_norm_group_action_properties _ _
    _ = 0 := by rw [norm_zero_normed_cone_structure_3, norm_smul_nnreal, hB', hneg]; simp

private lemma zero_satisfies_bound_at_nonneg_radius (R : ℝ) (hR : 0 ≤ R) : step_function_threshold_probabilistic_independence_bounds (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, show -R ≤ 0 by linarith]
  · intro a ha
    simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, show ¬ a ≤ 0 by intro h; linarith]

private lemma specific_triple_pairing_value : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma eq_of_same_Y {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

private lemma smul_of_trivial_index_gives_zero {Γ Φ : Type} [Fintype Γ] (c : ℝ≥0) (v : option_int_type)
    (T : Γ → Φ × Fin (0 + 1) → ℤ) : approximation_data_field_sieve_construction.smul c (make_filter_object (w := w) 0 v T) = matrix_word_data.zero_2 := by
  apply eq_of_same_Y
  funext X
  show c • filter_family_construction (w := w) v T X = 0
  simp [filter_family_construction, span_of_finset_pairwise]

end Origin

section fiber_chart_growth

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ modulus_exponent_shifted : ℕ} [NeZero modulus_exponent_shifted] {ϖ : ℝ≥0} {R : ℕ}

private lemma dist_bound_for_approximation_lattice_bounds_2 (hϖ : 0 < ϖ) (X : product_finite_type → lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted) (hX : uniform_random_variable X) :
    dist ((filter_construction_sieve_constructions_2 (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have hl : (fun i : Fin 3 => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i))
      (make_filter_object (w := w) 0 (example_values i) (lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted))) =
      fun _ => (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted)) :=
    funext fun i => smul_of_trivial_index_gives_zero _ _ _
  have h2 : matrix_word_data.corner_distance_structure (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R
      fun _ => (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted))) matrix_word_data.zero_2 (2 * 0 + 22 / ϖ) := by
    refine matrix_word_data.approximation_bound_single fin3_embedding_injective specific_triple_pairing_value (by norm_num) hϖ matrix_word_data.zero_2 (fun Y hY => ?_)
    exact ⟨0, zero_satisfies_bound_at_nonneg_radius _ (by positivity), by simp [matrix_word_data.zero_2]⟩
  have e2 := h2 X hX
  have hz : (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted)).Y X = 0 := rfl
  rw [hz] at e2
  show dist ((3 : ℝ≥0) • (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i))
      (make_filter_object (w := w) 0 (example_values i) (lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted))).Y X) 0 ≤ _
  rw [hl, ← norm_eq_dist_to_zero_approximation_lattice_bounds, norm_smul_nnreal, norm_eq_dist_to_zero_approximation_lattice_bounds]
  have eval_rename_sum_inr_eq_aeval_map : (66 : ℝ) / ϖ = 3 * (22 / ϖ) := by ring
  rw [eval_rename_sum_inr_eq_aeval_map]
  push_cast
  linarith

private lemma approximation_bound_for (hϖ : 0 < ϖ) :
    matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R) matrix_word_data.zero_2 (66 / ϖ) :=
  fun X hX => dist_bound_for_approximation_lattice_bounds_2 hϖ X hX

private lemma dist_bound_for_approximation_lattice_bounds_3 (hϖ : 0 < ϖ) (X : product_finite_type → lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted) (hX : uniform_random_variable X) :
    dist ((filter_refinement (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have h1 : dist ((filter_refinement (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R).Y X)
      ((matrix_word_data.scale_tower (5 * ((0 : ℕ) : ℝ≥0)) (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted))).Y X) ≤
      66 / ϖ :=
    matrix_word_data.corner_distance_structure.scale_tower _ (approximation_bound_for hϖ) X hX
  have h0 : dist ((matrix_word_data.scale_tower (5 * ((0 : ℕ) : ℝ≥0))
      (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted))).Y X) 0 = 0 := by
    show dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant _ 0) 0 = 0
    rw [← norm_eq_dist_to_zero_approximation_lattice_bounds]
    exact scaling_zero_gives_zero_norm _
  have h3 := dist_triangle ((filter_refinement (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R).Y X)
    ((matrix_word_data.scale_tower (5 * ((0 : ℕ) : ℝ≥0)) (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted))).Y X) 0
  exact (le_trans h3 (add_le_add h1 h0.le)).trans_eq (add_zero _)

private lemma shift_bijective {N₁ : ℕ} (D : is_norm_on_R2 κ 0 → ZMod N₁) :
    Function.Bijective fun a : lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted => shift_modular a D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => (b.1, fun α => b.2 α - ((D α).val : ZMod modulus_exponent_shifted)), fun a => ?_, fun b => ?_⟩
  · simp [shift_modular, zmod_shift_add]
  · refine Prod.ext rfl (funext fun α => ?_)
    show b.2 α - ((D α).val : ZMod modulus_exponent_shifted) + ((D α).val : ZMod modulus_exponent_shifted) = b.2 α
    ring

private lemma pairing_surjective_modulo_n {N₁ : ℕ} [NeZero N₁] :
    uniform_fiber_cardinality fun p : lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted × (is_norm_on_R2 κ 0 → ZMod N₁) => shift_modular p.1 p.2 := by
  intro c
  have e : {p : lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted × (is_norm_on_R2 κ 0 → ZMod N₁) // shift_modular p.1 p.2 = c} ≃
      (is_norm_on_R2 κ 0 → ZMod N₁) :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((c.1, fun α => c.2 α - ((d α).val : ZMod modulus_exponent_shifted)), d),
        Prod.ext rfl (funext fun α => by
          show c.2 α - ((d α).val : ZMod modulus_exponent_shifted) + ((d α).val : ZMod modulus_exponent_shifted) = c.2 α
          ring)⟩
      left_inv := fun p => by
        obtain ⟨⟨x, d⟩, h⟩ := p
        subst h
        apply Subtype.ext
        simp [shift_modular, zmod_shift_add]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, mul_comm]
  exact (Fintype.card_prod _ _).symm

end fiber_chart_growth

theorem main_approximation_and_le_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {κ modulus_exponent_shifted N₁ : ℕ} [NeZero modulus_exponent_shifted] [NeZero N₁] {ϖ : ℝ≥0}
    {R i₀ kl uniform_zero_bound : ℕ} {o : ℝ} (hϖ : 0 < ϖ) (ho : 1000 / (ϖ : ℝ) ≤ o) :
    matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R)
        (matrix_word_data.perturbed_element_construction (5 * ((0 : ℕ) : ℝ≥0)) id (filter_refinement ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R)) o ∧
    ∀ ζ : ∀ α : is_norm_on_R2 κ 0, structure_with_cell_distance_bound w sc N₁ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
      Le (shift_modular (𝓔 := ({0} : Finset (is_norm_on_R2 κ 0 → ℤ))) (N₁ := N₁)) (filter_refinement (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R)
        (approximation_data_field_sieve_construction.smul (5 * ((0 : ℕ) : ℝ≥0)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) o := by
  have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
  have h_poly_decomp : (66 : ℝ) / ϖ = 66 * (1 / ϖ) := by ring
  have h_div_rewrite_2 : (1000 : ℝ) / ϖ = 1000 * (1 / ϖ) := by ring
  have h5 : (5 * ((0 : ℕ) : ℝ≥0)) = 0 := by simp
  refine ⟨fun X hX => ?_, fun ζ => ⟨fun D => shift_bijective D, fun A X h_mul_le_16 => ?_⟩⟩
  · show dist ((filter_construction_sieve_constructions_2 (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R).Y X)
      ((filter_refinement (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R).Y X ⊞₂
        (5 * ((0 : ℕ) : ℝ≥0)) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o)) ≤ o
    rw [h5, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right]
    have h1 := dist_bound_for_approximation_lattice_bounds_2 (w := w) (R := R) hϖ X hX
    have h2 := dist_bound_for_approximation_lattice_bounds_3 (w := w) (R := R) hϖ X hX
    have h3 := dist_triangle ((filter_construction_sieve_constructions_2 (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R).Y X) 0
      ((filter_refinement (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R).Y X)
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [h_poly_decomp] at h1 h2
    rw [h_div_rewrite_2] at ho
    linarith
  · have hy : ∀ Z, (approximation_data_field_sieve_construction.smul (5 * ((0 : ℕ) : ℝ≥0)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)).Y Z = 0 := fun Z => by
      show (5 * ((0 : ℕ) : ℝ≥0)) • _ = 0
      rw [h5, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    rw [hy, op_zero_right, op_zero_right]
    have hA : uniform_random_variable A := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid _ h_mul_le_16
    have hA' : uniform_random_variable fun o => shift_modular (A o) (X o) :=
      matrix_word_data.composition_preserves_property_predicate_height_bounds (f := fun p : lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted × (is_norm_on_R2 κ 0 → ZMod N₁) =>
        shift_modular p.1 p.2) pairing_surjective_modulo_n _ h_mul_le_16
    have h1 := dist_bound_for_approximation_lattice_bounds_3 (w := w) (R := R) hϖ A hA
    have h2 := dist_bound_for_approximation_lattice_bounds_3 (w := w) (R := R) hϖ _ hA'
    have h3 := dist_triangle ((filter_refinement (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R).Y A) 0
      ((filter_refinement (w := w) ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted ϖ R).Y fun o => shift_modular (A o) (X o))
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [h_poly_decomp] at h1 h2
    rw [h_div_rewrite_2] at ho
    linarith

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_lattice_bounds

