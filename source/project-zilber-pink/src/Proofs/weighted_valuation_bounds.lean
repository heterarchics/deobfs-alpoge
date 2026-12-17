module

public import Proofs.prime_log_defect_sum
public import Proofs.perturbation_invariance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space valued_lattice

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.neighborhood_structure}
variable {w w' Θ : S.X}

theorem bounded_degree_condition_witness_weighted_valuation.weighted_value_nonpositive (h : S.bounded_degree_condition_witness_weighted_valuation T) (hz : S.choose_bounded_ideal_data.Top (P₀ R) z) : S.pairing_with_nu_definition z T ≤ 0 := by
  unfold pairing_with_nu_definition pairing_with_nu; linarith [hz (S.definable_x T), h.D_bound_le_neg]

theorem stewart_theorem_identity.topological_lattice_properties (hz : S.choose_bounded_ideal_data.Top (P₀ R) z) (h : S.stewart_theorem_identity z T) (h' : S.stewart_theorem_identity z T') :
    S.stewart_theorem_identity z (T ⊔ T') ∧ S.stewart_theorem_identity z (T ⊓ T') ∧ S.exists_isometry_embedding_qbar_to_C T T' = 0 := by
  have hs := h.1.subadditivity_inequality_witness_weighted_valuation h'.1 z
  have h₁ := (h.1.height_sup_le_bounded_arithmetic_instances_3 h'.1).weighted_value_nonpositive hz
  have h₂ := (h.1.good_map_inter h'.1).weighted_value_nonpositive hz
  have h₃ := h.1.limit_value_nonneg h'.1
  rw [h.2, h'.2] at hs
  exact ⟨⟨h.1.height_sup_le_bounded_arithmetic_instances_3 h'.1, by linarith⟩, ⟨h.1.good_map_inter h'.1, by linarith⟩, by linarith⟩

theorem equiv_preserves_relation_witness_weighted_valuation (e : S.choose_bounded_ideal_data.ν (P₀ R) w = S.choose_bounded_ideal_data.ν (P₀ R) w') :
    S.stewart_theorem_identity w T ↔ S.stewart_theorem_identity w' T := by
  unfold stewart_theorem_identity pairing_with_nu_definition pairing_with_nu; rw [e]

theorem relation_bound_via_step (hw : S.choose_bounded_ideal_data.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ normed_lattice_class.fin_sum_inclusion w Θ)
    (r : S.choose_bounded_ideal_data.dense_subfield_structure_def (P₀ R) w Θ) (r' : S.choose_bounded_ideal_data.dense_subfield_structure_def (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.stewart_theorem_identity w' T) (h' : S.stewart_theorem_identity w T') {c₀ c₁ : ℝ} (lo : S.zmod_char_group_homomorphism T ≤ (S.pair_shift Θ).step c₀)
    (hi' : (S.zmod_char_group_homomorphism T ⊔ S.zmod_char_group_homomorphism T') ⊓ (S.pair_shift Θ).step c₁ ≤ S.zmod_char_group_homomorphism T') :
    S.exists_isometry_embedding_qbar_to_C T T' ≤ (c₁ - c₀) * rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T') := by
  obtain ⟨h_theta_param, not_indep_x⟩ := inf_u0_has_depth_one (R := R)
  have up : ∀ {V : S.neighborhood_structure}, S.bounded_degree_condition_witness_weighted_valuation V → S.pairing_with_nu_definition (w ⊞ Θ) V ≤ normed_lattice_class.fin_sum_inclusion (S.definable_x V) Θ := fun {V} hV => by
    unfold pairing_with_nu_definition pairing_with_nu; linarith [cone_framework.Top.approximation_bound_with_error h_theta_param not_indep_x hw hD hi (S.definable_x V), hV.D_bound_le_neg]
  have bounded_of_succ : ∀ {z V}, S.stewart_theorem_identity z V → S.choose_bounded_ideal_data.dense_subfield_structure_def (P₀ R) z Θ →
      normed_lattice_class.fin_sum_inclusion (S.definable_x V) Θ ≤ S.pairing_with_nu_definition (z ⊞ Θ) V := fun {z V} hV matrix_int_to_zmod => by
    have := hV.2; unfold pairing_with_nu_definition pairing_with_nu at this ⊢; linarith [matrix_int_to_zmod (S.definable_x V)]
  have h_lattice_le_t := bounded_of_succ h r'
  rw [e, h.1.commutes_with_witness_weighted_valuation] at h_lattice_le_t
  have h_size_bound_10 := bounded_of_succ h' r
  rw [h'.1.commutes_with_witness_weighted_valuation] at h_size_bound_10
  have us := up (h.1.height_sup_le_bounded_arithmetic_instances_3 h'.1)
  rw [(h.1.height_sup_le_bounded_arithmetic_instances_3 h'.1).commutes_with_witness_weighted_valuation, S.ultraproduct_map_preserves_sup] at us
  have scaled_sequence_is_cauchy := up (h.1.good_map_inter h'.1)
  rw [(h.1.good_map_inter h'.1).commutes_with_witness_weighted_valuation, S.ultraproduct_map_preserves_inf] at scaled_sequence_is_cauchy
  have a₁ := step_function_structure_entropy_decomposition_determinant.step_inf_upper_bound (le_sup_right : S.zmod_char_group_homomorphism T' ≤ S.zmod_char_group_homomorphism T ⊔ S.zmod_char_group_homomorphism T') hi'
  have a₀ : c₀ * rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T') ≤ _ - _ := step_function_structure_entropy_decomposition_determinant.step_inf_lower_bound inf_le_left lo
  have := valued_lattice.val_add_modular (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T')
  rw [show val (S.zmod_char_group_homomorphism T ⊔ S.zmod_char_group_homomorphism T') - val (S.zmod_char_group_homomorphism T') = rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T') by
    unfold rel; linarith] at a₁
  linarith [h.1.subadditivity_inequality_witness_weighted_valuation h'.1 (w ⊞ Θ), sub_mul c₁ c₀ (rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T'))]

theorem sum_lower_bound_sieve_tower_construction_3 (hw : S.choose_bounded_ideal_data.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ normed_lattice_class.fin_sum_inclusion w Θ)
    (r : S.choose_bounded_ideal_data.dense_subfield_structure_def (P₀ R) w Θ) (r' : S.choose_bounded_ideal_data.dense_subfield_structure_def (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.stewart_theorem_identity w' T) (h' : S.stewart_theorem_identity w T') {c₀ c₁ : ℝ} (lo : S.zmod_char_group_homomorphism T ≤ (S.pair_shift Θ).step c₀)
    (hi' : (S.zmod_char_group_homomorphism T ⊔ S.zmod_char_group_homomorphism T') ⊓ (S.pair_shift Θ).step c₁ ≤ S.zmod_char_group_homomorphism T') {ι : Type} [Fintype ι]
    {u : ι → ℕ → ℕ} {g : ι → ℝ} (hu : ∀ f, (transcendental_witness.fin (u f)).base_change_data R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (transcendental_witness.fin (u f)).places_are_coprime R (.fin (u f'))) :
    (∑ f, (transcendental_witness.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.zmod_char_group_homomorphism T) (S.zmod_char_group_homomorphism T') ≤
      ∑ f, S.level_bound (u f) (g f) T T' := by
  have h₂ := h.1.coprime_family_depth_deficit_bound h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith [relation_bound_via_step hw hD hi r r' e h h' lo hi']

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
