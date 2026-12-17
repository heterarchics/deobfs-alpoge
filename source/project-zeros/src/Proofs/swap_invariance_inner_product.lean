module
public import Proofs.finset_update_family
public import Proofs.galois_twist_weighted
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem swap_invariance_finset_update_and_approximation {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation) (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (pos : κ → ν) (hinj : Function.Injective pos)
    (hpos : ∀ α, K.weak_norm_condition (reindexed_Q (pos α))) (ω : ℕ) [NeZero ω] (W : κ → product_finite_type → vec_mod_q w.D ω)
    (h_ratio_le : uniform_random_variable (fun o => ((fun γ => X γ o), (fun α => W α o)))) :
    inner_product_form (w.field_map p (K.U.combine_x (fun α => reindexed_Q (pos α)) (K.weak_norm_gives_coverage hpos) fun α => X (pos α)))
                        (w.field_map p (Λ.def_height_bounds_and_constructions_3 (extend_family_by_positions w X pos W))) =
      inner_product_form (w.field_map p (K.U.combine_x (fun α => reindexed_Q (pos α)) (K.weak_norm_gives_coverage hpos) (compose_shifted_family w X pos W)))
        (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) := by
  classical
  obtain ⟨fderiv_input, h_tendsto_3, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_ratio_le
  have h_det_unit : ∀ γ, uniform_random_variable (X γ) := (indep_pi_iff.mp fderiv_input).1
  let doubly_stochastic_map : (κ → vec_mod_q w.D ω) → ∀ γ, vec_mod_q w.D (reindexed_Q γ) := fun u γ =>
    if h : ∃ α, pos α = γ then basis_repr_to_zmod (w.basis_poly_term 1) (reindexed_Q γ) (lift_vec_to_O (w.basis_poly_term 1) (u h.choose)) else 0
  obtain ⟨g, hg, h_monomial_in⟩ := exists_adjusted_element fderiv_input h_ae_linear fun u => Equiv.addRight (doubly_stochastic_map u)
  have indep_transfer : ∀ γ, loc_action g (X γ) = extend_family_by_positions w X pos W γ := by
    intro γ
    funext o
    have h1 : loc_action g (X γ) o = X γ o + doubly_stochastic_map (fun α => W α o) γ := congrFun (congrFun hg o) γ
    rw [h1]
    unfold extend_family_by_positions
    simp only [doubly_stochastic_map]
    split_ifs with h
    · rfl
    · exact add_zero _
  have h_first_5 : ∀ α, loc_action g (W α) = W α := fun α => by
    funext o
    exact congrFun (congrFun h_monomial_in o) α
  have h_degree_bound_5 : ∀ α, loc_action g (compose_shifted_family w X pos W α) = X (pos α) := by
    intro α
    funext o
    have hex : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    have hch : hex.choose = α := hinj hex.choose_spec
    have h1 : X (pos α) (g.1.symm o) = add_basis_repr_to_zmod (w.basis_poly_term 1) (X (pos α) o) (lift_vec_to_O (w.basis_poly_term 1) (W α o)) := by
      have h := congrFun (indep_transfer (pos α)) o
      rw [show extend_family_by_positions w X pos W (pos α) = w.elementary_row_map 1 (X (pos α)) (w.twisted_module_map 1 (W α)) by
        unfold extend_family_by_positions; rw [dif_pos hex, hch]] at h
      exact h
    have h2 : W α (g.1.symm o) = W α o := congrFun (h_first_5 α) o
    show add_basis_repr_to_zmod (w.basis_poly_term 1) (X (pos α) (g.1.symm o)) (-lift_vec_to_O (w.basis_poly_term 1) (W α (g.1.symm o))) = X (pos α) o
    rw [h1, h2]
    simp only [add_basis_repr_to_zmod]
    rw [add_assoc, ← encode_additive, add_neg_cancel, encode_zero_field_valuation_galois, add_zero]
  have hUf : ∀ α, uniform_random_variable (compose_shifted_family w X pos W α) := by
    intro α
    have h : loc_action g⁻¹ (X (pos α)) = compose_shifted_family w X pos W α := by
      rw [← h_degree_bound_5 α]
      funext o
      simp [loc_action, Equiv.Perm.inv_def]
    rw [← h]
    exact (h_det_unit (pos α)).loc_action g⁻¹
  have hu : g • K.U.combine_x (fun α => reindexed_Q (pos α)) (K.weak_norm_gives_coverage hpos) (compose_shifted_family w X pos W) =
      K.U.combine_x (fun α => reindexed_Q (pos α)) (K.weak_norm_gives_coverage hpos) fun α => X (pos α) := by
    simp only [main_construction_data_additive_combinatorics_sieve.uniform_bound_data.combine_x, smul_finite_sum]
    congr 1
    funext α
    rw [main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.eqv _ g _ (hUf α), h_degree_bound_5 α]
  have boolean_component_weight : g • Λ.def_height_bounds_and_constructions_3 X = Λ.def_height_bounds_and_constructions_3 (extend_family_by_positions w X pos W) := by
    simp only [main_construction_data_additive_combinatorics_sieve.approximation_data_field_sieve_construction.def_height_bounds_and_constructions_3, smul_finite_sum]
    congr 1
    funext γ
    rw [Λ.eqv γ g (X γ) (h_det_unit γ), indep_transfer γ]
  rw [← hu, ← boolean_component_weight, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, masking_structure.restriction_commutes_with_map, masking_structure.restriction_commutes_with_map, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
