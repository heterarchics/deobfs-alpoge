module

public import Proofs.height_function_structure
public import Proofs.equivariant_lattice_pairing
public import Proofs.operator_norm_and_concentration
public import Proofs.stochastic_independence
public import Proofs.convex_set_binary_op
public import Proofs.submodule_measure_validity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L}
  (S : dense_embedding_data h c p)

theorem indep_concentration_bound {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (h_y_le_u_sq : (y, u) ∈ 𝒢) (h_13 : is_nonpositive_on_special_set y) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : product_finite_type → Γ} {T' : product_finite_type → Δ}
    (hT : uniform_random_variable (shifted_pair T T')) (h_t_eq_s : stabilizer_of_coloring T y) (w_matrix_bound : stabilizer_of_coloring T' z) (hz : z.step_mean = 0) (v : S.R.F) (boolean_component_weight : stabilizer_of_coloring T' v)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (sieve_card_bound : 2 * N * (norm_from_origin y + norm_from_origin z) ≤ ρ)
    (r_eq_aeval_ratio : approximable_within_error h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (h_witness_12 : approximable_within_error h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    inner_product_form (S.residual_map (y ⊞₂ z)) v ≤ inner_product_form (S.residual_map z) v + norm_from_origin v * (norm_from_origin y / √N + 4 * N * √(N * γ)) := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := renaming_stabilizer_and_projections.cardinality_injection_bound (sc_butterfly_convolution.joint_valid_implies_independent hT)
  have hy' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (g • y) := (h_t_eq_s.smul g).indep_implies_determined hI
  have hz' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (g • z) := (w_matrix_bound.smul g).indep_implies_determined hI'
  have hv' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' (g • v) := (boolean_component_weight.smul g).indep_implies_determined hI'
  have h_witness_6 : ∀ {r o : ℝ} {x : h.W.M.F}, approximable_within_error h.toExt r o x → approximable_within_error h.toExt r o (g • x) := by
    rintro r o x ⟨x₀, h1, h2⟩
    refine ⟨g • x₀, ?_, ?_⟩
    · rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def h.W]; exact submodule_measure_validity.action_preserves_rat_bound h.toExt g h1
    · rw [_root_.dist_smul]; exact h2
  have h_convolution_2 : (g • z).step_mean = 0 := by rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def h.W, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2]; exact hz
  have norm_sq_le_bound : norm_from_origin (g • v) = norm_from_origin v := by
    unfold norm_from_origin
    conv_lhs => rw [← smul_zero_eq_zero_indexed_family_kernel_3 (X := S.R.F) g]
    exact _root_.dist_smul g v 0
  have key := prime_element_operator_properties.independent_concentration_bound S hS h𝒢 (h𝒢 g y u h_y_le_u_sq) (h_13.g g) hd hy' hz' (g • v) hv' h_convolution_2 N hN hγ
    (by rw [support_decomposition_orthogonality.group_action_preserves_norm_group_action_properties_3, support_decomposition_orthogonality.group_action_preserves_norm_group_action_properties_3]; exact sieve_card_bound) (h_witness_6 r_eq_aeval_ratio) (h_witness_6 h_witness_12)
  rw [← smul_add_distributive, projection_commutes_with_group_action S, projection_commutes_with_group_action S, smul_preserves_distance, smul_preserves_distance, norm_sq_le_bound, support_decomposition_orthogonality.group_action_preserves_norm_group_action_properties_3] at key
  exact key

end spectral_character_approximation.dense_embedding_data
