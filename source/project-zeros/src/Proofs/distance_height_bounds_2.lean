module
public import Proofs.distance_height_bounds
public import Proofs.operator_norm_and_concentration
public import Proofs.energy_residual_bounds
public import Proofs.product_splitting_norm
public import Proofs.equivariant_lattice_pairing
public import Proofs.valuation_finite_sum
public import Proofs.good_regime_eventual_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace distance_and_height_bounds

theorem bound_single (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → bounded_measurable_function L)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (hFa : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i))
    (hX : E.family_independence X) : stabilizer_of_coloring (fun ω i => X i ω) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) := by
  have hfix : stabilizer_of_coloring (fun ω i => X i ω) (E.product_construction_diophantine_approximation_main_10 a q X) := by
    show stabilizer_of_coloring _ (span_of_finset_pairwise Finset.univ fun i => E.ℛ.sieve_map_definition (a i) (q i) (X i))
    refine additive_combinatorics_sieve.Field.field_galois_approximation.sum_elim_fiber_independence.valuation_of_finite_sum_sum_elim_fiber_independence E.w Finset.univ (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) fun i _ => ?_
    have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hFa i).2.2.2.1⟩
    have hf := E.ℛ.fix (X i) hypotheses_imply_all_satisfying (hFa i).2.2.2.2 (local_zero_of_section E X hX i)
    have h_sum_elim_eq : measurable_wrt (X i) (fun ω j => X j ω) := fun ω ω' h => congrFun h i
    intro g hg
    apply hf g
    funext ω
    exact h_sum_elim_eq _ _ (congrFun hg ω)
  intro g hg
  rw [← spectral_character_approximation.dense_embedding_data.projection_commutes_with_group_action E.S g (E.product_construction_diophantine_approximation_main_10 a q X), hfix g hg]

theorem exists_good_evaluation : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a : ι → bounded_measurable_function L) (s : bounded_measurable_function L) (le_self_pow_one bounded_rat_expr : ι → ℕ)
      [∀ i, NeZero (le_self_pow_one i)] [∀ i, NeZero (bounded_rat_expr i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i))
      (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (le_self_pow_one i)) →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (bounded_rat_expr i)) → E.closeness_condition m r (E.Z ^ k')⁻¹ s → (∀ i, E.good_norm_condition m r (bounded_rat_expr i)) →
      E.family_independence X → E.family_independence D → uniform_random_variable (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨nat_seq_to_real_seq, hI⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework.main_counting_bound_crt_combining_and_approximation_framework (L := L) κ (k + κ + 1)
  obtain ⟨mixed_convex_flow, hM⟩ := exists_multi_dimensional_residual_bound (L := L) κ
  refine ⟨0, max nat_seq_to_real_seq mixed_convex_flow, ?_⟩
  intro E hE ι _ _ m r a s le_self_pow_one bounded_rat_expr _ _ X D hcard _ hFa hFs _ _ hX _ hXD
  have h1 := hI E (hE.mono (le_max_left _ _)) m (fun _ => s) bounded_rat_expr D (fun ω i => X i ω)
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X)) hcard hFs hXD (bound_single E m a le_self_pow_one X hFa hX)
  have norm_sup := hM E (hE.mono (le_max_right _ _)) m a le_self_pow_one X hcard hFa (local_zero_of_section E X hX)
  have hr : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X)) = norm_from_origin (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X) :=
    spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X)
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : E.Z ≠ 0 := by positivity
  rw [inner_symm_normed_cone_structure]
  calc inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X))
        ≤ norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X)) * (E.Z ^ (k + κ + 1))⁻¹ := h1
    _ ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 1))⁻¹ := by rw [hr]; gcongr
    _ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 1 = k + (κ + 1) by ring, pow_add E.Z k (κ + 1), mul_inv, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero _ h_z_nonneg), mul_one]
theorem triangle_inequality_distance_and_height_bounds : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → bounded_measurable_function L) (s : bounded_measurable_function L) (le_self_pow_one h_preirreducible bounded_rat_expr : ι → ℕ)
      [∀ i, NeZero (le_self_pow_one i)] [∀ i, NeZero (h_preirreducible i)] [∀ i, NeZero (bounded_rat_expr i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i))
      (W : ∀ i, product_finite_type → vec_mod_q E.w.D (h_preirreducible i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (le_self_pow_one i)) →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (h_preirreducible i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (bounded_rat_expr i)) → E.closeness_condition m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.good_norm_condition m r (bounded_rat_expr i)) → E.family_independence X → E.family_independence W → E.family_independence D →
      uniform_random_variable (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c h_preirreducible W)) ≤
        inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c h_preirreducible W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c_in_o, hO⟩ := exists_good_evaluation (L := L) κ (2 * (k + κ + 5))
  obtain ⟨cN, hN⟩ := pairwise_distance_lower_bound_distance_and_height_bounds (L := L) κ (2 * (k + κ + 5))
  obtain ⟨nat_matrix_to_real, hR⟩ := pairwise_distance_lower_bound_via_S (L := L) κ (k + 1)
  obtain ⟨mixed_convex_flow, hM⟩ := exists_multi_dimensional_residual_bound (L := L) κ
  refine ⟨k', max (max c_in_o cN) (max nat_matrix_to_real mixed_convex_flow), ?_⟩
  intro E hE ι _ _ m r a c s le_self_pow_one h_preirreducible bounded_rat_expr _ _ _ X W D hcard hr hFa hFc hFs hRs h_weighted_bound_4 hX hW hD hXD
  have h_comap_bound := hO E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r a s le_self_pow_one bounded_rat_expr X D hcard hr hFa hFs hRs
    h_weighted_bound_4 hX hD hXD
  have hN' := hN E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m a (fun _ => s) le_self_pow_one bounded_rat_expr X D hcard
    hcard hFa hFs hX hD
  have hR' := hR E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m (fun _ => s) c bounded_rat_expr h_preirreducible D W hcard
    hcard hFs hFc hD hW
  have mono_bound := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have norm_sup := hM E mono_bound m a le_self_pow_one X hcard hFa (local_zero_of_section E X hX)
  have sc_J_pow_floor := hM E mono_bound m (fun _ => s) bounded_rat_expr D hcard hFs (local_zero_of_section E D hD)
  have indexed_case := hM E mono_bound m c h_preirreducible W hcard hFc (local_zero_of_section E W hW)
  set A := E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X with ha_def_2
  set S := E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D with h_s_def_2
  set C := E.product_construction_diophantine_approximation_main_10 c h_preirreducible W with h_c_def_3
  set K := k + κ + 5 with hK
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have h_rpow_nonneg_7 : (0 : ℝ) < (E.Z ^ K)⁻¹ := by positivity
  have e2 : (E.Z ^ (2 * K))⁻¹ = ((E.Z ^ K)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul, mul_comm K 2]
  rw [e2] at h_comap_bound hN'
  have hsq := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_additive_error_bound E.S A S
  have moller_character_formula : 0 ≤ dist (E.S.residual_map (A ⊞₂ S)) (E.S.residual_map A ⊞₂ E.S.residual_map S) := dist_nonneg
  have hd : dist (E.S.residual_map (A ⊞₂ S)) (E.S.residual_map A ⊞₂ E.S.residual_map S) ≤ 2 * (E.Z ^ K)⁻¹ := by
    by_contra phi_vanishes_on_const
    have hcon := not_le.mp phi_vanishes_on_const
    have := mul_lt_mul'' hcon hcon (by positivity) (by positivity)
    nlinarith
  have valuation_module : norm_from_origin (E.S.residual_map A) = norm_from_origin A := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S A
  have multiply_by_function_linear_map : norm_from_origin (E.S.residual_map S) = norm_from_origin S := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S S
  have tower_hom_comp_constants_is_phi : norm_from_origin (E.S.residual_map C) = norm_from_origin C := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S C
  have height_product_bound_height_invariance_and_dependence : norm_from_origin (E.S.residual_map A ⊞₂ E.S.residual_map S) ≤ norm_from_origin (E.S.residual_map A) + norm_from_origin (E.S.residual_map S) := by
    have hb := op_lipschitz (E.S.residual_map A) (E.S.residual_map S) 0 0
    rwa [op_zero_right] at hb
  have hd' : dist (E.S.residual_map A ⊞₂ E.S.residual_map S) (E.S.residual_map (A ⊞₂ S)) ≤ 2 * (E.Z ^ K)⁻¹ := by rw [dist_comm]; exact hd
  have homogeneous_component_preserved_under_move := distance_perturbation_lower_bound (x := E.S.residual_map C) hd'
  have hsup := additive_pairing (E.S.residual_map C) (E.S.residual_map A) (E.S.residual_map S)
  rw [inner_symm_normed_cone_structure (E.S.residual_map C) (E.S.residual_map A), inner_symm_normed_cone_structure (E.S.residual_map C) (E.S.residual_map S)] at hsup
  rw [inner_symm_normed_cone_structure (E.S.residual_map C) (E.S.residual_map (A ⊞₂ S))] at homogeneous_component_preserved_under_move
  have h_inner_diff_bound : inner_product_form (E.S.residual_map C) (E.S.residual_map A ⊞₂ E.S.residual_map S) - 2 * (E.Z ^ K)⁻¹ *
      (norm_from_origin (E.S.residual_map C) + 2 * norm_from_origin (E.S.residual_map A ⊞₂ E.S.residual_map S) + 2 * (E.Z ^ K)⁻¹) ≤ inner_product_form (E.S.residual_map (A ⊞₂ S)) (E.S.residual_map C) :=
    homogeneous_component_preserved_under_move
  rw [inner_symm_normed_cone_structure (E.S.residual_map C) (E.S.residual_map A ⊞₂ E.S.residual_map S)] at h_inner_diff_bound
  set t := (E.Z ^ k)⁻¹ with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have h_le_self_pow_2 : (0 : ℝ) < E.Z ^ (κ + 1) := by positivity
  have h_bound_product : (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) = t * (E.Z ^ 4)⁻¹ := by
    rw [hK, ht, show k + κ + 5 = k + 4 + (κ + 1) by ring, pow_add, pow_add, mul_inv, mul_inv]
    field_simp
  have from_membership : (E.Z ^ (k + 1))⁻¹ = t * E.Z⁻¹ := by rw [ht, pow_succ, mul_inv]
  have iterate_height_growth : (E.Z ^ 4)⁻¹ ≤ (100 : ℝ)⁻¹ ^ 4 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds) 4
  have jac_det_field : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds
  have inv_pow_le_one : (E.Z ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_one_le_pow_27 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
  have norm_sq_le_bound : norm_from_origin (E.S.residual_map C) ≤ E.Z ^ (κ + 1) := by rw [tower_hom_comp_constants_is_phi]; exact indexed_case
  have hny : norm_from_origin (E.S.residual_map A ⊞₂ E.S.residual_map S) ≤ 2 * E.Z ^ (κ + 1) := by rw [valuation_module, multiply_by_function_linear_map] at height_product_bound_height_invariance_and_dependence; linarith
  have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin (E.S.residual_map C) := dist_nonneg
  have hy0 : 0 ≤ norm_from_origin (E.S.residual_map A ⊞₂ E.S.residual_map S) := dist_nonneg
  have h_sum_bound_3 : 2 * (E.Z ^ K)⁻¹ * (norm_from_origin (E.S.residual_map C) + 2 * norm_from_origin (E.S.residual_map A ⊞₂ E.S.residual_map S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) := by
    have two_le_z_pow : (2 : ℝ) ≤ E.Z ^ (κ + 1) := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.Z) (by omega))
    have : norm_from_origin (E.S.residual_map C) + 2 * norm_from_origin (E.S.residual_map A ⊞₂ E.S.residual_map S) + 2 * (E.Z ^ K)⁻¹ ≤ 6 * E.Z ^ (κ + 1) := by
      linarith
    calc _ ≤ 2 * (E.Z ^ K)⁻¹ * (6 * E.Z ^ (κ + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have valuation_product_bound : 2 * (E.Z ^ K)⁻¹ * (norm_from_origin (E.S.residual_map C) + 2 * norm_from_origin (E.S.residual_map A ⊞₂ E.S.residual_map S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (t * (E.Z ^ 4)⁻¹) := by
    rw [← h_bound_product]; linarith
  rw [from_membership] at hR'
  have hfin : 12 * (t * (E.Z ^ 4)⁻¹) + t * E.Z⁻¹ ≤ t := by
    have h1 : t * (E.Z ^ 4)⁻¹ ≤ t * (100 : ℝ)⁻¹ ^ 4 := mul_le_mul_of_nonneg_left iterate_height_growth height_of_finite_family_nonneg.le
    have h2 : t * E.Z⁻¹ ≤ t * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left jac_det_field height_of_finite_family_nonneg.le
    nlinarith
  linarith

end distance_and_height_bounds

end spectral_character_approximation.main_structure_spectral_character_approximation

end
