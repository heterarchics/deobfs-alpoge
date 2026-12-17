module

public import Proofs.index_pair_compatibility
public import Proofs.approximate_swap_bound
public import Proofs.power_decay_existence
public import Proofs.indexed_set_disjointness
public import Proofs.energy_residual_bounds
public import Proofs.operator_norm_and_concentration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem distance_symmetric_approximation_extension_fiber_decomposition {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) : inner_product_form x y = inner_product_form y x := by
  simp only [inner_product_form, dist_comm]
  ring

private theorem prefix_property (E : main_structure_spectral_character_approximation L) {m n s : ℕ} {G : ℕ → quotient_valid_sections L} (hG : E.bounded_increment_path m n G)
    (hs : s ≤ n) : E.filtration_data_field_galois_approximation m s (G s) := by
  obtain ⟨h0, reduce_polynomial_identity_to_S, hle⟩ := hG
  exact ⟨G, ⟨h0, fun i hi => reduce_polynomial_identity_to_S i (lt_of_lt_of_le hi hs), fun i hi => hle i (le_trans hi hs)⟩, rfl⟩

private theorem power_decay_inequality_approximation_extension_fiber_decomposition {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 2 ≤ Z) (κ k : ℕ) :
    2 * (Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹) ≤ (Z ^ k)⁻¹ := by
  have h_z_nonneg : (0 : ℝ) < Z := by linarith
  have hκ : Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹ = (Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add Z (κ + 1) (k + 1), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_z_nonneg.ne'), one_mul]
  rw [hκ, pow_succ, mul_inv]
  have h1 : 0 < (Z ^ k)⁻¹ := by positivity
  have h2 : 2 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_z_nonneg]
    exact one_point_weighted_sum_probabilistic_independence_bounds
  nlinarith

theorem lift_top_mod_p_pow_r (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ)
      (q q' : ι → ℕ) [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → diophantine_approximation_triple E m r₁ r₂ F F' → valuation_transfer_main E m r₁ r₂ t q → valuation_transfer_main E m r₁ r₂ t q' →
      E.family_independence X →
      ∃ X' : ∀ z, product_finite_type → vec_mod_q E.w.D (q' z), E.family_independence X' ∧ E.pairwise_inner_product F F' t q X ≤ E.pairwise_inner_product F F' t q' X' + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_intro_14⟩ := main_structure_spectral_character_approximation.stability_under_perturbation (L := L) κ (k + κ + 2)
  obtain ⟨c₂, main_result_ref⟩ := main_structure_spectral_character_approximation.power_decay_existence (L := L) hH k'
  obtain ⟨c₃, hN⟩ := main_structure_spectral_character_approximation.exists_multi_dimensional_residual_bound (L := L) κ
  obtain ⟨c₄, g_analytic_at⟩ := approximate_swap.approximate_swap_exists (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q q' _ _ X hι hS hP hP' hX
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_e4_ne_zero : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hm1, witt_map_eq, hmn, h_lin_indep_3, hF, hF', -⟩ := hS
  obtain ⟨ht, hq, h_coeff_bounded⟩ := hP
  obtain ⟨-, hq', h_bound_69⟩ := hP'
  obtain ⟨X', hX', h_sum_le_tower⟩ := g_analytic_at E h_e4_ne_zero m (r₁ + r₂) q q' X hq hq' hX
  refine ⟨X', hX', ?_⟩
  have chi_exists : ∀ {n s : ℕ} {G : ℕ → quotient_valid_sections L}, E.bounded_increment_path m n G → s ≤ n → n ≤ r₁ + r₂ →
      E.closeness_condition m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.mk_word (G s)) := by
    intro n s G hG hs hn
    have evaluation_property : (s : ℝ) ≤ E.Z ^ 3 := le_trans (Nat.cast_le.mpr (hs.trans hn)) h_lin_indep_3
    exact main_structure_spectral_character_approximation.closeness_condition.mono le_rfl (hs.trans hn) le_rfl
      (main_result_ref E h_prob_indep_bound_5 m s (G s) hm1 witt_map_eq hmn evaluation_property (prefix_property E hG hs))
  have h_good_regime : ∀ {n s p : ℕ} {G : ℕ → quotient_valid_sections L}, E.bounded_increment_path m n G → s ≤ n → is_admissible_packing E.w E.sc m p →
      E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (G s)) p := fun hG hs hA =>
    ⟨hm1, hmn, witt_map_eq, indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E (prefix_property E hG hs), hA⟩
  have h_val_nonneg := h_intro_14 E h_approx_condition m (r₁ + r₂) (fun z => E.mk_word (F (t z).1)) q q' X X' hι
    (fun z => h_good_regime hF (ht z).1 (h_coeff_bounded z)) (fun z => h_good_regime hF (ht z).1 (h_bound_69 z))
    (fun z => chi_exists hF (ht z).1 (Nat.le_add_right _ _)) hq hq' hX hX' h_sum_le_tower
  have d_le_b := h_intro_14 E h_approx_condition m (r₁ + r₂) (fun z => E.mk_word (F' (t z).2)) q q' X X' hι
    (fun z => h_good_regime hF' (ht z).2 (h_coeff_bounded z)) (fun z => h_good_regime hF' (ht z).2 (h_bound_69 z))
    (fun z => chi_exists hF' (ht z).2 (Nat.le_add_left _ _)) hq hq' hX hX' h_sum_le_tower
  have h_det_unit : ∀ z, uniform_random_variable (X z) := fun z => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := X)).1 hX).1 z
  have h_circle_map_eq : ∀ z, uniform_random_variable (X' z) := fun z => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := X')).1 hX').1 z
  have hnA : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm (S := E.S)]
    exact hN E w_unipotent m (fun z => E.mk_word (F (t z).1)) q X hι (fun z => h_good_regime hF (ht z).1 (h_coeff_bounded z)) h_det_unit
  have hnB : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) := by
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm (S := E.S)]
    exact hN E w_unipotent m (fun z => E.mk_word (F' (t z).2)) q' X' hι (fun z => h_good_regime hF' (ht z).2 (h_bound_69 z)) h_circle_map_eq
  have h1 := cross_inner_product_approx (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q' X'))
  have h2 := cross_inner_product_approx (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q' X')) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q' X'))
  rw [distance_symmetric_approximation_extension_fiber_decomposition (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q' X')) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)), distance_symmetric_approximation_extension_fiber_decomposition (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q' X')) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q' X'))] at h2
  have h_z_nonneg : (0 : ℝ) ≤ (E.Z ^ (k + κ + 2))⁻¹ := by
    have : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
    positivity
  have e1 : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) * dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnA d_le_b dist_nonneg (le_trans (norm_nonneg_normed_cone_structure_3 _) hnA)
  have e2 : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q' X')) * dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnB h_val_nonneg dist_nonneg (le_trans (norm_nonneg_normed_cone_structure_3 _) hnB)
  have h_sum_bound_3 := power_decay_inequality_approximation_extension_fiber_decomposition (le_trans (by norm_num) E.lower_bound_z) κ k
  unfold main_structure_spectral_character_approximation.pairwise_inner_product
  have h_coeff_eq_5 := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition

end
