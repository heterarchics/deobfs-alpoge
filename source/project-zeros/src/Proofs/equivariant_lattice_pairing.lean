module

public import Proofs.height_function_structure
import Proofs.lipschitz_bilinear_bound
import Proofs.kernel_equivariance_local

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L}
  (S : dense_embedding_data h c p)

theorem projection_commutes_with_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) : S.residual_map (g • y) = g • S.residual_map y := by
  apply step_function_structure_entropy_decomposition_determinant.ext; funext a
  show (S.res.field_map (h.W.cyclic_permutation g y)).step a = (S.extend_y_to_sum_type.to_module_map g (S.res.field_map y)).step a
  simp only [reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, finite_strict_complete_distance.group_action_on_matroid.step_eval_eq]
  exact S.commutes_with_action_lattice_configuration_box_element g _

theorem equivariant_finite_step_commute (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    S.pair_equiv_fin_mul.step_function_map (h.W.cyclic_permutation g y) = S.universal_parametrization_main.map_X_group_action_on_points g (S.pair_equiv_fin_mul.step_function_map y) := by
  have alg_hom_result : (Set.range (h.W.cyclic_permutation g y).step).Finite := by
    have e : Set.range (h.W.cyclic_permutation g y).step = (fun U => (h.W.act.hom g).app Unit U) '' Set.range y.step := by
      ext U; simp [h.W.step_commutes_with_group_action_admissible_group_action]
    rw [e]; exact hy.image _
  have hu := S.pair_equiv_fin_mul.range_finite_x y hy
  have hw := S.pair_equiv_fin_mul.range_finite_x _ alg_hom_result
  have h_unit_coeff_in_c : ∀ (U : h.W.M.Sub Unit) (β : ℝ), S.block_diagonal_matrix_house_bound_infrastructure.T.power_2 β (S.block_diagonal_matrix_house_bound_infrastructure.stab_preserved_under U) ∈ S.block_diagonal_matrix_house_bound_infrastructure.T.C Unit :=
    fun U β => S.block_diagonal_matrix_house_bound_infrastructure.T.power_in_span_2 β _ (S.block_diagonal_matrix_house_bound_infrastructure.approx_dual_basis U).1.1
  have key : ∀ β : ℝ, S.block_diagonal_matrix_house_bound_infrastructure.T.power_2 (-β) (S.block_diagonal_matrix_house_bound_infrastructure.stab_preserved_under ((h.W.cyclic_permutation g y).step β)) =
      S.universal_parametrization_main.app g (S.block_diagonal_matrix_house_bound_infrastructure.T.power_2 (-β) (S.block_diagonal_matrix_house_bound_infrastructure.stab_preserved_under (y.step β))) := by
    intro β
    rw [h.W.step_commutes_with_group_action_admissible_group_action, ← S.action_commutes_with_submodule_map g]
    exact (S.universal_parametrization_main.power_2 g (-β) _ (S.block_diagonal_matrix_house_bound_infrastructure.approx_dual_basis _).1.1).symm
  set u := (S.pair_equiv_fin_mul.step_function_map y).pt.1 with h_u_exists_2
  set w := (S.pair_equiv_fin_mul.step_function_map (h.W.cyclic_permutation g y)).pt.1 with h_w_def
  have theta_function_evaluation_at_scaled_point : u ∈ S.block_diagonal_matrix_house_bound_infrastructure.T.C Unit := S.block_diagonal_matrix_house_bound_infrastructure.T.pointwise_bound Unit (S.pair_equiv_fin_mul.step_function_map y).pt.2
  have tau_shifted_sum : w ∈ S.block_diagonal_matrix_house_bound_infrastructure.T.C Unit := S.block_diagonal_matrix_house_bound_infrastructure.T.pointwise_bound Unit (S.pair_equiv_fin_mul.step_function_map (h.W.cyclic_permutation g y)).pt.2
  have padic_val_bound : w ≤ S.universal_parametrization_main.app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show S.block_diagonal_matrix_house_bound_infrastructure.T.power_2 (-β) (S.block_diagonal_matrix_house_bound_infrastructure.stab_preserved_under ((h.W.cyclic_permutation g y).step β)) ≤ _
    rw [key, S.universal_parametrization_main.phi_app_le_iff g (h_unit_coeff_in_c _ _) theta_function_evaluation_at_scaled_point]
    exact hu.1 ⟨β, rfl⟩
  have mem_component : S.universal_parametrization_main.app g⁻¹ w ∈ S.block_diagonal_matrix_house_bound_infrastructure.T.C Unit := S.universal_parametrization_main.mem g⁻¹ _ tau_shifted_sum
  have h_card_sum : S.universal_parametrization_main.app g u ≤ w := by
    have e := S.universal_parametrization_main.group_action_right_inverse g tau_shifted_sum
    have : u ≤ S.universal_parametrization_main.app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show S.block_diagonal_matrix_house_bound_infrastructure.T.power_2 (-β) (S.block_diagonal_matrix_house_bound_infrastructure.stab_preserved_under (y.step β)) ≤ _
      rw [← S.universal_parametrization_main.phi_app_le_iff g (h_unit_coeff_in_c _ _) mem_component, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact (S.universal_parametrization_main.phi_app_le_iff g theta_function_evaluation_at_scaled_point mem_component).2 this
  exact filtration_data_field_galois_approximation.ext (Subtype.ext (le_antisymm padic_val_bound h_card_sum))

theorem and_b_equivariant (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) (n : S.X) :
    S.pair_equiv_fin_mul.base_point (h.W.cyclic_permutation g y) = S.universal_parametrization_main.map_X_group_action_on_points g (S.pair_equiv_fin_mul.base_point y) ∧
      S.pair_equiv_fin_mul.b (h.W.cyclic_permutation g y) (S.universal_parametrization_main.map_X_group_action_on_points g n) = S.pair_equiv_fin_mul.b y n := by
  refine S.pair_equiv_fin_mul.isometry_preserves_projection_and_bilinear_form (S.universal_parametrization_main.map_X_group_action_on_points g) (S.universal_parametrization_main.action_is_isometry_group_action_on_points g) (h.W.cyclic_permutation g)
    (h.W.action_isometry_admissible_group_action g).continuous (fun ξ y => h.W.action_commutes_with_smul g ξ y) (fun y => ?_)
    (fun y hy => equivariant_finite_step_commute S g y hy) y n
  show h.W.cyclic_permutation g (y.translate_step (-y.step_mean)) = (h.W.cyclic_permutation g y).translate_step (-(h.W.cyclic_permutation g y).step_mean)
  rw [h.W.commutes_with_group_action, h.W.invariant_under_group_action_admissible_group_action_2]

theorem equivariant_linear_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) : S.base_point (g • y) = g • S.base_point y :=
  (and_b_equivariant S g y filtration_data_field_galois_approximation.o).1

theorem S_b_invariant (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) (n : S.X) : S.b (g • y) (g • n) = S.b y n :=
  (and_b_equivariant S g y n).2

theorem b_scaled_bound (y z : h.W.M.F) (s : ℝ≥0) :
    S.b y (S.base_point (s • z)) ≤ s * inner_product_form (S.residual_map y).is_rat_of (S.residual_map z).is_rat_of + 2 * norm_from_origin y.is_rat_of :=
  additive_combinatorics_sieve.Field.field_bridge_data.pl_b_scaled_bound S.res y z s

theorem equivariant_lattice_pairing_reduction {Γ : Type} (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) : S.field_access (loc_action g Z) = g • S.field_access Z := by
  show S.residual_map (kernel_quotient_path_construction h.W (loc_action g Z)) = g • S.residual_map (kernel_quotient_path_construction h.W Z)
  rw [← W_equivariance g one_point_weighted_sum_probabilistic_independence_bounds, projection_commutes_with_group_action]

theorem _root_.spectral_character_approximation.Indep.mono {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : 𝒢' ⊆ 𝒢) (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ A.2
  refine ⟨fun y u hm => hS.size y u (h𝒢 hm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hm z hz hap m hm0 h_half_dim
    linarith [hS.sup y u (h𝒢 hm) z hz hap m hm0 h_half_dim]
  · intro y u hm z hz hap o ho hR
    linarith [hS.main_inequality_decay y u (h𝒢 hm) z hz hap o ho hR]
  · intro y u hm z w hz hw hap
    exact (hS.birkhoff_bounded_difference y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    exact (hS.drop y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    linarith [hS.sub y u (h𝒢 hm) z w hz hw hap]
  · intro y u hm z w hz hw hap o ho hR
    linarith [hS.strip y u (h𝒢 hm) z w hz hw hap o ho hR]

end spectral_character_approximation.dense_embedding_data
