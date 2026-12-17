module
public import Proofs.diagram_filtration_steps
public import Proofs.submodule_seminorm_lattice
import Proofs.linear_factor_splits

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace step_data_invariance_submodule
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} {k k' : ℕ}

private theorem sup_le_of_pointwise_le {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {J : Type} [Fintype J] {A B : J → M.Sub Unit}
    (h : ∀ j, (A j).sub_map_by_endomorphism f ≤ B j) : (singletons_iInf A).sub_map_by_endomorphism f ≤ singletons_iInf B :=
  submodule_map_le_iff.2 fun x hx =>
    (pi_mem_iff_forall _ _).2 fun j => submodule_map_le_iff.1 (h j) (fun _ => x j) ((pi_mem_iff_forall _ _).1 hx j)

private theorem hom_commutes_with_sup {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (singletons_iInf A) = singletons_iInf fun j => φ.app Unit (A j) := by
  unfold singletons_iInf; rw [hφ.phi_app_iInf]; exact iInf_congr fun j => φ.reindex_t_app _ _

theorem divisor_class_invariant_under_embedding {D : matrix_step_function_data_structure M k} {D' : matrix_step_function_data_structure M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translate_step (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (r_nonneg : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.atom_collection n = D.atom_collection n := by
  have boolean_component_weight : ∀ v, main_result (D'.g (e v)) (scaled_ker_projection D' (e v)) n = main_result (D.g v) (scaled_ker_projection D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have hl : scaled_ker_projection D' (e v) = scaled_ker_projection D v := funext fun j => by
      have : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
      simp only [scaled_ker_projection, hz, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, this]; congr 1; ring
    rw [equality_scaled_rows (D.det v) (D'.det _) hc (monotone_of_structure D' _), hl]
  ext x
  simp only [mem_D_basis_iff_existence]
  refine ⟨fun h v => boolean_component_weight v ▸ h (e v), fun h w => ?_⟩
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact (boolean_component_weight v).symm ▸ h v
  · rw [top_when_full (D'.det w) fun j => by simp [scaled_ker_projection, h0 w hw, r_nonneg w hw, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]]
    trivial

theorem divisor_class_transform_by_gl2 {D D' : matrix_step_function_data_structure M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.atom_collection n = (D.atom_collection n).map (left_J_negation (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  simp only [matrix_step_function_data_structure.atom_collection, hg, hz, hR, mul_anti, ← Sub.sub_map_map_comp, linear_product_factorization_valuations.gl_map_submodule_inverse γ,
      finite_strict_complete_distance.comap_inf_commutes]

theorem divisor_class_hom_compatible {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {D : matrix_step_function_data_structure M k} {D' : matrix_step_function_data_structure N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.full_convolution_bound e e' = φ.app _ (D.full_convolution_bound e e') := by
  have hG : ∀ n, D'.atom_collection n = φ.app _ (D.atom_collection n) := fun n => by
    simp only [matrix_step_function_data_structure.atom_collection, hφ.phi_app_iInf, φ.eval_map_commutes_group_action_estimates, hom_commutes_with_sup hφ, hz, hg, hR]
  have h_matrix_eq : D'.is_real_vector = D.is_real_vector := by simp only [matrix_step_function_data_structure.is_real_vector, hR]
  have hl : D'.product_degree_multiplicative = D.product_degree_multiplicative := by simp only [matrix_step_function_data_structure.product_degree_multiplicative, hg, hR]
  simp only [matrix_step_function_data_structure.full_convolution_bound]
  rw [h_matrix_eq, hl]
  simp only [matrix_step_function_data_structure.shifted_supremum_submodule, hG, φ.reindex_t_app, hφ.phi_app_iSup, φ.eval_map_commutes_group_action_estimates]

theorem divisor_class_monotone_in_submodule {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).sub_map_by_endomorphism f ≤ (D'.z v).step a) (n : ℕ) : (D.atom_collection n).sub_map_by_endomorphism f ≤ D'.atom_collection n := by
  simp only [matrix_step_function_data_structure.atom_collection, hg, hR]
  exact le_iInf fun v => (Sub.monotone_in_sub_submodule_rank_support f (iInf_le _ v)).trans <| by
    rw [sub_map_commutativity]; exact sub_map_mono _ (sup_le_of_pointwise_le fun j => hz v _)

def pushforward_basis (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (𝔟 : integral_element_structure M) : integral_element_structure M :=
  ⟨fun e => (𝔟.b e).sub_comap_by_endomorphism f, fun α β e h => Sub.ext fun x => by
    show (fun i => f.1 (multiplicative_action_instance _ (bidiagonal_matrix α β e) x i)) ∈ (𝔟.b (e + 1)).1 ↔ (fun i => f.1 (x i)) ∈ (𝔟.b e).1
    rw [← matrix_vector_commutes_with_endomorphism, ← 𝔟.sat α β e h]; rfl⟩

theorem basis_valuation_le_pointwise {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {𝔟 approx_extension : integral_element_structure M} (h : ∀ e, (𝔟.b e).sub_map_by_endomorphism f ≤ approx_extension.b e) (p : K × K) :
    (𝔟.box_sum_over_finite_set p).sub_map_by_endomorphism f ≤ approx_extension.box_sum_over_finite_set p := by
  simp only [integral_element_structure.box_sum_over_finite_set, finite_strict_complete_distance.seminorm_iSup_eq_iSup]
  exact iSup_mono fun e => (sub_map_commutativity f _ _).trans_le (sub_map_mono _ (h e))

theorem basis_gl_action_adjunction (γ : GL (Fin 2) K) {𝔟 approx_extension : integral_element_structure M} : 𝔟.gamma_order_equiv γ ≤ approx_extension ↔ 𝔟 ≤ approx_extension.gamma_order_equiv γ⁻¹ := by
  rw [integral_element_structure.le_iff_forall_b_le, integral_element_structure.le_iff_forall_b_le]
  refine forall_congr' fun e => ?_
  change (𝔟.b e).map _ ≤ _ ↔ _ ≤ (approx_extension.b e).map _
  rw [map_le_iff_le_comap_2, linear_product_factorization_valuations.gl_map_submodule_inverse γ⁻¹, inv_inv]

variable [Infinite K]

theorem divisor_step_shift_invariance {D : matrix_step_function_data_structure M k} {D' : matrix_step_function_data_structure M k'} {q : ℤ} (hG : ∀ n, D'.atom_collection n = D.atom_collection n)
    (hR : (D'.is_real_vector : ℤ) = D.is_real_vector + q) (a : ℝ) : D'.prime_power_vanishing.step (a + q) = D.prime_power_vanishing.step a := by
  show D'.make_bound_element (D'.property_R_monotone_with_params (a + q)) = D.make_bound_element (D.property_R_monotone_with_params a)
  have : D'.property_R_monotone_with_params (a + q) = D.property_R_monotone_with_params a := by
    simp only [matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_add_intCast, hR]; congr 1; ring
  rw [this]; exact diagram_bound_congr (hG _)

theorem divisor_gl_transform {D D' : matrix_step_function_data_structure M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.make_bound_element e = (D.make_bound_element e).gamma_order_equiv γ := by
  refine le_antisymm (diagram_bound_iff_step_bound.2 ?_) ((basis_gl_action_adjunction γ).2 (diagram_bound_iff_step_bound.2 ?_))
  · rw [divisor_class_transform_by_gl2 γ hg hz hR]; exact sub_map_mono _ (D.single_lower_le_upper_bound le_rfl)
  · rw [divisor_class_transform_by_gl2 (D := D') (D' := D) γ⁻¹ (fun v => by rw [hg, mul_assoc, Units.mul_inv,
      mul_one]) hz.symm hR.symm]
    exact sub_map_mono _ (D'.single_lower_le_upper_bound le_rfl)

theorem divisor_pair_valuation_le {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).sub_map_by_endomorphism f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.full_convolution_bound e e').sub_map_by_endomorphism f ≤ D'.full_convolution_bound e e' := by
  have h : D.make_bound_element e ≤ pushforward_basis f (D'.make_bound_element e) :=
    diagram_bound_iff_step_bound.2 ((gc_map_comap_algEndo f _ _).1 ((divisor_class_monotone_in_submodule hg hR hz e).trans (D'.single_lower_le_upper_bound le_rfl)))
  exact (gc_map_comap_algEndo f _ _).2 (integral_element_structure.le_iff_forall_b_le.1 h e')

theorem bound_on_b_under_step_domination {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).sub_map_by_endomorphism f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.prime_power_vanishing.step a).b e).sub_map_by_endomorphism f ≤ (D'.prime_power_vanishing.step a).b e := by
  obtain ⟨R, h, h'⟩ := common_divisibility_bound_exists D D'
  rw [← step_of_lifted_diagram_eq_original D R h, ← step_of_lifted_diagram_eq_original D' R h']
  exact divisor_pair_valuation_le (D := update_rank_function D R h) (D' := update_rank_function D' R h') hg rfl hz _ e

end step_data_invariance_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
