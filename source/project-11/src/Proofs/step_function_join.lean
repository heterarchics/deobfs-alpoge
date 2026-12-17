module

public import Proofs.modular_action_structure
import Proofs.lattice_entropy_decomposition
import Proofs.step_subobject_valuation
import Proofs.solution_extension_preservation
import Proofs.artin_hasse_coefficients
import Proofs.submodule_rel_tendsto

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace normalization_structure

private theorem z_f_j_join_eq_sup (Z : normalization_structure) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (β β' : ℝ) :
    Z.J (zeta_function_structure.pair_satisfies x β x' β') = ((Z.F x).bounded_shift β ⊔ (Z.F x').bounded_shift β').step_mean := by
  have units : has_standard_column_property (zeta_function_structure.pair_satisfies x β x' β').v := (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx hx' β β').2
  rw [← Z.rep.deg _ (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx hx' β β'), integral_equiv_reindex, support_eq_step_subobject Z.rep.mass units]
  refine congrArg _ (step_function_structure_entropy_decomposition_determinant.ext (funext fun b => ?_))
  rw [step_subobject_eval, matrix_sub_unit_commutes, matroid_structure_entropy_decomposition_determinant_2.Sub.bool_matrix_decomposition]
  exact congrArg₂ _ (matroid_structure_entropy_decomposition_determinant_2.Sub.one_is_id _) (matroid_structure_entropy_decomposition_determinant_2.Sub.one_is_id _)

namespace modular_action_structure
variable {Z : normalization_structure} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.modular_action_structure ℓ)
include hℓ

private theorem d_f_u {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) : D.T_structure_bundle.integral_as_lub (Z.F x) (D.R.U x) := by
  simpa only [sub_module_morphism_entropy_decomposition_determinant.integral_as_lub, D.uniform_avg_eq_upper x _ hx] using
    D.R.rate_range_dense_in_dual is_closed_entropy_decomposition_determinant_3 (Z.model.prime_power_valuation_bound hℓ).f_is_additive (Z.delta_satisfies_condition_modular_action_jacobian_2 hℓ D.R) hx

private theorem d_rt_to_eq_sup {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (β β' : ℝ) :
    D.R.T.tonorm_structure_entropy_decomposition_determinant.atom_2 (D.R.T.power_2 (-β) (D.R.U x) ⊔ D.R.T.power_2 (-β') (D.R.U x')) =
      ((Z.F x).bounded_shift β ⊔ (Z.F x').bounded_shift β').step_mean := by
  rw [← Z.z_f_j_join_eq_sup hx hx', Z.model.f_is_additive.pair_function_decomposition_shift hx hx', ← Z.J_integral_formula hℓ D.R hx hx',
    ← (Z.model.prime_power_valuation_bound hℓ).f_is_additive.pair_function_decomposition_shift hx hx', ← D.R.value _ (zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation hx hx' β β'), matroid_structure_entropy_decomposition_determinant_2.Sub.bool_matrix_decomposition]
  exact congrArg _ (congrArg₂ _ (matroid_structure_entropy_decomposition_determinant_2.Sub.one_is_id _).symm (matroid_structure_entropy_decomposition_determinant_2.Sub.one_is_id _).symm)

private theorem d_step_le_sup {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (b b' t : ℝ) :
    D.T_structure_bundle.map_stab ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.valuation_sub_level_set x b t ⊔ D.R.valuation_sub_level_set x' b' t := by
  have pos := Real.exp_pos t
  have plus : ∀ {y : path_x pair_index_type_entropy_decomposition_determinant}, y.is_admissible_path_admissible_path_inner_product → (y.loc_scale (Real.exp t)).is_admissible_path_admissible_path_inner_product := fun hy => is_closed_entropy_decomposition_determinant_3.scale hy pos
  have step : ∀ {y : path_x pair_index_type_entropy_decomposition_determinant}, y.is_admissible_path_admissible_path_inner_product → ∀ a,
      ((Z.F (y.loc_scale (Real.exp t))).bounded_shift (-(Real.exp t * a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne : (⟨Real.exp t, pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale : Z.F (y.loc_scale (Real.exp t)) = _ := Z.rep.scaling_commutes_with_embedding is_closed_entropy_decomposition_determinant_3 Z.model hy ne
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, scale, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.d_f_u hℓ (plus hx)).bounded_shift (-(Real.exp t * b))).step_bound_meet_step_zero Z.rep.mass
    ((D.d_f_u hℓ (plus hx')).bounded_shift (-(Real.exp t * b'))) (D.d_rt_to_eq_sup hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le

private theorem d_rt_to_at_top {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (b φ : ℝ) :
    D.R.T.todistance_structure_entropy_decomposition_determinant.witt_congruence_pair atTop (D.R.valuation_sub_level_set x b) fun _ => D.R.T.shift_join φ (D.R.upper_set x b) := by
  refine (ring_like_structure_on_relation.antitone_family_converges_to_sup (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.power_in_span _ _ (D.R.mem _ ?_)))
    (D.R.antitone_tangent_valuation_rate_functionals_3 is_closed_entropy_decomposition_determinant_3 (Z.model.prime_power_valuation_bound hℓ).f_is_additive (Z.delta_satisfies_condition_modular_action_jacobian_2 hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ is_closed_entropy_decomposition_determinant_3.zero
  · exact is_closed_entropy_decomposition_determinant_3.scale hx (Real.exp_pos t)

theorem d_step_sup_distributes {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) (b b' : ℝ) :
    D.T_structure_bundle.map_stab ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.T_structure_bundle.map_stab ((Z.F x).step b) ⊔ D.T_structure_bundle.map_stab ((Z.F x').step b') := by
  have mem : ∀ S : Z.M.Sub Unit, D.T_structure_bundle.map_stab S ∈ D.R.T.C Unit := fun S => (D.T_structure_bundle.pure S).1.1
  refine le_antisymm (ring_like_structure_on_relation.le_of_forall_shift_le (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.T_structure_bundle.map_stab.mono.le_map_sup _ _)
  rw [D.uniform_avg_eq_upper x b hx, D.uniform_avg_eq_upper x' b' hx', ring_like_structure_on_relation.shift_join, sup_sup_distrib_right]
  exact D.R.T.tostrict_complete_distance.le_of_tendsto_const (((D.d_rt_to_at_top hℓ hx b φ).sup_2 (D.d_rt_to_at_top hℓ hx' b' φ)).mono
    (.of_forall (D.d_step_le_sup hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))

theorem d_rt_sub_matrix_eq {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ) (h : ∀ i j, (x i j).is_valid_path (c.I j)) :
    D.R.T.rank_in_subset (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => D.R.upper_set (c.pow (x i)) (a i)) =
      D.R.T.rank_in_subset (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => D.R.upper_set (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i))) (a i)) := by
  have key := D.R.rate_matrix_scaling_homogeneity is_closed_entropy_decomposition_determinant_3 (Z.model.prime_power_valuation_bound hℓ).f_is_additive (Z.delta_satisfies_condition_modular_action_jacobian_2 hℓ D.R)
    (infinite_place_coefficient_data := {y : Fin m → path_x pair_index_type_entropy_decomposition_determinant // ∀ j, (y j).is_valid_path (c.I j)}) (fun y => path_x.list_sum_admissible_path_inner_product (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.pow_and_list_preserve_property y.2).2) (fun y => (c.pow_and_list_preserve_property y.2).1)
    ⟨⟨fun _ => path_x.zero_2, fun _ => path_x.is_mono⟩, c.constant_map_is_identity.2, c.constant_map_is_identity.1⟩ 1 one_pos
    (fun v y ξ β hξ boolean_component_weight => by
      simpa only [one_mul, (c.scaling_commutes_with_pow_and_list (hξ _) _).1, (c.scaling_commutes_with_pow_and_list (hξ _) _).2] using
        Z.h_jacobian_compat ℓ hℓ c v (fun i j => ((y i).1 j).loc_scale (ξ i)) β boolean_component_weight fun i j => ((y i).2 j).loc_scale (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end modular_action_structure
end normalization_structure

end entropy_decomposition_determinant
