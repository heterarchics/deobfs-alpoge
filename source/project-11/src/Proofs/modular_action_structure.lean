module

public import Proofs.admissible_path_entropy
public import Proofs.delta_jacobian_identity
public import Proofs.submodule_lattice_morphism

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace normalization_structure
variable (Z : normalization_structure)

structure modular_action_structure (ℓ : ℕ) where
  R : valuation_data_entropy_decomposition_determinant_2 path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ)
  act : R.T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
  act_app_u_eq : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) x, x.is_admissible_path_admissible_path_inner_product → act.app g (R.U x) = R.U (x.move g.1)
  T_structure_bundle : sub_module_morphism_entropy_decomposition_determinant Z.M R.T
  uniform_avg_eq_upper : ∀ x b, x.is_admissible_path_admissible_path_inner_product → T_structure_bundle.map_stab ((Z.F x).step b) = R.upper_set x b

theorem range_eq_image_of_map : Set.range (step_of_pair path_x.is_admissible_path_admissible_path_inner_product Z.F) = step_set_of_sub path_x.is_admissible_path_admissible_path_inner_product Z.F := by
  ext U
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.2, p.1.2, h.symm⟩, fun ⟨x, a, hx, h⟩ => ⟨(⟨x, hx⟩, a), h.symm⟩⟩

theorem nonempty_modular_action_for_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.modular_action_structure ℓ) := by
  have hf := Z.model.prime_power_valuation_bound hℓ
  obtain ⟨R⟩ := existence_of_tangent_cover is_closed_entropy_decomposition_determinant_3 Z.model hf
  obtain ⟨a, ha⟩ := R.exists_action_lift is_closed_entropy_decomposition_determinant_3 hf.f_is_additive
  have hp := Z.delta_satisfies_condition_modular_action_jacobian_2 hℓ R
  obtain ⟨b, hb⟩ := morphism_existence_from_generators Z.M Z.rep.mass R.T (step_of_pair path_x.is_admissible_path_admissible_path_inner_product Z.F) (fun p => R.upper_set p.1.1 p.2)
    (fun ι _ => by rw [Z.range_eq_image_of_map]; exact Z.gen ι)
    (fun p => (R.transform_holds is_closed_entropy_decomposition_determinant_3 hf.f_is_additive hp p.1.2 p.2).1)
    ⟨(⟨_, is_closed_entropy_decomposition_determinant_3.zero⟩, 0), by
      change (Z.F path_x.zero_2).step 0 = ⊤
      rw [Z.rep.zero]
      exact if_pos le_rfl, (R.rate_of_zero_element is_closed_entropy_decomposition_determinant_3 hf.f_is_additive hp 0).trans (if_pos le_rfl)⟩
    fun v a => Z.matrix_transform_step_identity hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) fun i => (a i).1.2
  exact ⟨⟨R, a, ha, b, fun x β hx => hb (⟨x, hx⟩, β)⟩⟩

namespace modular_action_structure
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.modular_action_structure ℓ)
include hℓ
theorem action_is_finite : D.R.T.scalar_map_padic_val_property ℓ := D.R.action_is_finite hℓ is_closed_entropy_decomposition_determinant_3 Z.model
theorem act_commutes_with_hom (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.T_structure_bundle.map_stab S) = D.T_structure_bundle.map_stab ((Z.instance_construction_modular_action_jacobian.act.hom g).app ι S) := by
  refine D.T_structure_bundle.act_commutes_with_hom Z.rep.mass Z.instance_construction_modular_action_jacobian.act Z.instance_construction_modular_action_jacobian.log_bound_invariant D.act Z.gen ?_ g S
  rintro g _ ⟨x, b, hx, rfl⟩
  have e : (Z.instance_construction_modular_action_jacobian.act.hom g).app Unit ((Z.F x).step b) = (Z.F (x.move g.1)).step b :=
    Z.instance_construction_modular_action_jacobian.action_step_commute g x b hx
  refine Eq.trans ?_ (congrArg D.T_structure_bundle.map_stab e).symm
  rw [D.uniform_avg_eq_upper x b hx, D.uniform_avg_eq_upper _ b (hx.move g.2)]
  exact D.R.rate_equivariance_under_group_action is_closed_entropy_decomposition_determinant_3 (Z.model.prime_power_valuation_bound hℓ).f_is_additive (Z.delta_satisfies_condition_modular_action_jacobian_2 hℓ D.R) D.act D.act_app_u_eq g hx b
end modular_action_structure
end normalization_structure

end entropy_decomposition_determinant
