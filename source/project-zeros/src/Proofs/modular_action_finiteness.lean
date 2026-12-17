module
public import Proofs.admissible_modular_action
public import Proofs.delta_jacobian_invariant
public import Proofs.submodule_lattice_homomorphism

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
  uniform_avg_eq_upper : ∀ x b, x.is_admissible_path_admissible_path_inner_product → T_structure_bundle.stab_preserved_under ((Z.F x).step b) = R.upper_set x b

theorem range_eq_image : Set.range (step_of_pair path_x.is_admissible_path_admissible_path_inner_product Z.F) = z_is_positive path_x.is_admissible_path_admissible_path_inner_product Z.F := by
  ext U
  constructor
  · rintro ⟨⟨⟨x, hx⟩, a⟩, rfl⟩
    exact ⟨x, a, hx, rfl⟩
  · rintro ⟨x, a, hx, rfl⟩
    exact ⟨(⟨x, hx⟩, a), rfl⟩

theorem nonempty_for_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.modular_action_structure ℓ) := by
  have hu : is_upper_bound_valuation path_x.is_admissible_path_admissible_path_inner_product Z.J (Z.Δ ℓ) := ⟨Z.model.limit_of_primewise_limit.f_prime_additive ℓ hℓ, Z.model.limit_of_primewise_limit.le ℓ hℓ⟩
  obtain ⟨R⟩ := nonempty_entropy_decomposition_determinant_6 is_entropy_decomposition_determinant_3 Z.model hu
  obtain ⟨act, hact⟩ := R.pi_group_action_lift is_entropy_decomposition_determinant_3 hu.f_prime_additive
  have hp := Z.delta_satisfies_condition_modular_action_jacobian_3 hℓ R
  obtain ⟨b, hb⟩ := exists_lattice_homomorphism Z.M Z.rep.mass R.T (step_of_pair path_x.is_admissible_path_admissible_path_inner_product Z.F)
    (fun p => R.upper_set p.1.1 p.2) (by rw [range_eq_image]; exact Z.gen)
    (fun p => (R.limit_norm_characterization is_entropy_decomposition_determinant_3 hu.f_prime_additive hp p.1.2 p.2).1)
    ⟨(⟨path_x.zero_2, is_entropy_decomposition_determinant_3.zero⟩, 0), by simp [step_of_pair, Z.rep.zero, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset],
      by simp [R.shift_zero_or_bottom is_entropy_decomposition_determinant_3 hu.f_prime_additive hp]⟩
    (fun v a => Z.matrix_transform_identity hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) (fun i => (a i).1.2))
  exact ⟨{ R := R, act := act, act_app_u_eq := hact, T_structure_bundle := b, uniform_avg_eq_upper := fun x c hx => hb (⟨x, hx⟩, c) }⟩

namespace modular_action_structure
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.modular_action_structure ℓ)
include hℓ
theorem val_is_valuation : D.R.T.scalar_map_padic_val_property ℓ := D.R.val_is_valuation hℓ is_entropy_decomposition_determinant_3 Z.model
theorem action_commutes_with_submodule_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.T_structure_bundle.stab_preserved_under S) = D.T_structure_bundle.stab_preserved_under ((Z.instance_construction_modular_action_jacobian.act.hom g).app ι S) := by
  refine D.T_structure_bundle.action_commutes_with_submodule_map Z.rep.mass Z.instance_construction_modular_action_jacobian.act Z.instance_construction_modular_action_jacobian.log_bound_invariant D.act Z.gen ?_ g S
  rintro g U ⟨x, c, hx, rfl⟩
  have hu : is_upper_bound_valuation path_x.is_admissible_path_admissible_path_inner_product Z.J (Z.Δ ℓ) := ⟨Z.model.limit_of_primewise_limit.f_prime_additive ℓ hℓ, Z.model.limit_of_primewise_limit.le ℓ hℓ⟩
  rw [D.uniform_avg_eq_upper x c hx]
  erw [Z.instance_construction_modular_action_jacobian.morphism_act_step_compat g x c hx]
  exact (D.R.action_commutes_with_shift_tangent_valuation_rate_functionals is_entropy_decomposition_determinant_3 hu.f_prime_additive (Z.delta_satisfies_condition_modular_action_jacobian_3 hℓ D.R) D.act D.act_app_u_eq g hx c).trans
    (D.uniform_avg_eq_upper _ c (is_entropy_decomposition_determinant_3.move hx g.2)).symm
end modular_action_structure
end normalization_structure

end entropy_decomposition_determinant
