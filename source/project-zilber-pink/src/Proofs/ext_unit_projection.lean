import Proofs.minkowski_lattice_reduction
import Proofs.scalar_lattice_padic_norm

open scoped BigOperators ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

private theorem ext_unit_preserves_projection {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) (U : A.M.Sub Unit) :
    finite_strict_complete_distance.theta_log_map (E.ext Unit U) = finite_strict_complete_distance.theta_log_map U := by
  have key := E.st.theta_log_map (E.ext Unit U)
  rw [E.poly_eq_of_sum_type, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem helper_prop : existence_of_graded_module_structure := by
  intro power act A 𝔽 _ _ ω E feasible_set_def scalar h_scalar_2 rescale_compat feasible_set_scalar
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, tensor_extension_data (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.universal_parametrization_main ℓ)
  have log_cubed_ext_eq : ∀ U, finite_strict_complete_distance.theta_log_map (E.ext Unit U) = finite_strict_complete_distance.theta_log_map U := ext_unit_preserves_projection E
  refine ⟨{ toadmissible_structure_entropy_decomposition_determinant := E.B
            pl := fun ℓ => theory_with_continuous_lub.mk_theory_with_continuous_lub (T' ℓ) E.B.mass (E.submodule_transfer_morphism ℓ (h ℓ) Unit)
              (fun S => (E.submodule_transfer_properties ℓ (h ℓ) S).1) (fun S => (E.submodule_transfer_properties ℓ (h ℓ) S).2.trans (finite_strict_complete_distance.val_unfold S).symm)
            ball_univ := fun _ => rfl
            cross_rel := fun ℓ => (h ℓ).val_is_valuation (A.val_is_valuation ℓ)
            conjugate_tau := fun ℓ ι _ => E.submodule_transfer_morphism ℓ (h ℓ) ι
            uniform_avg_eq := fun _ _ => rfl
            approx_dual_basis := fun ℓ _ _ S => E.submodule_transfer_properties ℓ (h ℓ) S
            sub_module_cond := fun ℓ _ _ _ _ S S' => E.submodule_transfer_additive ℓ (h ℓ) S S'
            image_intersection := fun ℓ _ _ _ _ t S S' => E.submodule_transfer_meet_matrix ℓ (h ℓ) t S S'
            universal_parametrization_main := a
            param_eq_average := fun ℓ g ι _ S => E.submodule_transfer_group_action ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).matrix_submodule_action ω t X
            op_matrix_map_eq := fun ℓ _ _ _ _ t X => (h ℓ).matrix_action_int_compat ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).matrix_action_mul_matrix_action_submodule_transfer ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).matrix_action_sup ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).matrix_action_add_le ω t t' X
            tate_data := fun ℓ _ _ _ _ t S => E.matrix_action_module_bound ℓ (h ℓ) t S
            tate_bound := fun ℓ b S hb => E.relation_equals_padic_norm_formula ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.truncated_composition_in_kernel π S, fun _ _ hS =>
              matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            preserves_lattice_configuration_box_element := fun π ι _ S => h_scalar_2 π ι S
            commutes_with_action_lattice_configuration_box_element := fun π g ι _ S => (rescale_compat π).1 g ι S
            dual_map_preserves_submodule_join := fun π ι κ _ _ S S' => (rescale_compat π).2.1 ι κ S S'
            tate_data_axiom := fun π ι κ _ _ t S => (rescale_compat π).2.2.1 ι κ t S
            image_map_matrix_compatibility := fun P s ι κ _ _ t S =>
              (feasible_set_scalar P s ι κ t S).trans_eq (E.submodule_transfer_rank_relation P (h P) t S).symm
            ext := E.ext Unit
            log_cubed_ext_eq := log_cubed_ext_eq
            ext_top := valued_complete_lattice.val_ge_diameter_eq_top (((log_cubed_ext_eq ⊤).trans A.mass).trans E.B.mass.symm).ge
            ext_preserves_closure := fun U hU => feasible_set_def.2.1 Unit U hU
            red_ext_eq := fun π U => (rescale_compat π).2.2.2 U },
    ⟨{ tocompatible_basis_structure := ⟨E.b, E.b_eq, E.st, E.act, feasible_set_def.1, E.poly_eq_of_sum_type Unit,
          fun ℓ _ _ _ _ t S => E.submodule_transfer_rank_relation ℓ (h ℓ) t S⟩
       pow := h
       pow_e_comm := fun ℓ _ _ S => E.submodule_transfer_simp ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski
