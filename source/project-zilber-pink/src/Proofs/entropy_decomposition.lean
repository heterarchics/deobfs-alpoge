module
public import Proofs.pair_index_nonempty
public import Proofs.entropy_decomposition_determinant
public import Proofs.lattice_point_entropy_bound
public import Proofs.nonempty_embedding_prime

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem sub_module_morphism_entropy_decomposition_determinant.exists_continuous_lub_selector {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant M T) (hm : M.lift_sum_formula = 1) :
    ∃ step_function_map : M.F → T.X, Continuous step_function_map ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.nat_poly_bound_growth_bound_predicates (-β) (b.conjugate_tau (y.step β))) (step_function_map y).pt.1 := by
  exact T.exists_continuous_lub_selector (𝔏 := M.Sub Unit) hm b.conjugate_tau (fun S => (b.pure S).1) fun S => (b.pure S).2

def sub_module_morphism_entropy_decomposition_determinant.valuation_subring_from_prime_ideal_valuation_galois_descent {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant M T) (hm : M.lift_sum_formula = 1) : theory_with_continuous_lub (M.Sub Unit) where
  T := T
  sub_unit_trivial := hm
  conjugate_tau := b.conjugate_tau
  pure S := (b.pure S).1
  h_rank_eq_val S := (b.pure S).2
  B := Set.univ
  closed_convex_cone_implies_closed_convex_nonempty := haveI : Nonempty T.X := ⟨(b.exists_continuous_lub_selector hm).choose 0⟩; closed_convex_nonempty.convex_set_univ
  step_function_map := (b.exists_continuous_lub_selector hm).choose
  point_in_unit_set _ := trivial
  continuous_map_2 := (b.exists_continuous_lub_selector hm).choose_spec.1
  range_finite_2 := (b.exists_continuous_lub_selector hm).choose_spec.2

theorem normalization_structure.nonempty_of_entropy_decomposition_determinant_2 (Z : normalization_structure) : Nonempty matroid_structure_entropy_decomposition_determinant_3 := by
  let D : ∀ ℓ : Nat.Primes, Z.modular_action_structure ℓ := fun ℓ => (Z.nonempty_for_prime ℓ.2).some
  let R : ∀ P : Nat.Primes, reduction_map_structure Z.instance_construction_modular_action_jacobian (D P).T_structure_bundle (algebraic_closure_zmod P) :=
    fun P => (normalization_structure.modular_action_structure.nonempty_embedding_exists P (D P)).some
  have hm : Z.M.lift_sum_formula = 1 := Z.instance_construction_modular_action_jacobian.mass
  exact ⟨{ Z.instance_construction_modular_action_jacobian with
    prod := Z.prod
    dense := fun ι _ S ε hε => by
      have h : S ∈ Z.M.compatible_subring_structure (z_is_positive path_x.exact_normal_structure Z.F) ι := (Z.gen ι).symm ▸ Set.mem_univ S
      exact h ε hε
    pl := fun ℓ => (D ℓ).T_structure_bundle.valuation_subring_from_prime_ideal_valuation_galois_descent hm
    ball_univ := fun _ => rfl
    cross_rel := fun ℓ => normalization_structure.modular_action_structure.val_is_valuation ℓ.2 (D ℓ)
    conjugate_tau := fun ℓ => (D ℓ).T_structure_bundle.conjugate_tau
    uniform_avg_eq := fun _ _ => rfl
    approx_dual_basis := fun ℓ _ _ S => (D ℓ).T_structure_bundle.pure S
    sub_module_cond := fun ℓ _ _ _ _ => (D ℓ).T_structure_bundle.sum_submodule
    image_intersection := fun ℓ _ _ _ _ => (D ℓ).T_structure_bundle.comap
    op_commutes_with := fun ℓ _ _ _ _ => (D ℓ).T_structure_bundle.map
    universal_parametrization_main := fun ℓ => (D ℓ).act
    param_eq_average := fun ℓ g ι _ S => normalization_structure.modular_action_structure.equivariance_under_rank_preserving_action ℓ.2 (D ℓ) g S
    unit_sub_matrix := Z.lattice_point_counting_bound_entropy_decomposition_determinant D
    res := fun P => (R P).res
    red := fun P => (R P).red
    preserves_lattice_configuration_box_element := fun P => (R P).preserves_lattice_configuration_box_element
    projection_commutes_with_F_embedding := fun P => (R P).projection_commutes_with_F_embedding
    commutes_with_action_lattice_configuration_box_element := fun P => (R P).commutes_with_action_lattice_configuration_box_element
    dual_map_preserves_submodule_join := fun P => (R P).dual_map_preserves_submodule_join
    image_map_matrix_compatibility := fun P => (R P).image_map_matrix_compatibility }⟩

theorem nonempty_of_entropy_decomposition_determinant_3 (m : presentation_data_descent_data_frobenius_lifting) : Nonempty matroid_structure_entropy_decomposition_determinant_3 :=
  let ⟨n⟩ := m.mass_distribution_instance_construction.nonempty_target
  let ⟨p⟩ := n.nonempty_entropy_decomposition_determinant_4
  let ⟨z⟩ := p.nonempty_entropy_decomposition_determinant_3
  z.nonempty_of_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
