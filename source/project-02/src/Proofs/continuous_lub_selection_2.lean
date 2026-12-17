module

public import Proofs.mass_distribution_nonempty
public import Proofs.entropy_decomposition_nonempty
public import Proofs.sieve_bound_inequality
public import Proofs.nonempty_prime_structure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem sub_module_morphism_entropy_decomposition_determinant.continuous_step_to_tree_map {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant M T) (hm : M.top_val = 1) :
    ∃ step_function_map : M.F → T.X, Continuous step_function_map ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.power_2 (-β) (b.map_stab (y.step β))) (step_function_map y).pt.1 :=
  T.continuous_step_to_tree_map (𝔏 := M.Sub Unit) hm b.map_stab (fun S => (b.pure S).1) fun S => (b.pure S).2

def sub_module_morphism_entropy_decomposition_determinant.var_selector {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant M T) (hm : M.top_val = 1) : valuation_subring_data_reduced_basis_valuation (M.Sub Unit) where
  T := T
  sub_unit_has_trivial_valuation := hm
  map_stab := b.map_stab
  pure S := (b.pure S).1
  h_rank_eq_val S := (b.pure S).2
  B := Set.univ
  cone_is_star_convex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨chain_of_boxes.o, trivial⟩⟩
  step_function_map := (b.continuous_step_to_tree_map hm).choose
  point_first_coord_in_unit_ball _ := trivial
  continuous_map_x := (b.continuous_step_to_tree_map hm).choose_spec.1
  range_finite_x := (b.continuous_step_to_tree_map hm).choose_spec.2

theorem valuation_filter_convergence_property.opaque_nonempty_from_Z (Z : valuation_filter_convergence_property) : Nonempty adelic_structure := by
  have D : ∀ ℓ : Nat.Primes, Z.modular_action_structure ℓ := fun ℓ => (Z.growth_bound_local_lipschitz ℓ.2).some
  have r : ∀ P : Nat.Primes, extension_data_valuation_ring_integral_closure Z.instance_construction_modular_action_jacobian (D P).T_structure_bundle (algebraic_closure_zmod P) :=
    fun P => ((D P).nonempty_prime_structure P).some
  exact ⟨{
    toadmissible_structure_entropy_decomposition_determinant := Z.instance_construction_modular_action_jacobian
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).T_structure_bundle.var_selector Z.rep.mass
    ball_univ := fun _ => rfl
    cross_rel := fun ℓ => (D ℓ).action_is_finite ℓ.2
    map_stab := fun ℓ => (D ℓ).T_structure_bundle.map_stab
    uniform_avg_eq := fun _ _ => rfl
    approx_dual_basis := fun ℓ => (D ℓ).T_structure_bundle.pure
    sub_module_cond := fun ℓ => (D ℓ).T_structure_bundle.Sub_sum
    index_map_matrix := fun ℓ => (D ℓ).T_structure_bundle.comap
    op_commutes_with := fun ℓ => (D ℓ).T_structure_bundle.map
    universal_parametrization_main := fun ℓ => (D ℓ).act
    param_eq_average := fun ℓ g _ _ S => (D ℓ).act_commutes_with_hom ℓ.2 g S
    unit_sub_matrix := Z.sieve_bound_inequality D
    res := fun P => (r P).res
    red := fun P => (r P).red
    preserves_lattice_configuration_box_element := fun P => (r P).preserves_lattice_configuration_box_element
    valuation_of_rational_function_in_residue_field_gen := fun P => (r P).valuation_of_rational_function_in_residue_field_gen
    commutes_with_action_lattice_configuration_box_element := fun P => (r P).commutes_with_action_lattice_configuration_box_element
    transfer_map_commutes_with_sup := fun P => (r P).transfer_map_commutes_with_sup
    transfer_map_matrix_compatibility := fun P => (r P).transfer_map_matrix_compatibility }⟩

theorem opaque_nonempty_from_m (m : auxiliary_polynomial_system_height_bound_transcendence) : Nonempty adelic_structure :=
  let ⟨m'⟩ := m.mass_distribution_instance_construction.name_map_surjectivity
  let ⟨P⟩ := m'.nonempty_construction_entropy_decomposition_determinant
  let ⟨Z⟩ := P.nonempty_entropy_decomposition_determinant_2
  Z.opaque_nonempty_from_Z

end entropy_decomposition_determinant
