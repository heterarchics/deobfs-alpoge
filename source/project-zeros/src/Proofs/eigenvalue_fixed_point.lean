module

public import Proofs.witt_vector_decomposition
public import Proofs.hyperplane_complement
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.asymptotic_relation_properties
public import Proofs.finitely_generated_submodule

@[expose] public section

open Filter
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace action_preserves_limit

variable {p m : ℕ}

theorem eigenvalue_fixed_point_eigenvalue_fixed_points {s : transfer_structure_congruence p m} {i a : ℕ} (hs : permutation_action_condition s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (single_finsupp_probabilistic_independence_bounds a) = single_finsupp_probabilistic_independence_bounds a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem shift_maps_unit_vector {s : transfer_structure_congruence p m} {i a : ℕ} (hs : permutation_action_condition s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    cyclic_permutation s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [map_hyp_mul, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (single_finsupp_probabilistic_independence_bounds _) = single_finsupp_probabilistic_independence_bounds l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ}

theorem module_eigenvalue_fixed_point (X : equivariant_zeta_structure m Ω κ) {s : transfer_structure_congruence p m} {i a : ℕ} (hs : permutation_action_condition s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    X.map_submodule_by_action s (X.coordinate_cell a) = X.coordinate_cell a := by
  refine filtration_pair.ext ?_ ?_
  · change X.act.to_module_map s (X.coordinate_cell a).up = (X.coordinate_cell a).up
    rw [X.coordinate_cell_up_is_zeta, X.r_equivariance_under_sl2z s _ (.inl (Submodule.fg_span_singleton _)), q0_pow_2b_minus_1, map_span_eq_span_image, Set.image_singleton,
      eigenvalue_fixed_point_eigenvalue_fixed_points hs ha0 hai]
  · change X.act.to_module_map s (X.coordinate_cell a).eval_composed_with_w_nonzero = (X.coordinate_cell a).eval_composed_with_w_nonzero
    rw [X.single_index_downward_eq_zeta, X.r_equivariance_under_sl2z s _ (.inr (co_ideal_hyperplane_decomposition.hyp_one_is_principal a)), shift_maps_unit_vector hs ha0 hai]

end action_preserves_limit

open action_preserves_limit in
theorem alias_eigenvalue_fixed_point : action_preserves_limit := by
  intro h_intro_8 p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • units_to_order_iso_sub ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • y =
      units_to_order_iso_sub ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • y := fun D => by
    rw [smul_smul, X.tor_commute_a, module_eigenvalue_fixed_point X hs ha0 hai, mul_smul, hy]
  have hT' : cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((h_intro_8 p Ω _).2.1 _ _ hT hT').symm

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
