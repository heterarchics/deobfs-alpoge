module
public import Proofs.symplectic_eval_compat
public import Proofs.aeval_ratio_valuation
public import Proofs.core_height_valuation

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

structure core_extension_data {σ : hyperbolic_graph_data} {k : Type} [Field k] [IsAlgClosed k] (x : σ.constraint_type_map_ring_hom_group → k) : Type 1 where
  K : Type
  [field : Field K]
  [algebra : Algebra k K]
  [fn : transcendence_cone_data k K]
  ξ : K
  υ : K
  core_implies_main_property_map_ring_hom_group : hyperbolic_graph_data.evaluation_consistency_structure x ξ υ

attribute [instance] core_extension_data.field core_extension_data.algebra core_extension_data.fn

variable {k : Type} [Field k] [IsAlgClosed k]

instance {σ : hyperbolic_graph_data} {x : σ.constraint_type_map_ring_hom_group → k} (C : core_extension_data x) (p : ℕ) [CharP k p] : CharP C.K p :=
  charP_of_injective_algebraMap (algebraMap k C.K).injective p

theorem hyperbolic_graph_data.Core.core_extension_nonempty {σ : hyperbolic_graph_data} {x : σ.constraint_type_map_ring_hom_group → k} (h : hyperbolic_graph_data.Core x)
    (hk : char_not_divides_up_to_c k σ.degree_param_map_ring_hom_group) : Nonempty (core_extension_data x) := by
  obtain ⟨K, _, _, _, ξ, υ, hc⟩ := h.exists_containment_element hk
  exact ⟨{ K := K, ξ := ξ, υ := υ, core_implies_main_property_map_ring_hom_group := h.core_implies_main_property_map_ring_hom_group hk hc }⟩

theorem char_p_implies (k : Type) [Field k] {p c : ℕ} [CharP k p] (h : c < p) : char_not_divides_up_to_c k c := by
  intro i hi hic h0
  rw [CharP.cast_eq_zero_iff k p] at h0
  have := Nat.le_of_dvd hi h0
  omega

namespace coefficient_data

variable {s : graph_data_with_weight_condition} (b : coefficient_data s k) (C : core_extension_data b.core)

def basis_element_eval (i : fiber_index_type s.σ.g) : C.K :=
  s.σ.section_aeval_ratio C.ξ C.υ (hyperbolic_graph_data.eqn_poly b.core) (hyperbolic_graph_data.num_poly_base b.core) (s.basis i)

abbrev group_element_eval (c : s.σ.Γ) : C.K := s.σ.eval_at_gamma C.ξ C.υ (hyperbolic_graph_data.eqn_poly b.core) (hyperbolic_graph_data.num_poly_base b.core) c

abbrev second_group_element_eval (c : s.σ.Γ) : C.K := s.σ.eval2_at_gamma C.ξ C.υ (hyperbolic_graph_data.eqn_poly b.core) (hyperbolic_graph_data.num_poly_base b.core) c

def eta_map (η : s.extended_vertex_type) : C.K := aeval (b.group_element_eval C (s.vertex_projection η)) (b.shifted_branch_polynomial η)

def zeta_map (η : s.extended_vertex_type) : C.K :=
  aevalAeval (b.group_element_eval C (s.vertex_projection η)) (b.second_group_element_eval C (s.vertex_projection η)) (b.auxiliary_polynomial_pair η)

def scalar_family_evaluation (sc : extended_fiber_index s.σ.g → k) (η : s.extended_vertex_type) : extended_fiber_index s.σ.g → C.K :=
  (b.build_frame sc η).gen_element_of_index_schanuel_main_existence (b.group_element_eval C (s.vertex_projection η)) (b.second_group_element_eval C (s.vertex_projection η))

abbrev branch_aeval_value : C.K := aeval C.ξ (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi b.branch)

theorem implies_integrality : transcendental_separable_field_extension_valuation k C.ξ :=
  C.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.core_evaluation_step.consequences_map_ring_hom_group.2.1

theorem degree_at_least_two : 2 ≤ genus_2 k C.K :=
  C.core_implies_main_property_map_ring_hom_group.v_rank_eq_g ▸ s.σ.two_le

theorem root_multiplicity_condition_ring_homomorphism_compatibility (c : s.σ.Γ) : transcendental_pair_structure (b.group_element_eval C c) (b.second_group_element_eval C c) (b.eqn_poly c) :=
  (C.core_implies_main_property_map_ring_hom_group.local_deriv_bound c).half_module

theorem derivative_nonzero_ring_homomorphism_compatibility (c : s.σ.Γ) : aevalAeval (b.group_element_eval C c) (b.second_group_element_eval C c) (derivative (b.eqn_poly c)) ≠ 0 :=
  (b.root_multiplicity_condition_ring_homomorphism_compatibility C c).minimal_poly_derivative_nonzero_iff.2 (C.core_implies_main_property_map_ring_hom_group.local_deriv_bound c).separating_polynomial_def

theorem basis_element_in_module (i : fiber_index_type s.σ.g) : b.basis_element_eval C i ∈ def_zsmul_submodule k C.ξ i.1.1 := by
  have hm := C.core_implies_main_property_map_ring_hom_group.mem (s.basis i)
  rw [s.wt_basis_eq_index i] at hm
  exact hm

theorem evaluation_power_identity (c : s.σ.Γ) (i : fiber_index_type s.σ.g) :
    aevalAeval (b.group_element_eval C c) (b.second_group_element_eval C c) (b.index_zero_index_type_constructors_3 c (s.basis i)) * dual_derivation k C.ξ (b.group_element_eval C c) ^ i.1.1 =
      b.basis_element_eval C i *
        aevalAeval (b.group_element_eval C c) (b.second_group_element_eval C c) (derivative (b.eqn_poly c)) ^ (i.1.1 * s.σ.degree_param_map_ring_hom_group) := by
  have frame_derivative_formula := C.core_implies_main_property_map_ring_hom_group.value c (s.basis i)
  rw [s.wt_basis_eq_index i] at frame_derivative_formula
  have h0 := b.derivative_nonzero_ring_homomorphism_compatibility C c
  simp only [basis_element_eval, frame_derivative_formula, hyperbolic_graph_data.evaluate_polynomial_at_point, aeval_ratio_derivative_power]
  field_simp

theorem inr_case_evaluation_formula (sc : extended_fiber_index s.σ.g → k) (η : s.extended_vertex_type) :
    b.scalar_family_evaluation C sc η (.inr true) = algebraMap k C.K (sc (.inr true)) * b.zeta_map C η :=
  inr_true_formula

variable {b} (hb : b.validity_conditions_ring_homomorphism_compatibility)
include hb

private theorem linear_independence_and_span_ring_homomorphism_compatibility (w : valuation_subring_structure s.σ.g) :
    (LinearIndependent k fun a => b.basis_element_eval C ⟨w, a⟩) ∧
      Submodule.span k (Set.range fun a => b.basis_element_eval C ⟨w, a⟩) = def_zsmul_submodule k C.ξ w.1 :=
  C.core_implies_main_property_map_ring_hom_group.basis_extension (hb.independent w) (by have := (Finset.mem_Icc.1 w.2).1; omega)
    (fun a => s.wt_basis_eq_index ⟨w, a⟩) (Fintype.card_fin _)

theorem validity_conditions_ring_homomorphism_compatibility.span_contains_submodule (w : valuation_subring_structure s.σ.g) :
    def_zsmul_submodule k C.ξ w.1 ≤ Submodule.span k (Set.range fun a => b.basis_element_eval C ⟨w, a⟩) :=
  (linear_independence_and_span_ring_homomorphism_compatibility C hb w).2.ge

theorem validity_conditions_ring_homomorphism_compatibility.basis_element_nonzero_ring_homomorphism_compatibility (i : fiber_index_type s.σ.g) : b.basis_element_eval C i ≠ 0 := by
  obtain ⟨w, a⟩ := i
  exact (linear_independence_and_span_ring_homomorphism_compatibility C hb w).1.ne_zero a

theorem validity_conditions_ring_homomorphism_compatibility.constructed_element_is_integral (η : s.extended_vertex_type) : transcendental_separable_field_extension_valuation k (b.eta_map C η) := by
  have hX := (C.core_implies_main_property_map_ring_hom_group.local_deriv_bound (s.vertex_projection η)).separating_polynomial_def
  refine (tangent_vector_iff_differential_nonzero hX).2 ?_
  exact hb.derivation_aeval_ne_zero (b.root_multiplicity_condition_ring_homomorphism_compatibility C _) (b.derivative_nonzero_ring_homomorphism_compatibility C _)
    (by rw [differential_at_tangent_vector_of_unit hX]; exact one_ne_zero)

theorem validity_conditions_ring_homomorphism_compatibility.frame_scalar_nonzero (η : s.extended_vertex_type) : b.zeta_map C η ≠ 0 :=
  hb.aeval_ne_zero (b.root_multiplicity_condition_ring_homomorphism_compatibility C _) (b.derivative_nonzero_ring_homomorphism_compatibility C _)

theorem validity_conditions_ring_homomorphism_compatibility.inl_case_evaluation_identity (sc : extended_fiber_index s.σ.g → k) (η : s.extended_vertex_type) (i : fiber_index_type s.σ.g) :
    b.scalar_family_evaluation C sc η (.inl i) * dual_derivation k C.ξ (b.eta_map C η) ^ i.1.1 =
      algebraMap k C.K (sc (.inl i)) * b.basis_element_eval C i * b.zeta_map C η ^ i.1.1 :=
  hb.derivation_power_identity_ring_homomorphism_compatibility (b.root_multiplicity_condition_ring_homomorphism_compatibility C _) (b.derivative_nonzero_ring_homomorphism_compatibility C _) (dual_derivation k C.ξ) i
    (b.evaluation_power_identity C _ i)

theorem validity_conditions_ring_homomorphism_compatibility.valuation_bound_on_evaluation_ring_homomorphism_compatibility {sc : extended_fiber_index s.σ.g → k} {η : s.extended_vertex_type}
    {t : hilbert_iancu_auxiliary_data (extended_fiber_index s.σ.g) s.degree_bound_extended_vertex_fiber_types k} (ht : t.triple_lattice_condition (b.build_frame sc η) s.σ.degree_param_map_ring_hom_group (s.weight_map_extended_vertex_fiber_types η)) :
    t.adjoin_simple_condition (b.eta_map C η) (b.scalar_family_evaluation C sc η) :=
  hb.t_maps_to_aeval (b.root_multiplicity_condition_ring_homomorphism_compatibility C _) ht

theorem validity_conditions_ring_homomorphism_compatibility.core_branch_property : s.β.branch_data_conditions C.ξ
    (s.σ.section_aeval_ratio C.ξ C.υ (hyperbolic_graph_data.eqn_poly b.core) (hyperbolic_graph_data.num_poly_base b.core)) (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi b.branch)
    b.gen_element_of_index_schanuel_main_existence :=
  hb.branch.core_branch_property C.core_implies_main_property_map_ring_hom_group

theorem validity_conditions_ring_homomorphism_compatibility.inr_case_closed_form (v : derivative_condition (Fin s.β.r)) : b.eta_map C (.inr v) =
    (b.branch_aeval_value C - algebraMap k C.K (b.gen_element_of_index_schanuel_main_existence v.1.2.1)) / algebraMap k C.K (b.gen_element_of_index_schanuel_main_existence v.1.2.2 - b.gen_element_of_index_schanuel_main_existence v.1.2.1) := by
  have hx : b.group_element_eval C (s.vertex_projection (.inr v)) = C.ξ := C.core_implies_main_property_map_ring_hom_group.eval_at_gamma_eq
  rw [eta_map, hx, aeval_inr_partial_fraction hb.branch]

theorem validity_conditions_ring_homomorphism_compatibility.zeta_map_inr_component_equals_aeval (v : derivative_condition (Fin s.β.r)) :
    b.zeta_map C (.inr v) = aeval (b.eta_map C (.inr v)) (pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple b.gen_element_of_index_schanuel_main_existence) v) := by
  rw [zeta_map, aevalAeval_inr_composition, eq_ring_homomorphism_compatibility_3 hb.branch, eta_map]

end coefficient_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
