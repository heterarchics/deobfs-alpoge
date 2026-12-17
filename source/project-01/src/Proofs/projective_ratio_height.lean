import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.abelian_variety_equiv
import Proofs.abelian_lattice_bound
import Proofs.shafarevich_eisenstein
import Proofs.abelian_variety_realization

namespace matrix_quadratic_forms_2.height_approximation_main.local_solutions_and_height_equality

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module CategoryTheory AlgebraicGeometry shimura_data_matrix_quadratic_forms Filter MonObj
open abelian_variety_computability (intermediate_field_Q_abelian_variety_classification proper_integral_group_scheme)
open abelian_variety_computability.proper_integral_group_scheme

variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {m : ℕ}

theorem exists_nonempty_level [NumberField K] (A : proper_integral_group_scheme K) : ∃ m, Nonempty (A.affine_cover_data_matrix_quadratic_forms m) := by
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) := ⟨(IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, h⟩ := shafarevich_conjecture_main_theorem.2 K A.alg_to_integral_structure.forget_to_base_structure ε
  obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
  exact ⟨m, ⟨⟨X.lift_coefficient_tuple.1, X.lift_coefficient_tuple.2, X.lift_coefficient_tuple.3, X.lift_coefficient_tuple.4, X.lift_coefficient_tuple.5, X.lift_coefficient_tuple.6, X.lift_coefficient_tuple.7, X.lift_coefficient_tuple.8⟩⟩⟩

theorem subset_relation_on_P (P : A.number_field_p_adic_transfer) : cyclic_subgroup_range P ⊆ rational_submodule_of_morphism P := by
  rintro _ ⟨j, rfl⟩
  have := A.proper
  have := A.integral
  have : IsCommMonObj A.toGrp.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  refine ⟨(𝟙 A.toGrp) ^ j, ?_⟩
  show P ≫ ((𝟙 A.toGrp) ^ j).hom.hom = P ^ j
  rw [Grp.Hom.hom_hom_zpow, GrpObj.comp_zpow]
  rfl

def coeff_in_W_of_sum_mem (X : A.affine_cover_data_matrix_quadratic_forms m) : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin m) := ⟨X.1, X.2, X.3, X.4, X.5, X.6, X.7, X.8⟩

theorem local_solution_unique_up_to_scalar {X : A.affine_cover_data_matrix_quadratic_forms m} {P : A.number_field_p_adic_transfer} {y y' : Fin m → K}
    (hy : X.coordinate_condition P y) (hy' : X.coordinate_condition P y') : ∃ c : K, c ≠ 0 ∧ y = c • y' := by
  obtain ⟨j, h₁, h₂, h₃⟩ := hy'
  obtain ⟨i, g₁, g₂, g₃⟩ := hy
  have flat_set_fields : (coeff_in_W_of_sum_mem X).tale_point_data P.left y := ⟨i, g₁, g₂.isUnit, g₃⟩
  obtain ⟨u, e⟩ := affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.fin2_decompose (coeff_in_W_of_sum_mem X) flat_set_fields j
  have unit := u.1 h₁
  refine ⟨y j / y' j, div_ne_zero unit.ne_zero h₂, funext fun l => ?_⟩
  rw [e unit l, Pi.smul_apply, smul_eq_mul, h₃ l, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ h₂]
  rfl

theorem local_solution_exists (X : A.affine_cover_data_matrix_quadratic_forms m) (P : A.number_field_p_adic_transfer) : ∃ y, X.coordinate_condition P y := by
  obtain ⟨y, j, h₁, h₂, h₃⟩ := (coeff_in_W_of_sum_mem X).local_ring_point_factorization_exists P.left
  exact ⟨y, j, h₁, h₂.ne_zero, h₃⟩

theorem height_equals_log_height_over_degree [NumberField K] (X : A.affine_cover_data_matrix_quadratic_forms m) {P : A.number_field_p_adic_transfer} {y : Fin m → K}
    (hy : X.coordinate_condition P y) : X.conductor_sum P = logHeight y / finrank ℚ K := by
  have : {t | ∃ y', X.coordinate_condition P y' ∧ t = logHeight y' / finrank ℚ K} = {logHeight y / finrank ℚ K} := by
    ext t
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨c, c₀, rfl⟩ := local_solution_unique_up_to_scalar hy' hy
      rw [Set.mem_singleton_iff, logHeight_smul_eq_logHeight _ c₀]
    · rintro rfl
      exact ⟨y, hy, rfl⟩
  rw [affine_cover_data_matrix_quadratic_forms.conductor_sum, this, csInf_singleton]

theorem dense_points_exist : abelian_variety_computability.well_typed_multi_term_structure 1 fun A => ∃ P : A.number_field_p_adic_transfer, IsDense (cyclic_subgroup_range P) := by
  obtain ⟨K, _, A, σ, m, X, P, hP⟩ := existence_base_case_instance 16 (by decide) dvd_rfl
  refine ⟨K, ‹_›, ⟨Grp.mk A.X, A.proper, A.integral⟩, X.dim_eq, P.hom, fun O hO => ?_⟩
  obtain ⟨j, hj⟩ := hP O hO
  refine ⟨_, ⟨(j : ℤ), rfl⟩, ?_⟩
  show ⊤ ≤ (P.hom ^ (j : ℤ)).left ⁻¹ᵁ O
  rw [zpow_natCast]
  exact hj

end matrix_quadratic_forms_2.height_approximation_main.local_solutions_and_height_equality
