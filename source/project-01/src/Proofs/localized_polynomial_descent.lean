module

public import Proofs.derivation_existence_frobenius

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [Infinite k] {𝒮 : torsion_valuation_setup k}
  (𝒜 : atlas_data 𝒮)

private theorem map_loc_eq_gen (hu : derivation_uniqueness_descent_data_frobenius_lifting_2) (ratio_le_sum_cross : char_p_evaluation_identity)
    {a : 𝒜.Index} {valuation_derivation_degree : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord (𝒜.Loc a)}
    {P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒜.Gen} (ha : (𝒜.loc a).has_derivations p valuation_derivation_degree)
    (hP : 𝒜.gen.has_derivations p P) (l : 𝒮.rational_approximation_data) (f : 𝒮.Frame) :
    map (𝒜.res a).map_coeff_addHom (valuation_derivation_degree l f) = P l f := by
  have : Nontrivial (𝒜.Loc a) := (𝒜.res a).map_coeff_addHom.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_algebraMap 𝒜.gen.lattice_polarization_property.injective p
  obtain ⟨ha_witness, chosen_elem, ϖ, delta_pow_ne_zero, hϖ, hPa⟩ := ha
  have hbase : 𝒜.gen.lattice_polarization_property.base.comp (𝒜.res a).onBase =
      (𝒜.res a).map_coeff_addHom.comp (𝒜.loc a).lattice_polarization_property.base :=
    RingHom.ext (𝒜.res a).tostrong_morphism_of_descent_data.base_map_compat
  rw [hu p k 𝒮 𝒜.Gen 𝒜.gen P l f (map (𝒜.res a).map_coeff_addHom (valuation_derivation_degree l f)) 1 hP (𝒜.jacobian_coord_is_unit f)
    fun δ h_param_20 hδ h_aux => ?_, C_1, one_mul]
  have := ratio_le_sum_cross p 𝒮.dim 𝒮.order 𝒮.aux_threshold 𝒮.rank 𝒮.refined_local_solution_data (𝒜.loc a).poly_system_type (𝒜.loc a).Lift
    (𝒜.Loc a) (𝒜.loc a).Total 𝒜.gen.poly_system_type 𝒜.gen.Lift 𝒜.Gen 𝒜.gen.Total 𝒮.Func 𝒮.complex_structure_matrix
    𝒮.Coord (𝒜.loc a).lattice_polarization_property 𝒜.gen.lattice_polarization_property (𝒜.res a).tomorphism_of_descent_data (𝒜.loc a).dual_number_component_extraction 𝒜.gen.dual_number_component_extraction 1 1
    _ _ ((𝒜.loc a).comm_ring_polynomial_derivative_structure f) ha_witness (chosen_elem f) (ϖ f) (fun b => δ ((𝒜.res a).onBase b)) h_param_20 l.1 l.2
    𝒜.gen.unit_valued_at_one (𝒜.res a).compatible delta_pow_ne_zero (hϖ f) (hbase ▸ hδ.comp (𝒜.res a).onBase)
    (h_aux.reindex_T (𝒜.res a).tostrong_morphism_of_descent_data)
  simp only [(𝒜.res a).base_map_compat_2, (𝒜.res a).det_constraint, (𝒜.loc a).base_eq_coord,
    (𝒜.res a).coord_map, one_pow, one_mul] at this
  rw [eval_map, hPa, this, one_mul]

theorem main_conjecture_statement_holds_descent_data_frobenius_lifting : linear_independence_from_norm_bound_implies_main_conjecture := by
  intro he hu ratio_le_sum_cross p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := he p k 𝒮 𝒜.Gen 𝒜.gen
  have hloc : ∀ a, ∃ valuation_derivation_degree, (𝒜.loc a).has_derivations p valuation_derivation_degree := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).map_coeff_addHom.domain_nontrivial
    he p k 𝒮 _ (𝒜.loc a)
  choose valuation_derivation_degree ha using hloc
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions a := map_loc_eq_gen 𝒜 hu ratio_le_sum_cross (ha a) hP
  have hrange l f : P l f ∈ Set.range (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => 𝒜.nonzero_fibonacci_coefficient z fun a => by
      rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions a l f] at hz
      obtain ⟨w, -, hw⟩ := coe_coeffs_map _ _ hz
      exact ⟨w, hw⟩
  choose Q hQ using hrange
  refine ⟨Q, by simpa only [hQ] using hP, fun a => ?_⟩
  have hcomp : (𝒜.res a).map_coeff_addHom.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) = 𝒜.gen.coord :=
    RingHom.ext (𝒜.res a).coord_map
  have hQa l f : map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (Q l f) = valuation_derivation_degree a l f :=
    map_injective _ (𝒜.res a).coeff_map_injective (by rw [map_map, hcomp, hQ, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions])
  simpa only [hQa] using ha a

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
