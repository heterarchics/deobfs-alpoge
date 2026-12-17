import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem cross_product_identity_scheme_theoretic_main {R : Type} [CommRing R] [IsDomain R] {c property_N ratio_sequence_2 x0 residual_vector exp_to_GL h_eventual_log_bound normalized_sequence height_bound_from_derivations_weight_support_and_adic_conditions : R}
    (hc : c ≠ 0) (h1 : c * normalized_sequence = ratio_sequence_2 * x0) (h2 : c * height_bound_from_derivations_weight_support_and_adic_conditions = ratio_sequence_2 * residual_vector) (h3 : c * exp_to_GL = property_N * x0)
    (h4 : c * h_eventual_log_bound = property_N * residual_vector) : exp_to_GL * height_bound_from_derivations_weight_support_and_adic_conditions = normalized_sequence * h_eventual_log_bound := by
  have h : c * c * (exp_to_GL * height_bound_from_derivations_weight_support_and_adic_conditions - normalized_sequence * h_eventual_log_bound) = 0 := by
    linear_combination (c * height_bound_from_derivations_weight_support_and_adic_conditions) * h3 + (property_N * x0) * h2 - (c * h_eventual_log_bound) * h1 - (ratio_sequence_2 * x0) * h4
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (mul_self_eq_zero.mp h) hc
  · exact sub_eq_zero.mp h

theorem scheme_implication_theorem : scheme_data_implies_nonvanishing_prime := by
  intro extended_scheme_structure_instance A B _ _ _ _ δ hδ kernel_nonzero p _ aeval_homogeneous_scaling_span_integrality_transcendence
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  let positive_dot_set := Localization.AtPrime p
  let k := p.ResidueField
  have hres : ∀ b, algebraMap B k (δ b) = 0 := fun b => by
    rw [IsScalarTower.algebraMap_apply B positive_dot_set k]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff positive_dot_set p _).mpr (cubic_diophantine_bound_for_helper_fn b))
  obtain ⟨d, d', u, f, det_bound_divisibility⟩ := extended_scheme_structure_instance.rank A B δ hδ k hres
  have : Algebra.FormallyEtale B positive_dot_set :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := positive_dot_set) p.primeCompl
  have hbc : IsBaseChange positive_dot_set (KaehlerDifferential.map A A B positive_dot_set) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale A B positive_dot_set
  have hsurj : Function.Surjective (Algebra.linearMap positive_dot_set k) := IsLocalRing.residue_surjective
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Algebra.linearMap positive_dot_set k)
    (hbc.lift d.liftKaehlerDifferential) hsurj
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (Algebra.linearMap positive_dot_set k)
    (hbc.lift d'.liftKaehlerDifferential) hsurj
  let X : Derivation A B positive_dot_set := (φ.compDer (KaehlerDifferential.D A positive_dot_set)).compAlgebraMap B
  let Y : Derivation A B positive_dot_set := (ψ.compDer (KaehlerDifferential.D A positive_dot_set)).compAlgebraMap B
  have hX : ∀ b, algebraMap positive_dot_set k (X b) = d b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A positive_dot_set (algebraMap B positive_dot_set b))) hφ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B positive_dot_set, hbc.lift_eq] at this
    simpa [X] using this
  have hY : ∀ b, algebraMap positive_dot_set k (Y b) = d' b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A positive_dot_set (algebraMap B positive_dot_set b))) hψ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B positive_dot_set, hbc.lift_eq] at this
    simpa [Y] using this
  obtain ⟨u0, hu0⟩ : ∃ u0, δ u0 ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero (Derivation.ext h)
  have hinj : Function.Injective (algebraMap B positive_dot_set) :=
    IsLocalization.injective positive_dot_set p.primeCompl_le_nonZeroDivisors
  have hc : algebraMap B positive_dot_set (δ u0) ≠ 0 := fun h => hu0 (hinj (by rw [h, map_zero]))
  have variable_in_iterated_poly_has_degree_one := fun g => extended_scheme_structure_instance.cramer A B δ hδ positive_dot_set X u0 g
  have discriminant_coeff := fun g => extended_scheme_structure_instance.cramer A B δ hδ positive_dot_set Y u0 g
  simp only [Algebra.smul_def] at variable_in_iterated_poly_has_degree_one discriminant_coeff
  have key := cross_product_identity_scheme_theoretic_main hc (variable_in_iterated_poly_has_degree_one f) (discriminant_coeff f) (variable_in_iterated_poly_has_degree_one u) (discriminant_coeff u)
  apply det_bound_divisibility
  have := congrArg (algebraMap positive_dot_set k) key
  simpa only [map_mul, hX, hY] using this

end bounded_height_framework.scheme_height_bounds.Scheme
