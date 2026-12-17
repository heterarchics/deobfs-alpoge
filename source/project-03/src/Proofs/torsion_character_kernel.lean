import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.lattice_analytic_topology
import Proofs.vanishing_ideal_lifting
import Proofs.vanishing_morphism_equivariant_bijection
import Proofs.teichmuller_polarization
import Proofs.eigenform_lattice_structure
import Proofs.eigenvalue_quotient_action
import Proofs.quotient_endomorphism

set_option linter.unusedSectionVars false
namespace lattice_reindexing_linear_maps.torsion_character_quotient_representation

open galois_stabilizer_arithmetic kz_exponential_property vanishing_ideal_cone_geometry sigma_decomposition_and_lattice ring_automorphism_lifting.K Matrix lattice_reindexing_linear_maps.K
variable {g : ℕ} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {L : intermediate_field_Q_galois_stabilizer_arithmetic} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : pair_of_rational_vectors (Fin g) → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ : group_action_on_matroid L (Fin g)}

noncomputable def polynomial_growth (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => affine_transform Ω (energy_vector l)) fun l l' => by rw [approximation_hypotheses_valuation_definitions.embed_additive_theta_exponential_symmetry, omega_form_additive]).range

theorem kernel_evaluation_formula_torsion_character_quotient_representation (h : eigenform_compatibility_structure e Ω c ε θ) (a : pair_of_rational_vectors (Fin g)) (b : connected_decomposition_group_action (Fin g) 4) :
    ring_automorphism_lifting.K.one_point_coords 4 Ω (replace_form a) b = c * e (theta_term_vanishing_ideal_cone_geometry 4 ε θ a b) := by
  rw [← group_action_lifting.T.polarization_lattice_membership.evaluation_identity_theta_term, theta_term_vanishing_ideal_cone_geometry, theta_term_vanishing_ideal_cone_geometry, map_mul, h.ex, h.sc_nnreal, mul_left_comm]

theorem gaussian_sum_symmetry_identity (h : eigenform_compatibility_structure e Ω c ε θ) (a : pair_of_rational_vectors (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    discrete_gaussian_lattice 4 Ω (affine_transform Ω (replace_form a)) = t • fun b => e (theta_term_vanishing_ideal_cone_geometry 4 ε θ a b) := by
  have k := h.sg.gaussian_power_formula 4 (replace_form a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (complex_exp_ne_zero_complex_exponential_fundamentals _)) fun z : c = 0 => h.sg.even_index_theta_nonzero (m := 4) (by decide)
    four_ne_zero (replace_form a) (funext fun b => by rw [kernel_evaluation_formula_torsion_character_quotient_representation h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (complex_exp_ne_zero_complex_exponential_fundamentals _)).2 k.symm).trans (Eq.trans (congrArg _ ?_) (mul_smul _ _ _).symm)⟩
  exact funext (kernel_evaluation_formula_torsion_character_quotient_representation h a)

theorem surjective_parametrization_of_torsion (h : symmetric_positive_definite_imaginary Ω) (z : Fin g → ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ polynomial_growth Ω) :
    ∃ a, affine_transform Ω (replace_form a) = z := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem tor (h : eigenform_compatibility_structure e Ω c ε θ) : complex_analytic_structure e (polynomial_growth Ω) (discrete_gaussian_lattice 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.lift_equiv_from_images
  obtain ⟨Λ, m, k⟩ := group_action_lifting.T.exists_perfect_closure_with_property h.sg
  obtain rfl : Λ = polynomial_growth Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((polynomial_growth Ω).comap (P : V (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.derivative_injectivity, k.q_bounded_closed_is_compact, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := surjective_parametrization_of_torsion h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := gaussian_sum_symmetry_identity h a
  exact ⟨t, _, ht⟩

theorem existence_with_galois_condition (h : eigenform_compatibility_structure e Ω c ε θ) (co : bounded_dependence_structure ε θ Φ) :
    ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic L) (d u : _) (π : pair_of_rational_vectors (Fin g) ⧸ integer_lattice_vanishing_ideal_cone_geometry (Fin g) →+ main_structure_unitary_approximation_setup A),
      surjective_lattice_quotient_structure e A d (polynomial_growth Ω) (discrete_gaussian_lattice 4 Ω) u ∧ (∀ a : pair_of_rational_vectors (Fin g), tree_truncation_data.map A e rfl (π a) = u (affine_transform Ω (replace_form a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.lift_equiv_from_images
  refine universal_quotient_representation (tor h) (.mk' (fun a => affine_transform Ω (replace_form a)) fun a b => by
    rw [← omega_form_additive]
    refine congrArg (affine_transform Ω) ?_
    ext <;> simp [vanishing_ideal_cone_geometry.replace_form]) (fun a => ?_) (surjective_parametrization_of_torsion h.sg) integral_lattice_valuation.norm_le_one_clears_denominator Φ fun τ σ s a a' q => ?_
  · refine (exists_congr fun l => ?_).trans integral_lattice_valuation.integral_iff_image_in_lattice.symm
    change affine_transform Ω _ = affine_transform Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := gaussian_sum_symmetry_identity h a
    obtain ⟨t', t0, ht'⟩ := gaussian_sum_symmetry_identity h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (discrete_gaussian_lattice 4 Ω (affine_transform Ω (replace_form a)) b) = _ * discrete_gaussian_lattice 4 Ω (affine_transform Ω (replace_form a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end lattice_reindexing_linear_maps.torsion_character_quotient_representation
