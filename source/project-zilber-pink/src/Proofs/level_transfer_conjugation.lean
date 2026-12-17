import Proofs.sieve_congruence
import Proofs.bounded_field_degree_2
import Proofs.inductive_relation_sieve
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing MvPowerSeries
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
open frobenius_lift_framework (map_int_to_rat)
open algebraic_group_decomposition.special_vectors_and_weights (group_map_ring_hom_preserves_membership)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L M N N' d : ℕ} {r : PerfectoidData e.toLoc} {𝔞 : local_data_structure_p_adic_valuation_galois_2 r N}
  {P P' Q Q' : triplet_structure e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : sq_matrix e.s.N A}
theorem level_4_to_level_5_transfer (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) hensel_lift_structure) (aut : algebraic_group_decomposition.integral_lattice_basis_property) : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) valuation_subring := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X.sieve_level_predicate.up ( (k.tower_le_prod ((sieve_bound_30k aut).tower_le_prod (sieve_bound_30k algebraic_group_decomposition.graded_ring_existence))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := factorial_invertible_in_subring_bounded (e := e) κ.leaf_2 l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.h_mu_property κ.w_is).iterate_R_ge_two
  have w := u _ o
  have w' := u ℂ (factorial_invertible_in_subring_bounded κ.leaf_2 l j fun _ => trivial)
  rw [(v _ ⊤ (factorial_invertible_in_subring_bounded κ.leaf_2 l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (factorial_invertible_in_subring_bounded κ.leaf_2 l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (one_weight_support_and_adic_conditions (Λ := ⊤)).1
  have q : ∀ {δ : sq_matrix e.s.N ℤ} {k k₀ : sq_matrix e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (map_weight_support_and_adic_conditions_3 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, group_map_ring_hom_preserves_membership j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (group_map_ring_hom_preserves_membership j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact regular_scalar_cancellation (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀)
namespace hensel_lift_structure
variable (κ : hensel_lift_structure e)
include κ
variable (local_ring_membership_result : local_ring_group_membership_condition e)
include local_ring_membership_result
end hensel_lift_structure
theorem existence_of_conjugate_element (κ : hensel_lift_structure e) (coherence_axiom_holds : prop_at_level_sieve_and_relation_foundation (rfl : strong_equivalence_and_integral_property = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e) (s : 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q) {g} (u : g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) :
    ∃ 𝔟 : local_data_structure_p_adic_valuation_galois_2 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.good_tuple_structure_polynomial_representation_and_determinant_solvers (P.apply_group_element_at_index g) (Q.apply_group_element_at_index g) := by
  have w : ∀ h G, e.unit_congruence_pair ⊤ 𝔞.b h G → e.unit_congruence_pair ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (conjugation_identity_for κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, period_domain_seminorm_axiom_bundle P h 𝔞.b → period_domain_seminorm_axiom_bundle (P.apply_group_element_at_index g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (coherence_axiom_holds.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (conjugation_identity_for κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, z, k, z', k', integer_null_vector_existence_result, existence_bound_lie_auxiliary, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', eq_field_map_congruence t g, eq_field_map_congruence t' g, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, z, k, z', k', integer_null_vector_existence_result, existence_bound_lie_auxiliary, ⟨T.1, relation_transform_under_group_action T.2 g⟩,
    ⟨T'.1, (conjugation_identity_for κ u N).symm ▸ relation_transform_under_group_action T'.2 g⟩, l⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
