import Proofs.valuation_galois_conjugation
import Proofs.valuation_ring_lift

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex
variable {T : structure_equiv_lift} {a : Fin (T.n + 1) → T.R} {J : T.R}

def is_special_element_def (a : Fin (T.n + 1) → T.R) (J : T.R) : Prop := (∀ b, T.cyclic_vector_property_cartan_subalgebra_spectral 1 (a b)) ∧ ∀ t : Fin T.n → T.F,
  (∀ b, T.φ (t b) = T.ι (a b.succ) / T.ι (a 0)) → T.ι J = T.ι (a 0) ^ (T.k * (T.n + 1)) * T.atom_2 t
theorem is_special_element_def.map (h : is_special_element_def a J) {σ Φ} (s : T.approximation_property_teichmuller_lift_congruence σ Φ) : is_special_element_def (fun b => Φ (a b)) (Φ J) := ⟨fun b => s.2.1 _ _ (h.1 b), fun t' e => by
  choose t ht using fun b : Fin T.n => growth_factor_growth_sequence_moments (h.1 b.succ) (h.1 0)
  rw [← ext_iota_commutes, h.2 t ht, map_mul, map_pow, ext_iota_commutes, s.2.2 t t' fun b => by rw [e, ht, map_div₀, ext_iota_commutes, ext_iota_commutes]]⟩
theorem is_special_element_def.eq (h : is_special_element_def a J) {a' J'} (h' : is_special_element_def a' J') (n : a 0 ≠ 0) (n' : a' 0 ≠ 0) (e : ∀ b, a b * a' 0 = a' b * a 0) :
    J' * a 0 ^ (T.k * (T.n + 1)) = J * a' 0 ^ (T.k * (T.n + 1)) := local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by
  choose t ht using fun b : Fin T.n => growth_factor_growth_sequence_moments (h.1 b.succ) (h.1 0)
  rw [map_mul, map_mul, h.2 t ht, h'.2 t fun b => by
    rw [ht, div_eq_div_iff ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 n) ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 n'), ← map_mul, ← map_mul, e], map_pow, map_pow]
  ring)
theorem is_special_element_def.digit_weighted_with_piecewise_gamma (h : is_special_element_def a J) : T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) J := by
  choose t ht using fun b : Fin T.n => growth_factor_growth_sequence_moments (h.1 b.succ) (h.1 0)
  have q := h.2 t ht
  obtain ⟨j, f, g, u, v, e⟩ := (T.range_characterization_of_embedding _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [atom_2, e] at q
  by_cases c : g = 0
  · rw [local_inclusion_map_is_injective_graded_algebra_evaluation_complex (q.trans (by simp [c] : _ = T.ι 0))]; exact fun _ _ => by simp
  have d := mul_reverses_order (mul_reverses_order (trace_power_mul_index (h.1 0) (T.k * (T.n + 1))) T.nu_nonzero_parabolic.2) u
  rw [one_mul, ← local_inclusion_map_is_injective_graded_algebra_evaluation_complex (show T.ι (J * g) = T.ι (a 0 ^ _ * T.ν * f) by
    rw [map_mul, q, map_mul, map_mul, map_pow, mul_assoc, mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 c), mul_assoc])] at d
  have := graded_map_of_graded_component d
  rw [map_mul, graded_map_of_graded_component v, ← Polynomial.monomial_mul_monomial, mul_left_inj' (by simpa using c)] at this
  simpa [this] using graded_map_coeff_is_graded J (T.k * (T.n + 1) + 1)

theorem main_result_from_fn (fn : homomorphism_compatibility) : valuation_frobenius_approximation.galois_equivariance_statement_valuation_frobenius_approximation := by
  rintro D C M T o m p t is σ y y' u Ψ g g' k - ⟨property_embedding_monotone_in_R, frobenius_lift_degree_bound_result, mk⟩ li
  obtain ⟨d, h⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  obtain ⟨d', h'⟩ := (o.inj.2 _).1 ⟨g', rfl⟩
  obtain ⟨u', w, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u k).1
  have p2 := Nat.mul_pos p p
  have lv : ∀ g, ∀ γ ∈ D.tag_of M, o.mat g = map_int_to_rat γ.1 → g ∈ m.Γ := fun g γ a e => (is.tag_of g).2 ⟨γ, a, by rw [e, one_mul, mul_one]⟩
  have key : ∀ y, ∃ s : ℂ, s ≠ 0 ∧ ∀ j, ∀ f ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral j f → Ψ f = f → T.ev y (T.ρ g' (Ψ (T.ρ g⁻¹ f))) = s ^ j * T.ev y f := fun y => by
    obtain ⟨_, v, n, e⟩ := pair_surjectivity_mod zero_ring_subsingleton (T := transfer_from_class C) k (Nat.mul_pos p2 (pow_pos h.1 2)) ((t.mul_right _).mul_right _) _
      (o.im.1.le ⟨g'⁻¹ • y, rfl⟩)
    obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
    obtain ⟨_, v', n', e'⟩ := (transfer_from_class C).tot _ σ _ _ u p2 (t.mul_right _) k _ (h.2.1.2 _ (C.wf _ _ _ _ n).1)
    obtain ⟨r, q, -, c⟩ := map_submodule_by_linear fn h h' p2 (t.mul_right _) w.c w.symm.c w.i ((equiv_iff_rational_matrix_eq w.c w.c).1 li) n n' e
      (relation_M_transitive (approx_cong_mul e' congruent_mod_N_refl) (w.inv _ p2).2)
    rw [← o.eqv, ← o.eqv, smul_inv_smul] at q
    obtain ⟨s₂, q₂⟩ := mk M m.Γ p lv _ _ r q (relation_M_transitive c e')
    obtain ⟨s₁, q₁⟩ := mk (M * d ^ 2) (m.Γ.comap (MulAut.conj g).toMonoidHom) (Nat.mul_pos p (pow_pos h.1 2)) (fun a γ b z =>
      let ⟨γ', b', z'⟩ := unit_for h b
      lv (g * a * g⁻¹) γ' b' (by rw [map_mul, map_mul, z, z', mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])) _ _ v n
      (mul_assoc M M _ ▸ e)
    refine ⟨s₂ / s₁, by simp, fun j f b dg z => ?_⟩
    have e1 := (property_embedding_monotone_in_R.2.1 _ _ (rho_invariant (g := g⁻¹) dg) s₁ _).symm.trans (q₁ _ fun a r => by
      rw [← rho_mul_graded_algebra_evaluation_complex, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_graded_algebra_evaluation_complex, b (g * a * g⁻¹) r])
    rw [rho_ev_commute g⁻¹, inv_inv, ← q₂ f b, z, show T.ev _ f = _ from dg s₂ y] at e1
    rw [rho_ev_commute, div_pow, div_mul_eq_mul_div, ← e1, mul_div_cancel_left₀ _ (by simp)]
  have val_D_L := fun y i => (key y).choose_spec.2 1 _ (m.z_in_gamma_invariant i) (m.integer_matrix_one i) (frobenius_lift_degree_bound_result i)
  refine fun i => (T.ρ g').injective ((ev_eq_implies_f_eq_f fun y => ?_).trans (rho_inv g' _).symm)
  obtain ⟨I, n, -⟩ := m.derivative_injectivity y
  rw [map_mul, mul_ne_zero_iff] at n
  have n0 : m.z (I 0) ≠ 0 := fun z => n.1 (by rw [z, map_zero])
  have j : is_special_element_def (fun b => m.z (I b)) (m.J I) := ⟨fun b => m.integer_matrix_one _, m.jac I⟩
  have delta_x_expansion_sum := j.map property_embedding_monotone_in_R
  simp only [frobenius_lift_degree_bound_result] at delta_x_expansion_sum
  have e := congrArg (T.ev y) (j.eq (((j.map (o.can.1 g⁻¹)).map property_embedding_monotone_in_R).map (o.can.1 g')) n0 (by simpa using n0) fun b => ev_eq_implies_f_eq_f fun x =>
    (map_mul _ _ _).trans (((congrArg _ (val_D_L x _)).trans (by ring)).trans ((congrArg (· * _) (val_D_L x _)).symm.trans (map_mul _ _ _).symm)))
  rw [map_mul, map_mul, map_pow, map_pow] at e
  replace e := (congrArg (· * _) ((key y).choose_spec.2 _ _ (m.congruence_vanishing_with_moment_data I) j.digit_weighted_with_piecewise_gamma (mul_right_cancel₀ (pow_ne_zero _ n0)
    (j.eq delta_x_expansion_sum n0 n0 fun _ => rfl)))).symm.trans (e.trans (congrArg (_ * · ^ _) (val_D_L y _)))
  rw [val_D_L, pow_one, mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero (T.k * (T.n + 1)) (key y).choose_spec.1) n.2)
    (pow_ne_zero (T.k * (T.n + 1)) n.1)) (show _ * (key y).choose = _ * 1 by linear_combination e), one_mul]

theorem main_implication_1_conclusion (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (p1 : matrix_quadratic_form_bounds.F.poly_q) (g_at_base : matrix_quadratic_form_bounds.F.nullstellensatz_over_countable_field) (field_special_element_in_closure : F.special_element_in_closure) (c2 : F.main_rank_bound) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (ib : integral_dependence_bounded_ratio) (proper_subgroup_existence : eventual_multiplication_by_coordinates)
    (inverse_determinant_scalar : germ_bijection_existence) (sg : prime_valuation_condition_subgroup_valuation_equivalence) (k_leq_R_bound : valuation_equivalence_property) : matrix_degree_bounded.main_implication_1_adic_valuation_splitting := fun ⟨_, _, _, _, fn, cartan_element_bracket_action, _, dep, _, _, _, _, _, sp, _⟩ =>
  have trace_zero_sl2_subalgebra := opaque_identity_main_conclusion property_N field_special_element_in_closure combined_symplectic_specialization_result (trivial_consequence_F c2) cartan_element_bracket_action (factorization_exponent_stability_result sp)
  all_functions_satisfy_property property_N field_special_element_in_closure (trivial_consequence_F c2) inverse_determinant_scalar sg of_card_le_r to_witness group_element_valuation_transfer_property transfer_prop_a main_conjunction_surjectivity_injectivity_galois k_leq_R_bound (move fn) trace_zero_sl2_subalgebra (opaque_proposition_assertion_2 property_N combined_symplectic_specialization_result field_special_element_in_closure inverse_determinant_scalar sg of_card_le_r to_witness star transfer_prop_b main_conjunction_surjectivity_injectivity_galois galois_automorphism_existence trace_zero_sl2_subalgebra)
    (opaque_proposition_assertion_3 property_N (move fn) (opaque_property_from_element dep proper_subgroup_existence inverse_determinant_scalar transfer_prop_b (property_C_monotone p1 g_at_base ib) main_conjunction_surjectivity_injectivity_galois))

end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
