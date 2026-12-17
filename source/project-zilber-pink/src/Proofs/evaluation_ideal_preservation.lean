import Proofs.derivation_lift_frame_structure
import Proofs.graded_algebra_evaluation
import Proofs.distinguished_set_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.evaluation_ideal_algebraicity
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is algebraic_closure_Q_in_C)
variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic}

theorem secondary_result (m : T.main_structure_graded_algebra_evaluation_complex) {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ algebraic_closure_Q_in_C) (f : T.R) : T.ev x f ∈ algebraic_closure_Q_in_C := by
  have hA : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ algebraic_closure_Q_in_C := fun a ha =>
    m.infl_bound_via_A (S := algebraic_closure_Q_in_C.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x (algebraMap algebraic_closure_Q_in_C T.R c) ∈ algebraic_closure_Q_in_C from by rw [AlgHom.commutes]; exact c.2) h ha
  let φ : m.A ⊤ ⊤ →+* algebraic_closure_Q_in_C := ((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict algebraic_closure_Q_in_C fun a => hA a a.2
  have i : IsIntegral algebraic_closure_Q_in_C (T.ev x f) := (m.all_elements_integral f).map_of_comp_eq φ (T.ev x : T.R →+* ℂ) (by ext; rfl)
  have : Algebra.IsIntegral ℚ algebraic_closure_Q_in_C := Algebra.IsAlgebraic.isIntegral
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ i)

theorem monotone_sub (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {C : D.galois_descent_data_approximation_admissibility} {M : ℕ} {m : T.main_structure_graded_algebra_evaluation_complex} (p : 0 < M) (d : 3 ∣ M)
    (hm : Is o 1 C M m) (x : T.X) (h : D.matrix_entrywise_bounded_analytic (o.pr x)) : polynomial_data_structure x := by
  obtain ⟨a, e, hz, -⟩ := hm.deriv_coefficient_vanishing
  obtain ⟨s, hs⟩ := hz x
  obtain ⟨I, hI, -⟩ := m.derivative_injectivity x
  have h0 : T.ev x (m.z (I 0)) ≠ 0 := by rw [map_mul] at hI; exact left_ne_zero_of_mul hI
  have t : matrix_degree_bounded.transpose_2 (D := D) (D' := D) 1 (o.pr x) = o.pr x := by simp [matrix_degree_bounded.transpose_2]
  rw [t] at hs
  obtain ⟨u, hu⟩ : ∃ u : ℂˣ, u.1 = (T.ev x (m.z (I 0)))⁻¹ := ⟨.mk0 _ (inv_ne_zero h0), rfl⟩
  have hq : ∀ i, T.ev (u • x) (m.z i) ∈ algebraic_closure_Q_in_C := fun i => by
    have : T.ev (u • x) (m.z i) = ∏ j, (C.θ M (o.pr x) (e i j) / C.θ M (o.pr x) (e (I 0) j)) := by
      rw [show T.ev (u • x) (m.z i) = u.1 ^ 1 * T.ev x (m.z i) from m.integer_matrix_one i u x, Finset.prod_div_distrib, hu, hs, hs]
      rw [hs] at h0
      have := left_ne_zero_of_mul h0
      have := right_ne_zero_of_mul h0
      field_simp
    rw [this]
    exact prod_mem fun j _ => transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result C p d h _ _
  rintro a c ⟨j, f, -, g, -, hf, hg, n, -, k⟩
  have : c = T.ev (u • x) f / T.ev (u • x) g := by
    rw [show T.ev (u • x) f = u.1 ^ j * T.ev x f from hf u x, show T.ev (u • x) g = u.1 ^ j * T.ev x g from hg u x, ← k]
    have := u.ne_zero
    field_simp
  rw [this]
  exact mem_algebraicClosure_iff.1 (div_mem (secondary_result m hq f) (secondary_result m hq g))

end almost_complex_lattice_automorphic.evaluation_subspace.evaluation_ideal_algebraicity
