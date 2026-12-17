import Proofs.master_hypotheses_bundle
import Proofs.ackermann_growth_bounds
import Proofs.bounded_degree_topological

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
open almost_complex_lattice_automorphic gl_scaling_invariance Matrix
open almost_complex_lattice_automorphic.Top (is_zero_or_monomial good_subspace_with_prime_rank)
open matrix_quadratic_form_bounds (fin_g_coproduct)
open scoped IntermediateField
section
variable (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (U₀ : nat_le_mul_class D.n) (g : ℕ)
def positive_constant_conjugated_matrix_bound (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_quadratic_form_bounds.ring_hom_row_transfer ∧ 0 < c => almost_complex_lattice_automorphic.R.property_B_monotone_in_R h.1 κ h.2
def false_elimination_base := extract_witness_from_existential_bounded_field_degree_framework fun h : False => integer_matrix_properties.floor_log_theta_inverse_over_f h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def false_elimination_with_params (M : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : False => integer_matrix_properties.finite_rank_bound_integer_matrix_properties (g := g) (M := M) (c := 1) (𝒯 := ∅) h.elim h.elim h.elim h.elim h.elim
def false_elimination_variant_1 := extract_witness_from_existential_bounded_field_degree_framework fun h : False => integer_matrix_properties.galois_field_degree_bound h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def false_elimination_variant_2 := extract_witness_from_existential_bounded_field_degree_framework fun h : False => integer_matrix_properties.den h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def false_elimination_variant_3 := extract_witness_from_existential_bounded_field_degree_framework fun h : False => integer_matrix_properties.equals_gram_projection h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim
  h.elim h.elim h.elim g
def uniform_lie_bound_application := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjoint_and_bilinear_forms.hypothesis_pairwise => h g
def integral_root_of_unity_existence_application := extract_witness_from_existential_bounded_field_degree_framework fun h => integer_matrix_properties.adic_convergence_intertwining.modular_triple_existence h g
def apply_finite_dim_galois_bound_to_D_g := extract_witness_from_existential_bounded_field_degree_framework fun h : integer_matrix_properties.isogeny_relation_ideal S => h D g
def apply_existence_refined_params_to_D_g := extract_witness_from_existential_bounded_field_degree_framework fun h : integer_matrix_properties.def_existence_of_refined_params => h D g
def call_finite_fiber_classification_with_D_g := extract_witness_from_existential_bounded_field_degree_framework fun h => integer_matrix_properties.finite_fiber_classification_by_units h D g
def apply_finite_coloring_units_to_D_g := extract_witness_from_existential_bounded_field_degree_framework fun h : integer_matrix_properties.def_conjecture_hypothesis_coercions_4 => h D g
def apply_coloring_adic_condition_to_D_g := extract_witness_from_existential_bounded_field_degree_framework fun h : integer_matrix_properties.bounded_finite_fiber_structure => h D g
def h_apply_property_4 := extract_witness_from_existential_bounded_field_degree_framework fun h : integer_matrix_properties.gl_n_over_l => h D g
def apply_bounded_degree_extension_to_D_g := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjoint_and_bilinear_forms.bounded_degree_extension_property_lie_adjoint_and_bilinear_forms S => h D g
def call_span_integral_adjoint_with_D := extract_witness_from_existential_bounded_field_degree_framework fun h => lie_adjoint_and_bilinear_forms.structure_idempotent_commutation.level_c_preservation h D
def from_master_hypotheses_and_witness_extraction_2 := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjoint_and_bilinear_forms.domain_structural_conditions => h D
def from_master_hypotheses_and_witness_extraction_3 := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjoint_and_bilinear_forms.unitary_finite_order_is_real => h D
def from_false_with_prime (l : ℕ) [Fact l.Prime] := extract_witness_from_existential_bounded_field_degree_framework fun h : False => lie_adjoint_and_bilinear_forms.structure_morphism_data.mixed_sub h.elim h.elim h.elim D l
def from_false := extract_witness_from_existential_bounded_field_degree_framework fun h : False => lie_adjoint_and_bilinear_forms.structure_morphism_data.p_adic_idempotent_existence h.elim h.elim
def from_conj_S_D := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.existence_of_c_n S ∧ is_zero_or_monomial D => valuation_integrality_spectral.B.sc_implies h.1 h.2
def from_conj_S_D_U0_master_hypotheses_and_witness_extraction_2 := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjoint_and_bilinear_forms.existence_x S ∧ good_subspace_with_prime_rank D U₀ => h.1 D U₀ h.2
def from_conj_S_D_U0_master_hypotheses_and_witness_extraction_3 := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjoint_and_bilinear_forms.bounded_set_finiteness S ∧ good_subspace_with_prime_rank D U₀ => h.1 D U₀ h.2
def from_conj_S_D_U0_master_hypotheses_and_witness_extraction_4 := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjoint_and_bilinear_forms.bounded_norm_at_origin_property S ∧ good_subspace_with_prime_rank D U₀ => h.1 D U₀ h.2
def from_conj_S_D_U0_master_hypotheses_and_witness_extraction_5 := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjoint_and_bilinear_forms.existence_of_galois_span_family S ∧ good_subspace_with_prime_rank D U₀ => h.1 D U₀ h.2
def from_with_c0 (c₀ : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjoint_and_bilinear_forms.bounded_degree_bound_property_equivariant_pair_congruence => h D.n D.L (fin_g_coproduct g) c₀ ⟨_, D.mem⟩
end
abbrev exists_le_A_k_R (k R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A k R, P c
abbrev triangular_action_conditions (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c

variable {x u v a b j R : ℕ}
theorem mul_le_pow_add (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u * v ≤ (x + 2) ^ (a + b) := pow_add (x + 2) a b ▸ Nat.mul_le_mul p q
theorem pow_le_pow_mul_master_hypotheses_and_witness_extraction (p : u ≤ (x + 2) ^ a) (n : ℕ) : u ^ n ≤ (x + 2) ^ (a * n) := pow_mul (x + 2) a n ▸ Nat.pow_le_pow_left p n
theorem le_self_pow_one : x ≤ (x + 2) ^ 1 := by rw [pow_one]; omega
theorem evaluate_symmetric_form (a : ℕ) : a ≤ (x + 2) ^ a := (Nat.lt_pow_self (by omega)).le
theorem rho_image_in_adjoin (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u + v ≤ (x + 2) ^ (a + b + 1) := by
  have := p.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := q.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]; nlinarith
theorem lie_ideal_is_full (p : a ≤ A j R) : a.primeFactors.card ≤ A j R := ((Finset.card_le_card fun _ h => Finset.mem_Icc.2
  ⟨Nat.pos_of_mem_primeFactors h, Nat.le_of_mem_primeFactors h⟩).trans_eq (by simp)).trans p
theorem apply_group_element_at_index {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [IntermediateField.adjoin.finrank (h.isIntegral p).tower_top]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z (p := Polynomial.X ^ n - Polynomial.C 1) (by simp [h.pow_eq_one]))
    (Polynomial.X_pow_sub_C_ne_zero p 1)).trans_eq Polynomial.natDegree_X_pow_sub_C
theorem determinant_nat_abs {D : data_bundle_almost_complex_lattice_automorphic} (B : growth_param_conditions R) (s : spectral_gap_data D R) : (transpose_relation D.L ℤ).det.natAbs ≤ A 9 R := by
  have n := s.1
  have e : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => by rw [Int.abs_eq_natAbs]; exact_mod_cast s.2 i j k
  have := det_le (A := transpose_relation D.L ℤ) (abv := AbsoluteValue.abs) (x := (D.n * (D.n * (R * R)) : ℕ)) fun i j => by
    show |∑ a, ∑ b, D.L.c i a b * D.L.c j b a| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * (R * R) : ℕ) : ℤ) fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R * R : ℕ) : ℤ) fun b _ => ?_).trans_eq
        (by simp))).trans_eq (by simp))
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul (e _ _ _) (e _ _ _) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [Fintype.card_fin, AbsoluteValue.abs_apply, Int.abs_eq_natAbs, nsmul_eq_mul] at this
  exact (show _ ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n by exact_mod_cast this).trans
    (filter_mul_step B (A_factorial_bound B (base_three_property_automorphism_valuation_transfer n)) (nat_poly_bound_growth_bound_predicates B (filter_mul_step B (base_three_property_automorphism_valuation_transfer n) (filter_mul_step B (base_three_property_automorphism_valuation_transfer n) (filter_mul_step B (base_three_property_automorphism_valuation_transfer le_rfl) (base_three_property_automorphism_valuation_transfer le_rfl)))) (base_three_property_automorphism_valuation_transfer n)))
theorem inverse_det_in_subring {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subring ℚ} (h : (((transpose_relation D.L ℤ).det.natAbs : ℕ) : ℚ)⁻¹ ∈ Γ) : (transpose_relation D.L ℚ)⁻¹ ∈ Γ.matrix := fun i j => by
  have e : transpose_relation D.L ℚ = (Int.castRingHom ℚ).mapMatrix (transpose_relation D.L ℤ) := by ext; simp [transpose_relation]
  rw [inv_def, Ring.inverse_eq_inv', e, ← RingHom.map_det, ← RingHom.map_adjugate]
  refine Γ.mul_mem ?_ (intCast_mem Γ _)
  rw [Nat.cast_natAbs] at h
  rcases abs_choice (transpose_relation D.L ℤ).det with o | o <;> rw [o] at h
  · exact h
  · rw [Int.cast_neg, inv_neg] at h; exact neg_mem_iff.1 h
end fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
