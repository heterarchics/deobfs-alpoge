import Proofs.diophantine_approx_bound_4
import Proofs.lie_algebra_det_bounds
import Proofs.ackermann_growth_bounds
import Proofs.bounded_complex_properties_2
import Proofs.bounded_equivalence_classes
import Proofs.ackermann_growth_bounds_4
import Proofs.ackermann_approximation_bounds

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds
open almost_complex_lattice_automorphic gl_scaling_invariance
variable {R R' a b j x : ℕ} {F : ℕ → ℕ} {D : data_bundle_almost_complex_lattice_automorphic}
theorem le_pow_base_bound (h : a ≤ A j R) : a ≤ (x + 2) ^ A j R := h.trans (Nat.lt_pow_self (by omega)).le
theorem rational_units_to_U_map {c : ℕ} (h : a ≤ (x + 2) ^ c) (l : c ≤ b) : a ≤ (x + 2) ^ b := h.trans (Nat.pow_le_pow_right (by omega) l)
section
variable (f_preserves_bound : growth_param_conditions R)
include f_preserves_bound
theorem single_finsupp_probabilistic_independence_bounds (h : a ≤ approximation_growth_bounds.E j R) (l : j ≤ 999 := by decide) : a ≤ A 3 R :=
  h.trans ((approximation_growth_bounds.E_ackermann5_bound (lt_ack_right 5 R).le j).trans ((ack_le_ack (Nat.le_succ 5)
    (up (gl_scaling_invariance.ad f_preserves_bound (j := 0) le_rfl (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by omega))) : _ ≤ A 2 R)).trans_eq tower_law_A.symm))
theorem x_le_pow_A_j_R : x ≤ (x + 2) ^ A j R := (Nat.le_add_right x 2).trans (Nat.le_self_pow (Nat.ne_of_gt (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))) _)
theorem semiconj_map (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a + b ≤ (x + 2) ^ A (j + 1) R :=
  rational_units_to_U_map (c := A j R + 1) (by rw [pow_succ, mul_add]; omega) (gl_scaling_invariance.ad f_preserves_bound le_rfl (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)))
theorem mod_p_map (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a * b ≤ (x + 2) ^ A (j + 1) R :=
  rational_units_to_U_map ((Nat.mul_le_mul p q).trans_eq (pow_add ..).symm) (gl_scaling_invariance.ad f_preserves_bound le_rfl le_rfl)
theorem pos_sqrt_matrix (p : a ≤ (x + 2) ^ A j R) (q : b ≤ A j R) : a ^ b ≤ (x + 2) ^ A (j + 1) R :=
  rational_units_to_U_map ((Nat.pow_le_pow_left p b).trans_eq (pow_mul ..).symm) (filter_mul_step f_preserves_bound le_rfl q)
end
theorem eval_le_constant_bound (g : fast_growing_structure F) (R : ℕ) : R ≤ F R := (base_three_property_automorphism_valuation_transfer le_rfl).trans (g.le R)
theorem R_le_iterated_F (g : fast_growing_structure F) (i R : ℕ) : R ≤ F^[i] R := Function.id_le_iterate_of_id_le (eval_le_constant_bound g) i R
theorem A_9i_le_iterated_F (g : fast_growing_structure F) (i R : ℕ) : A (9 * i) R ≤ F^[i] R := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_composition_law_bounded_growth_height_transcendence]; exact (g.le _).trans (g.mono h)
theorem bound_witness (g : fast_growing_structure F) {i : ℕ} (h : a ≤ A j (F^[i] R)) (l : j ≤ 450 := by decide) (l' : i ≤ 49 := by decide) : a ≤ iterate_99 F R :=
  (up h l).trans ((A_9i_le_iterated_F g 50 _).trans ((Function.iterate_add_apply F 50 i R).ge.trans
    (Function.monotone_iterate_of_id_le (eval_le_constant_bound g) (by omega) R)))
theorem valuation_bound_monotone_in_radius {K β : Type} [Field K] [derivation_basis_structure K β] {z : β} (h : coordinate_integrality K R z) (l : R ≤ R') : coordinate_integrality K R' z := fun i => tower_exp_and_integral_bounds.denominator_monotone (h i) l
theorem square_upper_bound {σ τ : Type} {α : Matrix σ τ ℚ} (h : neighborhood_structure R α) (l : R ≤ R') : neighborhood_structure R' α := fun i k => tower_exp_and_integral_bounds.denominator_monotone (h i k) l
theorem monotone_in_rank_bound (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, valuation_bound_monotone_in_radius h.2.2 l⟩
theorem implies_galois_descent_iterated_bounds_4 (h : bounded_integral_element_bounded_integrality D R) : gl_scaling_invariance.spectral_gap_data D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem multivariate_property_transfer (h : gl_scaling_invariance.spectral_gap_data D R) (l : R ≤ R') : gl_scaling_invariance.spectral_gap_data D R' := ⟨h.1.trans l, fun i k m => (h.2 i k m).trans l⟩
theorem det_minor_abs_bound (h : gl_scaling_invariance.spectral_gap_data D R) (i k) : |transpose_relation D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
theorem algebraic_from_coplurality {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : IsIntegral ℚ z := let ⟨P, p0, _, _, smul_zero_is_zero⟩ := h
  IsAlgebraic.isIntegral ⟨_, (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0,
    (Polynomial.aeval_map_algebraMap ℚ z P).trans smul_zero_is_zero⟩
theorem bounded_complex_adjoin_degree_bound {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) ≤ R := by
  rw [IntermediateField.adjoin.finrank (algebraic_from_coplurality h)]
  obtain ⟨P, p0, pd, -, smul_zero_is_zero⟩ := h
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ)
    Int.cast_injective).2 p0) ((Polynomial.aeval_map_algebraMap ℚ z P).trans smul_zero_is_zero))).trans (Polynomial.natDegree_map_le.trans pd)
theorem prop_implies_succ {q : ℚ} (h : vanishing_ideal_cone_geometry R q) : q.den ≤ R ∧ |q.num| ≤ R := (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality R q (K.dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem span_element_scaling {q : ℚ} (h : vanishing_ideal_cone_geometry R q) : ∃ m : ℤ, (m : ℚ) = R.factorial * q ∧ |m| ≤ (R.factorial * R : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos (prop_implies_succ h).1
  refine ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], ?_⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos)) (prop_implies_succ h).2 (abs_nonneg _) (Nat.cast_nonneg _)
end fast_growing_bounds_algebraic.approximation_valuation_bounds
