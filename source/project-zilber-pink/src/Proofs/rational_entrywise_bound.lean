import Proofs.bounded_complex_properties
import Proofs.function_definability

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.E
open Matrix fast_growing_bounds_algebraic fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds fast_growing_bounds_algebraic.K.P Submodule

variable {s : Sc} {i j k R : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ] {q : ℚ}
theorem matrix_eq_entrywise {A : Matrix σ τ ℚ} (h : ∀ x y, vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) (A x y)) : algebraic_element ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
theorem property_z_monotone_in_R (s : Sc) (n : ℕ) {j : ℕ} [h : strong_transcendental_witness ℚ s (fun _ : Unit => q) j] (l : j ≤ n := by first | decide | omega) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 n) q :=
  (cons_bit s n (h := h) l : coordinate_integrality ℚ _ q) ()
instance matrix_inv [DecidableEq σ] [sc_reaches_class s (Fintype.card σ) k] {A : Matrix σ σ ℚ} [h : algebraic_element ℚ s A i] : algebraic_element ℚ s A⁻¹ (max k i + 7) := matrix_eq_entrywise fun x y => by
  have : algebraic_element ℚ s (A.updateRow y (Pi.single x 1)) (i + 1) := matrix_eq_entrywise fun a b => by
    rw [updateRow_apply]
    split_ifs <;> exact property_z_monotone_in_R s _
  have : algebraic_element ℚ s A.det (max k i + 3) := ⟨cons_bit s _⟩
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  exact property_z_monotone_in_R s _
theorem prop_implies_succ (h : q.num.natAbs ≤ R) (h' : q.den ≤ R) : vanishing_ideal_cone_geometry R q := by
  refine ⟨Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num, fun e => ?_, ?_, fun i => ?_, by simp⟩
  · simpa [-map_natCast, -eq_intCast] using congrArg (Polynomial.coeff · 1) e
  · rw [Polynomial.natDegree_sub_C]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (q.pos.trans_le h'))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs <;> rw [abs_le] <;> omega
variable (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number)
include bounded_complex_number_property_holds_root_norm_and_integrality
theorem trace_quadratic_form_ratio (h : vanishing_ideal_cone_geometry R q) : q.den ≤ R ∧ |q.num| ≤ R := (bounded_complex_number_property_holds_root_norm_and_integrality R q (algebraic_element_preserved_forward (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem bounded_integer_abs_le_R {z : ℤ} (h : vanishing_ideal_cone_geometry R (z : ℚ)) : |z| ≤ R := (trace_quadratic_form_ratio bounded_complex_number_property_holds_root_norm_and_integrality h).2
theorem den (h : vanishing_ideal_cone_geometry R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q := by
  obtain ⟨c, e⟩ := Nat.dvd_factorial q.pos (trace_quadratic_form_ratio bounded_complex_number_property_holds_root_norm_and_integrality h).1
  exact ⟨c * q.num, by rw [e]; push_cast; linear_combination -(c : ℚ) * q.den_mul_eq_num⟩
omit bounded_complex_number_property_holds_root_norm_and_integrality
theorem A_composition_law_bounded_growth_height_transcendence (a b R : ℕ) : A a (A b R) = A (a + b) R := (Function.iterate_add_apply _ _ _ _).symm
theorem leaf_2 (w : tensor_ranking_instance_2) (scaling_factor_existence : bounded_field_operations) (B : growth_param_conditions R) {β : Type} [derivation_basis_structure ℝ β] [sc_reaches_class (sc_from_ack_two B) (to_lex_ordering ℝ β) i] {S : β → Prop} (h : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra (sc_from_ack_two B) (fun _ => S) i) {x : β} (m : S x)
    (c : {x | S x}.Countable) : algebraic_element ℝ (sc_from_ack_two B) x (i + 5) := by
  have := (w Unit β _ ((sc_from_ack_two B).f_preserves_bound (i + 2)) (count_in_set _ _ _) (count_in_set _ _ _) (fun _ p => S p.2) (h.comp (Unit × β) Prod.snd _).up.h () () x m).2 c
  rw [show A 2 ((sc_from_ack_two B).tower_10_pow_100 (i + 2)) = (sc_from_ack_two B).tower_10_pow_100 (i + 4) from (A_composition_law_bounded_growth_height_transcendence 2 (i + 2) R).trans (congrArg (A · R) (by omega))] at this
  exact ⟨((sc_from_ack_two B).bounded_succ_instance (i + 4)).symm ▸ scaling_factor_existence.2.1 Unit β _ ((sc_from_ack_two B).f_preserves_bound (i + 4)) (count_in_set _ _ _) (count_in_set _ _ _) () x (·.elim) this.1⟩
end diophantine_approximation_bounds_7.E
