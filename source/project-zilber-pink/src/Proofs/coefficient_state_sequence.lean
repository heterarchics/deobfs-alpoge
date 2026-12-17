import Proofs.cyclotomic_height_bounds
import Proofs.ackermann_valuation_transfer
import Proofs.diophantine_approx_bounds_2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic gl_scaling_invariance fast_growing_bounds_algebraic.K
open almost_complex_lattice_automorphic.transcendence_flatness_framework (le_pow_base_bound)
variable {R R' j k n : ℕ} {a b : ℂ} {σ : Type}
theorem coefficient_zero_on_inr (h : vanishing_ideal_cone_geometry R a) : vanishing_ideal_cone_geometry (A j R) a := monotone_nat_index h (base_three_property_automorphism_valuation_transfer le_rfl)
theorem property_N (h : vanishing_ideal_cone_geometry (A j R) a) (e : j ≤ k := by decide) : vanishing_ideal_cone_geometry (A k R) a := monotone_nat_index h (A_monotone_lie_algebra_determinant_bounds e)
theorem p_is_unit {P : MvPolynomial σ ℂ} (h : analytic_path_structure (A j R) P) (e : j ≤ k := by decide) : analytic_path_structure (A k R) P := tower_exp_and_integral_bounds.mv_poly_height_bound_mono h (A_monotone_lie_algebra_determinant_bounds e)
theorem Q_a_le_J (B : growth_param_conditions (A j R)) (i : ℕ) (h : i ≤ 9999 := by omega) : (iterated_ack_right_bound B).tower_10_pow_100 i ≤ A (j + 1) R := (iterated_ack_right_bound_bounded_by_A1 B i h).trans_eq tower_law_A.symm
section
variable (B : growth_param_conditions R)
include B
theorem abs_bound (p : vanishing_ideal_cone_geometry (A j R) a) (q : vanishing_ideal_cone_geometry (A j R) b) : vanishing_ideal_cone_geometry (A (j + 1) R) (a * b) :=
  monotone_nat_index (tower_exp_and_integral_bounds.set_closed_under_mul_representation_galois_scaled_hom p q (ring_hom_agreement_on_vanishing_elements B (by decide))) (((iterated_ack_right_bound (tower_one_lower_bound B (j := j))).approx_star 0 4).trans (Q_a_le_J _ 1))
theorem mem_A_j_div_mem_A_j (p : vanishing_ideal_cone_geometry (A j R) a) (q : vanishing_ideal_cone_geometry (A j R) b) : vanishing_ideal_cone_geometry (A (j + 1) R) (a / b) := (div_eq_mul_inv a b).symm ▸ abs_bound B p (tower_exp_and_integral_bounds.property_preserved_under_inverse q)
theorem mem_A_j_sub_mem_A_j (p : vanishing_ideal_cone_geometry (A j R) a) (q : vanishing_ideal_cone_geometry (A j R) b) : vanishing_ideal_cone_geometry (A (j + 1) R) (a - b) := by
  have : algebraic_element ℂ (iterated_ack_right_bound (tower_one_lower_bound B (j := j))) a 0 := ⟨fun _ => p⟩
  have : algebraic_element ℂ (iterated_ack_right_bound (tower_one_lower_bound B (j := j))) b 0 := ⟨fun _ => q⟩
  exact monotone_nat_index ((fast_growing_bounds_algebraic.K.cons_bit (K := ℂ) (iterated_ack_right_bound (tower_one_lower_bound B (j := j))) 30 (b := a - b) :) ()) (Q_a_le_J _ 30)
theorem cauchy_approximation (p : vanishing_ideal_cone_geometry (A j R) a) (q : n ≤ A j R) : vanishing_ideal_cone_geometry (A (j + 1) R) (a ^ n) := by
  have := tower_exp_and_integral_bounds.bounded_finprod (s := Finset.range n) ((Finset.card_range n).trans_le q) fun _ _ => p
  rw [Finset.prod_const, Finset.card_range] at this
  exact monotone_nat_index this (((iterated_ack_right_bound (tower_one_lower_bound B (j := j))).approx_star 0 4).trans (Q_a_le_J _ 1))
theorem approx_const {P : MvPolynomial σ ℂ} (p : vanishing_ideal_cone_geometry (A j R) a) (q : analytic_path_structure (A j R) P) : analytic_path_structure (A (j + 1) R) (C a * P) :=
  ⟨(smul_eq_C_mul P a ▸ totalDegree_smul_le a P).trans (up q.1 j.le_succ), fun m => (coeff_C_mul m a P).symm ▸ abs_bound B p (q.2 m)⟩
theorem ratio_of_values_A1 {x : σ → ℂ} (h : irreducible_triple_structure.contraction_like_map R x) (i i' : σ) : vanishing_ideal_cone_geometry (A 1 R) (x i / x i') :=
  let ⟨_, _, s, e⟩ := h; mul_div_mul_left _ _ s ▸ mem_A_j_div_mem_A_j B (j := 0) (e i) (e i')
variable [Fintype σ] (c : Fintype.card σ ≤ A j R)
include c
theorem mulVec_single_diag {P : MvPolynomial σ ℂ} {v : σ → ℂ} (p : analytic_path_structure (A j R) P) (q : ∀ i, vanishing_ideal_cone_geometry (A j R) (v i)) : vanishing_ideal_cone_geometry (A (j + 1) R) (eval v P) := by
  classical
  have : sc_reaches_class (iterated_ack_right_bound (tower_one_lower_bound B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : algebraic_element ℂ (iterated_ack_right_bound (tower_one_lower_bound B (j := j))) v 0 := ⟨fun i => q i.1⟩
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound (tower_one_lower_bound B (j := j))) p
  exact monotone_nat_index ((fast_growing_bounds_algebraic.K.cons_bit (K := ℂ) (iterated_ack_right_bound (tower_one_lower_bound B (j := j))) 30 (b := eval v P) :) ()) (Q_a_le_J _ 30)
theorem approx_of_leq_R [DecidableEq σ] {M : Matrix σ σ ℂ} (q : ∀ i l, vanishing_ideal_cone_geometry (A j R) (M i l)) : vanishing_ideal_cone_geometry (A (j + 1) R) M.det := by
  have : sc_reaches_class (iterated_ack_right_bound (tower_one_lower_bound B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : algebraic_element ℂ (iterated_ack_right_bound (tower_one_lower_bound B (j := j))) M 0 := ⟨fun i => q i.1 i.2.1⟩
  exact monotone_nat_index ((fast_growing_bounds_algebraic.K.cons_bit (K := ℂ) (iterated_ack_right_bound (tower_one_lower_bound B (j := j))) 30 (b := M.det) :) ()) (Q_a_le_J _ 30)
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}
theorem and_pm_satisfy (h : bounded_integral_element_bounded_integrality D R) (q : coordinate_integrality ℝ R y) (i l) : vanishing_ideal_cone_geometry (A 2 R) (D.filter_add_step y i l) ∧ vanishing_ideal_cone_geometry (A 2 R) (D.pm y i l) := by
  have : bounded_by_s_class (iterated_ack_right_bound h.1) D.L 0 := ⟨h.2.1⟩
  have : algebraic_element ℝ (iterated_ack_right_bound h.1) y 0 := ⟨q⟩
  exact ⟨(holds_free_lattice_evaluation.bounded_field_operations_property_holds.2.2 _ _ (tower_one_lower_bound h.1 (j := 1))).2 fun x => tower_exp_and_integral_bounds.denominator_monotone ((fast_growing_bounds_algebraic.K.cons_bit (K := ℝ) (iterated_ack_right_bound h.1) 30 (b := D.filter_add_step y) :) (i, l, x)) (iterated_ack_right_bound_bounded_by_A1 _ 30),
    (holds_free_lattice_evaluation.bounded_field_operations_property_holds.2.2 _ _ (tower_one_lower_bound h.1 (j := 1))).2 fun x => tower_exp_and_integral_bounds.denominator_monotone ((fast_growing_bounds_algebraic.K.cons_bit (K := ℝ) (iterated_ack_right_bound h.1) 30 (b := D.pm y) :) (i, l, x)) (iterated_ack_right_bound_bounded_by_A1 _ 30)⟩
theorem pm_det_satisfies (h : bounded_integral_element_bounded_integrality D R) (q : coordinate_integrality ℝ R y) {α : sq_matrix D.n ℚ} (s : neighborhood_structure R α) : vanishing_ideal_cone_geometry (A 3 R) (1 + (le_pow_base_bound α - 1) * D.pm y).det := by
  have B := tower_one_lower_bound h.1 (j := 2)
  have : sc_reaches_class (iterated_ack_right_bound B) D.n 0 := ⟨base_three_property_automorphism_valuation_transfer h.2.1.1⟩
  have : algebraic_element ℂ (iterated_ack_right_bound B) (D.pm y) 0 := ⟨fun i => (and_pm_satisfy h q i.1 i.2.1).2⟩
  have : algebraic_element ℂ (iterated_ack_right_bound B) (le_pow_base_bound α) 0 := ⟨fun i => coefficient_zero_on_inr (P.algebraic_element_preserved_forward (Rat.castHom ℂ) (s i.1 i.2.1))⟩
  exact monotone_nat_index ((fast_growing_bounds_algebraic.K.cons_bit (K := ℂ) (iterated_ack_right_bound B) 30 (b := (1 + (le_pow_base_bound α - 1) * D.pm y).det) :) ()) (Q_a_le_J _ 30)

theorem monotone_cyclotomic_field_height_bounds (e : R ≤ R') : cyclotomic_field_class R ≤ cyclotomic_field_class R' := IntermediateField.adjoin.mono _ _ _ fun _ h => monotone_nat_index h e
theorem enhanced_hypothesis_with_factorial_unit.up {K} (h : enhanced_hypothesis_with_factorial_unit K R) (e : R ≤ R') : enhanced_hypothesis_with_factorial_unit K R' := ⟨h.1, h.2.1.trans e, h.2.2.imp fun _ h => ⟨h.1.trans e, h.2⟩⟩
theorem cyclic_vector_property_cartan_subalgebra_spectral.up {K K' q} {α g : sq_matrix n ℚ} (h : cyclic_vector_property_cartan_subalgebra_spectral K q α g) (e : K ≤ K') : cyclic_vector_property_cartan_subalgebra_spectral K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem monotone_in_rank_bound (h : bounded_integral_element_bounded_integrality D R) (e : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => tower_exp_and_integral_bounds.denominator_monotone (h.2.2 i) e⟩
theorem up_cyclotomic_field_height_bounds_5 (h : irreducible_triple_structure.main_structure_valuation_subgroup_factorization D R y) (e : R ≤ R') : irreducible_triple_structure.main_structure_valuation_subgroup_factorization D R' y := ⟨h.1, fun i => tower_exp_and_integral_bounds.denominator_monotone (h.2 i) e⟩

def polynomial_growth_bound_approximation_growth_bounds (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem polynomial_growth_bound_approximation_growth_bounds.const (n : ℕ) : polynomial_growth_bound_approximation_growth_bounds n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth : polynomial_growth_bound_approximation_growth_bounds 1 fun X => X := fun _ _ => (pow_one _).ge
theorem polynomial_growth_bound_approximation_growth_bounds.mul (h : polynomial_growth_bound_approximation_growth_bounds c f) (h' : polynomial_growth_bound_approximation_growth_bounds c' g) : polynomial_growth_bound_approximation_growth_bounds (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem polynomial_growth_bound_approximation_growth_bounds.add (h : polynomial_growth_bound_approximation_growth_bounds c f) (h' : polynomial_growth_bound_approximation_growth_bounds c' g) : polynomial_growth_bound_approximation_growth_bounds (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem polynomial_growth_bound_approximation_growth_bounds.pow (h : polynomial_growth_bound_approximation_growth_bounds c f) (n : ℕ) : polynomial_growth_bound_approximation_growth_bounds (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
end fast_growing_bounds_algebraic.transcendence_flatness_framework
