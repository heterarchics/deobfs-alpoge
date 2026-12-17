import Proofs.cyclotomic_height_bounds
import Proofs.ackermann_growth_bounds_5
import Proofs.determinant_height_divisibility

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.polynomial_growth_bounds_4
open gl_scaling_invariance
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
variable {R a n r N e : ℕ} (f_preserves_bound : growth_param_conditions R)
include f_preserves_bound
theorem rational_num_bound (ha : a ≤ A 9 R) (hn : n ≤ R) (hr : r ≤ R) (hN : N ≤ R) (he : e ≤ A 9 R) : ∃ c ≤ A 40 R, polynomial_growth_bound_approximation_growth_bounds c fun M =>
    (a * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * r + 1) * (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e + 9) * (2 * M) + 1) := by
  constructor; constructor; swap
  · repeat' with_reducible first | exact polynomial_growth_bound_approximation_growth_bounds.const _ | exact polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth | apply polynomial_growth_bound_approximation_growth_bounds.add | apply polynomial_growth_bound_approximation_growth_bounds.mul | apply polynomial_growth_bound_approximation_growth_bounds.pow
  repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound
theorem threshold_growth_bounds (ha : a ≤ R) (hn : n ≤ R) : (a * (R + 1) ^ n) ^ (1 + (2 * R + 1) * n + 1 + 1) ≤ A 9 R ∧ 1 + (2 * R + 1) * n + 1 + 1 + 1 ≤ A 9 R := by
  have : R ≤ R := le_rfl
  constructor <;> repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound
end fast_growing_bounds_algebraic.transcendence_flatness_framework.polynomial_growth_bounds_4

namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.flat_vanishing_divisibility
open Matrix almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.N.bounded_integrality matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Finsupp (degree single)
section
variable {k : IntermediateField ℚ ℂ} {D d e m r δ : ℕ} {A ι : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : derivation_eval_structure A N} {G : ι → A}
theorem wt_prod_fubini (h : ∀ i, p_adic_condition k R δ m (D ^ e) (G i)) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (s : Finset ι) :
    p_adic_condition k R δ m (D ^ ((e + 1) * s.card)) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact wt_one_eq_degree
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (G _)]; exact ih.mul (h i) h0 h1 h2
theorem mv_polynomial_eval_membership [Fintype ι] {P : MvPolynomial ι ℂ} (p : P.totalDegree ≤ r) (q : ∀ ν, bounded_integral_element_bounded_integrality k d (P.coeff ν))
    (a : d * (r + 1) ^ Fintype.card ι ∣ D) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (h : ∀ i, p_adic_condition k R δ m D (G i)) :
    p_adic_condition k R δ m (D ^ (1 + (2 * r + 1) * Fintype.card ι + 1 + 1)) (MvPolynomial.aeval G P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', pow_succ]
  refine wt_eq_sum_mul (fun ν hν => p_adic_condition.mul (divisibility_algebra_map ((q ν).up ((dvd_of_mul_right_dvd a).trans (by simp)) (by positivity)))
    (wt_prod_fubini (fun i => ?_) h0 h1 h2 _) h0 h1 h2) ((fast_growing_bounds_algebraic.arithmetical_definability.support_card_bound_total_degree_valuation_eval_degree_root_set p).trans (Nat.le_of_dvd h0 (dvd_of_mul_left_dvd a)))
  exact (p_adic_condition.pow (e := 1) ((pow_one D).symm ▸ h i) h0 h1 h2 _).le h0 h1 (Nat.mul_le_mul_left 2 (fast_growing_bounds_algebraic.arithmetical_definability.sup_subspace_bound p hν i))
end

theorem derivative_evaluation_bound_instance : fast_growing_bounds_algebraic.transcendence_flatness_framework.derivative_evaluation_bound := by
  intro A _ _ N R ι _ n G b b' P Q l Λ k normalized_valuation_ratio_diophantine_approximation_and_valuation d f_preserves_bound val_D_L cd d0 lifted_derivation_apply dg h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero
  haveI := val_D_L.1
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  obtain ⟨D₀, e, s0, integer_matrix_one, total_scale, s1, s2, cancellation_mod_three⟩ : ∃ D₀ e, 0 < D₀ ∧ D₀ ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ e + 1 ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ d ∣ D₀ ∧ (∀ t r, bounded_integral_element_bounded_integrality k D₀ (J t r)) ∧
      ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 0 < D → 0 < δ → (∀ t, p_adic_condition k R δ m D (G t)) → 0 < e ∧
        p_adic_condition k R δ m (D ^ e) (MvPolynomial.aeval G P) ∧ ∀ t r, p_adic_condition k R δ m (D ^ e) (MvPolynomial.aeval G (Q t r)) := by
    have u := fast_growing_bounds_algebraic.transcendence_flatness_framework.polynomial_growth_bounds_4.threshold_growth_bounds f_preserves_bound lifted_derivation_apply (show Fintype.card ι ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation by omega)
    have v := dvd_pow_self (d * (normalized_valuation_ratio_diophantine_approximation_and_valuation + 1) ^ Fintype.card ι) (Nat.succ_ne_zero (1 + (2 * normalized_valuation_ratio_diophantine_approximation_and_valuation + 1) * Fintype.card ι + 1))
    refine ⟨_, _, by positivity, u.1, u.2, dvd_of_mul_right_dvd v, fun t r => ?_, fun D δ m a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A => ⟨Nat.succ_pos _,
      mv_polynomial_eval_membership dg.1 (fun ν => (h1 ν).1) (v.trans a1) a3 a_le_t_minus_invR_times_J_with_Q a2 ackermann_bound_by_A, fun t r =>
        mv_polynomial_eval_membership (dg.2 t r) (fun ν => (h1 ν).2 t r) (v.trans a1) a3 a_le_t_minus_invR_times_J_with_Q a2 ackermann_bound_by_A⟩⟩
    rw [← left_kernel_of_one_minus_eps]
    exact mem_wt_iff_eigenvalue.1 (mv_polynomial_eval_membership (m := 0) (dg.2 t r) (fun ν => (h1 ν).2 t r) dvd_rfl (by positivity) one_pos (one_dvd _) fun i =>
      mem_wt_iff_eigenvalue.2 fun w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ bounded_integral_element_bounded_integrality.up (h4 i) (dvd_mul_right _ _) (by positivity)) [] le_rfl
  have existence_bound_nat_param : bounded_integral_element_bounded_integrality k D₀ l := bounded_integral_element_bounded_integrality.up h2 s1 s0
  have iterated_ack_right_bound : ∀ a, bounded_integral_element_bounded_integrality k D₀ (Λ a) := fun a => bounded_integral_element_bounded_integrality.up (h3 a).1 s1 s0
  have e6_weight_finset : ∀ a r, bounded_integral_element_bounded_integrality k D₀ (R.cons_vector [a] (G (b r))) := fun a r => bounded_integral_element_bounded_integrality.up ((h3 a).2 r) s1 s0
  have e7_weight_finset : ∀ t, bounded_integral_element_bounded_integrality k D₀ (R.ev (G t)) := fun t => bounded_integral_element_bounded_integrality.up (h4 t) s1 s0
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ →
      (∀ t, p_adic_condition k R δ m D (G t)) → p_adic_condition k R δ m (D ^ (e + 1)) (F o)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], fun D δ m a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A => ?x⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((left_kernel_of_one_minus_eps _ _).trans (R.ev.commutes _).symm)), fun D δ m a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A => ?y⟩, fun a t => ?_⟩
    case x =>
      simp only [Option.elim, sub_eq_add_neg]
      exact (wt_one_eq_degree.le (by omega) a_le_t_minus_invR_times_J_with_Q e.zero_le).add (cancellation_mod_three D δ m a1 a2 (by omega) a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A).2.1.neg_2 a3
    case y =>
      have u := cancellation_mod_three D δ m a1 a2 (by omega) a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A
      simp only [Option.elim, sub_eq_add_neg]
      exact (u.2.2 _ _).add (divisibility_algebra_map ((s2 _ _).up (a1.trans (dvd_pow_self D u.1.ne')) (by positivity))).neg_2 a3
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← reduction_coordinate_height_dichotomy, Algebra.smul_def]
    ring
  generalize e + 1 = e' at total_scale f1
  obtain ⟨c, c1, hc⟩ := fast_growing_bounds_algebraic.transcendence_flatness_framework.polynomial_growth_bounds_4.rational_num_bound f_preserves_bound integer_matrix_one (show n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation by omega) val_D_L.2.1 (show N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation by omega) total_scale
  refine ⟨c, c1, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ pair_set_bounded_dependence_structure N M, ∀ r s, bounded_integral_element_bounded_integrality k (D ^ (M + 2))
      (((l * monomial_two_var Λ ν) • (1 : sq_matrix n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine bounded_integral_element_bounded_integrality.add (D := D ^ (M + 1)) ?_ ((s2 _ _).neg_2.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((divisibility_monomial_product (fun a => (iterated_ack_right_bound a).up a1 (by omega)) ν).le (by omega) (mem_pair_set_iff.1 hν)).mul (existence_bound_nat_param.up a1 (by omega))
    · rw [smul_zero]
      exact zero_bounded_integral
  have shift_two : ∀ D, D₀ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have a_le_t_minus_invR_times_J_with_Q := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd a3, dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans a_le_t_minus_invR_times_J_with_Q, (Nat.factorial_le le_self_add).trans a_le_t_minus_invR_times_J_with_Q⟩
  have degree_triple := shift_two _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := integrality_inverse_finite_family (pair_set_bounded_dependence_structure N M) (by positivity) (fun ν hν => det_divisibility_bound_flat_vanishing_divisibility degree_triple.2.2.2
    (n1 _ degree_triple.1 (le_add_self.trans degree_triple.2.2.1) ν hν)) fintype_card_as_ncard
  obtain ⟨g1, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := shift_two D e1 e2
  have square_cubic_bound : ∀ ν ∈ pair_set_bounded_dependence_structure N M, ∀ r s, bounded_integral_element_bounded_integrality k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * monomial_two_var Λ ν) • (1 : sq_matrix n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (det_divisibility_bound_flat_vanishing_divisibility integer_null_vector_existence_result fun i j => ?_).mul (eventually_property_c_at_top ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [one_bounded_integral_bounded_integrality (by positivity), zero_bounded_integral, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, p_adic_condition k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (e7_weight_finset t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have existence_bound_lie_auxiliary := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans eta2_over_eta3_cubed
    have one_le_y_x : ∀ t, bounded_integral_element_bounded_integrality k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.cons_vector (a :: w) (G t) - ∑ r, J t r * R.cons_vector (a :: w) (G (b r))) := fun t => by
      rw [derivation_eval_structure.cons_vector, f2, (is_linear_map R w).map_add, sum_distributes, sum_distributes]
      simp only [(is_linear_map R w).map_smul, smul_eq_mul, derivation_eval_structure.cons_vector]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine integrality_sum_finite (fun o _ => (product_coefficient_leibniz_mod_subring (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ existence_bound_lie_auxiliary) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [derivation_eval_structure.cons_vector, (f1 _).1, zero_mul]; exact zero_bounded_integral
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((f1 _).2 D δ _ g1 existence_bound_lie_auxiliary (by omega) δ0 ih (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, bounded_integral_element_bounded_integrality k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.cons_vector (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (e6_weight_finset a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := product_eval Λ (a :: a' :: w)
        have v3 := z_sub_x_ne_zero (a :: a' :: w) (by simp)
        simp only [left_kernel_of_one_minus_eps, v2] at v3
        refine (congrArg _ (matrix_inverse_solve v3 (x := fun r => R.cons_vector (a :: a' :: w) (G (b r))) ?_ r)).mp
          (divisibility_sum_product (square_cubic_bound ν (mem_pair_set_iff.2 (v1.trans_le hm)) r) (fun s => one_le_y_x (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.cons_vector (a :: w) (G t)) (∑ r, J t r * R.cons_vector (a :: w) (G (b r)))]
    refine (((one_le_y_x t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (divisibility_sum_product (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans analytic_zeta_polynomial_dependence_result)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine integral_set_from_bound (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (g_inverse_lipschitz.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _
end almost_complex_lattice_automorphic.transcendence_flatness_framework.flat_vanishing_divisibility
