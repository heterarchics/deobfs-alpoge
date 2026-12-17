import Proofs.multivar_poly_aeval_lift
import Proofs.eval_aeval_substitution
import Proofs.homogeneous_degree_poly
import Proofs.root_height_bounds
import Proofs.root_height_bounds_3

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds.homogeneous_height_bounds
open D Polynomial

variable {F : Type} [Field F]

section measure_minkowski_constructions
variable [NumberField F]

private theorem ht_nonneg_iteration_height_bounds (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x := by
  unfold diophantine_approximation_height_bounds.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_one_iteration_height_bounds : diophantine_approximation_height_bounds.ht (1 : F) = 0 := by
  unfold diophantine_approximation_height_bounds.ht; rw [Height.logHeight₁_one, zero_div]

private theorem ht_zero_heights_valuations_kahler_3 : diophantine_approximation_height_bounds.ht (0 : F) = 0 := by
  unfold diophantine_approximation_height_bounds.ht; rw [Height.logHeight₁_zero, zero_div]

private theorem ht_add_le_heights_valuations_kahler (x y : F) : diophantine_approximation_height_bounds.ht (x + y) ≤ Real.log 2 + diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [show ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F by
    exact_mod_cast NumberField.totalWeight_eq_finrank F] at h
  unfold diophantine_approximation_height_bounds.ht
  rw [show Real.log 2 = Module.finrank ℚ F * Real.log 2 / Module.finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private theorem height_mul_le_add_heights_valuations_kahler_2 (x y : F) : diophantine_approximation_height_bounds.ht (x * y) ≤ diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y := by
  unfold diophantine_approximation_height_bounds.ht
  rw [← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

private theorem height_inv_eq_root_height_and_homogeneous_degree (x : F) : diophantine_approximation_height_bounds.ht x⁻¹ = diophantine_approximation_height_bounds.ht x := by
  unfold diophantine_approximation_height_bounds.ht; rw [Height.logHeight₁_inv]

private theorem height_div_le_root_height_and_homogeneous_degree (x y : F) : diophantine_approximation_height_bounds.ht (x / y) ≤ diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y := by
  rw [div_eq_mul_inv]
  have h := height_mul_le_add_heights_valuations_kahler_2 x y⁻¹
  rwa [height_inv_eq_root_height_and_homogeneous_degree] at h

private theorem log_two_le_one_height_and_lattice_definitions : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem height_nat_cast_le_iteration_height_bounds {n N : ℕ} (hn : n ≤ N) : diophantine_approximation_height_bounds.ht (n : F) ≤ N := by
  have h : diophantine_approximation_height_bounds.ht (n : F) ≤ n * Real.log 2 := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, ht_zero_heights_valuations_kahler_3, le_refl]
    | succ n ih =>
      push_cast
      have h := ht_add_le_heights_valuations_kahler (n : F) 1
      rw [ht_one_iteration_height_bounds] at h
      have := ih (by omega)
      linarith
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h2 := log_two_le_one_height_and_lattice_definitions
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

private theorem poly_height_nonneg_root_height_and_homogeneous_degree (H : (analytic_growth_bounds F)[X]) : 0 ≤ polynomial_in_X_height H := by
  unfold polynomial_in_X_height height_of_mv_polynomial
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_iteration_height_bounds _

private theorem height_ratio_bound_root_height_and_homogeneous_degree {P c : Fin 3 → F} {a : F} (hP : ∀ k, P k = a * c k) (ha : a ≠ 0)
    {i j : Fin 3} (hi : P i ≠ 0) {B : Fin 3 → ℝ} (hB : ∀ k, diophantine_approximation_height_bounds.ht (c k) ≤ B k) {M : ℝ} (hM : 0 ≤ M)
    (h_lift_preserves_pair : ∀ k l, k ≠ l → B k + B l ≤ M) : diophantine_approximation_height_bounds.ht (P j / P i) ≤ M := by
  have hci : c i ≠ 0 := by
    intro h; apply hi; rw [hP i, h, mul_zero]
  rw [hP j, hP i, mul_div_mul_left _ _ ha]
  by_cases hij : j = i
  · subst hij; rw [div_self hci, ht_one_iteration_height_bounds]; exact hM
  · exact (height_div_le_root_height_and_homogeneous_degree _ _).trans ((add_le_add (hB j) (hB i)).trans (h_lift_preserves_pair j i hij))

end measure_minkowski_constructions

private theorem homogeneous_eval_scaling_homogeneous_poly_house_bounds {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    (a : F) (c : Fin 3 → F) : MvPolynomial.eval (fun k => a * c k) G = a ^ N * MvPolynomial.eval c G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree := hH.degree_eq_sum_deg_support hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← total_coeff_degree]
  ring

private theorem lift_is_identity (H : (analytic_growth_bounds F)[X]) : lift F H = H := by
  have e : (MvPolynomial.map (algebraMap F F) : analytic_growth_bounds F →+* analytic_growth_bounds F) = RingHom.id _ :=
    RingHom.ext fun p => by rw [Algebra.algebraMap_self, MvPolynomial.map_id]; rfl
  simp only [lift, e, Polynomial.map_id]
theorem height_ratio_bound_main [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : ℕ}
    (hu : u ≤ N) (boolean_component_weight : v ≤ N) (hc : MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0) {P : Fin 3 → F}
    (hPG : MvPolynomial.eval P G = 0) {i j : Fin 3} (hi : P i ≠ 0) :
    diophantine_approximation_height_bounds.ht (P j / P i) ≤ 2 * polynomial_in_X_height (normalized_aeval G u v) + 3 * (N + 1) ^ 2 ∨
      ∃ s t : F, branch_scalar (normalized_aeval G u v) 1 s t = 0 ∧
        diophantine_approximation_height_bounds.ht (P j / P i) ≤ 2 * polynomial_in_X_height (normalized_aeval G u v) + 3 * (N + 1) ^ 3 * (1 + diophantine_approximation_height_bounds.ht t) := by
  have hF : monic_homogeneous_degree_condition 1 N (normalized_aeval G (u : F) (v : F)) := homogeneous_poly_degree_divisibility hH hc
  have h_gap_strict : 0 ≤ polynomial_in_X_height (normalized_aeval G (u : F) (v : F)) := poly_height_nonneg_root_height_and_homogeneous_degree _
  have hu' : diophantine_approximation_height_bounds.ht (u : F) ≤ N := height_nat_cast_le_iteration_height_bounds hu
  have hv' : diophantine_approximation_height_bounds.ht (v : F) ≤ N := height_nat_cast_le_iteration_height_bounds boolean_component_weight
  have nonvanishing_log_representation := log_two_le_one_height_and_lattice_definitions
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have complex_sign_to_zmod2 : ∀ a b d : F, branch_scalar (normalized_aeval G (u : F) (v : F)) a b d =
      (MvPolynomial.eval ![(u : F), 1, (v : F)] G)⁻¹ * MvPolynomial.eval ![a + u * b, b, d + v * b] G := by
    intro a b d
    have h := lift_eval_inverse_relation F G (u : F) (v : F) a b d
    simp only [lift_is_identity, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  obtain ⟨x, hx0⟩ : ∃ x : F, P 0 = x + u * P 1 := ⟨P 0 - u * P 1, by ring⟩
  obtain ⟨z, hz2⟩ : ∃ z : F, P 2 = z + v * P 1 := ⟨P 2 - v * P 1, by ring⟩
  have vec_eq_p : ![x + u * P 1, P 1, z + v * P 1] = P := by
    ext k; fin_cases k <;> simp [hx0, hz2]
  by_cases hx : x = 0
  ·
    subst hx
    left
    have hM : (0 : ℝ) ≤ 2 * polynomial_in_X_height (normalized_aeval G (u : F) (v : F)) + 3 * (N + 1) ^ 2 := by positivity
    by_cases hy : P 1 = 0
    · have hP0 : P 0 = 0 := by rw [hx0, hy, mul_zero, add_zero]
      have ha : P 2 ≠ 0 := by
        intro h2; apply hi; fin_cases i <;> simp [hP0, hy, h2]
      refine height_ratio_bound_root_height_and_homogeneous_degree (c         := ![0, 0, 1]) (a := P 2) (B := fun _ => 0) ?_ ha hi ?_ hM ?_
      · intro k; fin_cases k <;> simp [hP0, hy]
      · intro k; fin_cases k <;> simp [ht_zero_heights_valuations_kahler_3, ht_one_iteration_height_bounds]
      · intro k l _
        show (0 : ℝ) + 0 ≤ _
        linarith
    · have h_z_nonzero : branch_scalar (normalized_aeval G (u : F) (v : F)) 0 (P 1) z = 0 := by
        rw [complex_sign_to_zmod2, vec_eq_p, hPG, mul_zero]
      have hzy : diophantine_approximation_height_bounds.ht (z / P 1) ≤ polynomial_in_X_height (normalized_aeval G (u : F) (v : F)) + (N + 1) ^ 2 := by
        by_cases hz : z = 0
        · rw [hz, zero_div, ht_zero_heights_valuations_kahler_3]; positivity
        · rw [← inv_div, height_inv_eq_root_height_and_homogeneous_degree]
          exact height_bound_rational_root_homogeneous hF hz h_z_nonzero
      have h2 : diophantine_approximation_height_bounds.ht (z / P 1 + v) ≤ 1 + (polynomial_in_X_height (normalized_aeval G (u : F) (v : F)) + (N + 1) ^ 2) + N := by
        have := ht_add_le_heights_valuations_kahler (z / P 1) (v : F)
        linarith
      refine height_ratio_bound_root_height_and_homogeneous_degree (c := ![(u : F), 1, z / P 1 + v]) (a := P 1)
        (B := ![(N : ℝ), 0, 1 + (polynomial_in_X_height (normalized_aeval G (u : F) (v : F)) + (N + 1) ^ 2) + N]) ?_ hy hi ?_ hM ?_
      · intro k; fin_cases k
        · simp [hx0, mul_comm]
        · simp
        · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2]
          field_simp
      · intro k; fin_cases k
        · simpa using hu'
        · simp [ht_one_iteration_height_bounds]
        · simpa using h2
      · have hsq : 2 * (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
        intro k l exists_compatible_beta
        fin_cases k <;> fin_cases l <;> simp at exists_compatible_beta ⊢ <;> nlinarith
  ·
    right
    have hN : N ≠ 0 := by
      rintro rfl
      have h0 : G.totalDegree = 0 := Nat.le_zero.mp hH.totalDegree_le
      have hC : G = MvPolynomial.C (G.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      apply hc
      rw [hC, MvPolynomial.eval_C]
      rw [hC, MvPolynomial.eval_C] at hPG
      exact hPG
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    set s := P 1 / x with hs
    set t := z / x with ht
    have hPc : ∀ k, P k = x * ![1 + u * s, s, t + v * s] k := by
      intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hx0, hs]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
        field_simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2, hs, ht]
        field_simp
    have hst : branch_scalar (normalized_aeval G (u : F) (v : F)) 1 s t = 0 := by
      rw [complex_sign_to_zmod2]
      have h := homogeneous_eval_scaling_homogeneous_poly_house_bounds hH x ![1 + u * s, s, t + v * s]
      rw [show (fun k => x * ![1 + u * s, s, t + v * s] k) = P from (funext hPc).symm, hPG] at h
      have h' : MvPolynomial.eval ![1 + u * s, s, t + v * s] G = 0 := by
        rcases mul_eq_zero.mp h.symm with h1 | h1
        · exact absurd (pow_eq_zero_iff hN |>.mp h1) hx
        · exact h1
      rw [h', mul_zero]
    refine ⟨s, t, hst, ?_⟩
    have quadratic_form_bound_by_rank := number_field_root_height_bound hF hst
    have alternative_bound_from_bundle_holds := ht_nonneg_iteration_height_bounds t
    have hsn := ht_nonneg_iteration_height_bounds s
    have h0 : diophantine_approximation_height_bounds.ht (1 + u * s) ≤ 1 + N + diophantine_approximation_height_bounds.ht s := by
      have h1 := ht_add_le_heights_valuations_kahler (1 : F) (u * s)
      have h2 := height_mul_le_add_heights_valuations_kahler_2 (u : F) s
      rw [ht_one_iteration_height_bounds] at h1
      linarith
    have h2 : diophantine_approximation_height_bounds.ht (t + v * s) ≤ 1 + N + diophantine_approximation_height_bounds.ht t + diophantine_approximation_height_bounds.ht s := by
      have h1 := ht_add_le_heights_valuations_kahler t (v * s)
      have h2 := height_mul_le_add_heights_valuations_kahler_2 (v : F) s
      linarith
    have m_ge_three : (1 : ℝ) ≤ (N + 1) ^ 3 := by nlinarith
    have h_poly_ineq_2 : 2 * ((N : ℝ) + 1) + 2 * (N + 1) ^ 2 ≤ 3 * (N + 1) ^ 3 := by nlinarith
    have hmt : diophantine_approximation_height_bounds.ht t ≤ (N + 1) ^ 3 * diophantine_approximation_height_bounds.ht t := by nlinarith
    have hM : (0 : ℝ) ≤ 2 * polynomial_in_X_height (normalized_aeval G (u : F) (v : F)) + 3 * (N + 1) ^ 3 * (1 + diophantine_approximation_height_bounds.ht t) := by
      have : (0 : ℝ) ≤ 3 * (N + 1) ^ 3 * (1 + diophantine_approximation_height_bounds.ht t) := mul_nonneg (by positivity) (by linarith)
      linarith
    refine height_ratio_bound_root_height_and_homogeneous_degree hPc hx hi
      (B := ![1 + N + diophantine_approximation_height_bounds.ht s, diophantine_approximation_height_bounds.ht s, 1 + N + diophantine_approximation_height_bounds.ht t + diophantine_approximation_height_bounds.ht s]) ?_ hM ?_
    · intro k; fin_cases k
      · simpa using h0
      · exact le_rfl
      · simpa using h2
    · intro k l exists_compatible_beta
      fin_cases k <;> fin_cases l <;> simp at exists_compatible_beta ⊢ <;> nlinarith

end bounded_height_framework.diophantine_height_bounds.homogeneous_height_bounds
