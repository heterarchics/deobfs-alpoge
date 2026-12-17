import Mathlib
import Proofs.valuation_transfer_prop
import Proofs.add_valuation_conversion
import Proofs.injective_fderiv_property
import Proofs.valuation_integral_closure_4
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.multivariate_degree_bounds
import Proofs.pderiv_degree_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.valuation_approximation_3

open MvPolynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.M elliptic_torsion_conjecture.E elliptic_torsion_conjecture.G IntermediateField elliptic_torsion_conjecture.M.explicit_xi_derivations

noncomputable section

section torsion_valuation_setup
variable {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (z : ℕ) (η : Fin 10 → slash_automatic_continuation_factor)

theorem eta_component_in_set {j : Fin 10} (hj : j.val + 1 < z) : η j ∈ adjoin_intermediate_field_strict z η :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

theorem derivation_vanishes_on_subalgebra (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) = 0) : ∀ x ∈ adjoin_intermediate_field_strict z η, d x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => exact d.map_algebraMap c
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem derivation_preserves_subalgebra_valuation_approximation_4 (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) ∈ adjoin_intermediate_field_strict z η) : ∀ x ∈ adjoin_intermediate_field_strict z η, d x ∈ adjoin_intermediate_field_strict z η := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => rw [d.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem derivation_factors_through_subalgebra (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (hk : ∀ x ∈ adjoin_intermediate_field_strict z η, d x = 0) :
    ∃ exponent_phase : Derivation (adjoin_intermediate_field_strict z η) slash_automatic_continuation_factor slash_automatic_continuation_factor, ⇑exponent_phase = ⇑d := by
  let L : slash_automatic_continuation_factor →ₗ[adjoin_intermediate_field_strict z η] slash_automatic_continuation_factor :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def]
        have : d (algebraMap (adjoin_intermediate_field_strict z η) slash_automatic_continuation_factor c) = 0 := hk _ c.2
        rw [this, mul_zero, add_zero] }
  exact ⟨Derivation.mk' L fun a b => d.leibniz a b, rfl⟩

theorem derivation_image_is_in_subring (w : Fin 10) (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (hk : ∀ x ∈ adjoin_intermediate_field_strict z η, d x ∈ adjoin_intermediate_field_strict z η)
    (hσ : d (η w) ∈ adjoin_intermediate_field_strict z η) : derivation_preserves_polynomial_image (κ := adjoin_intermediate_field_strict z η) (η w) (d.restrictScalars ℤ) := by
  intro p
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1),
    (Polynomial.C ⟨d (p.coeff j), hk _ (p.coeff j).2⟩ * Polynomial.X ^ j +
      Polynomial.C (p.coeff j * (j : adjoin_intermediate_field_strict z η) * ⟨d (η w), hσ⟩) * Polynomial.X ^ (j - 1)), ?_⟩
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Derivation.coe_restrictScalars, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_natCast,
    Algebra.algebraMap_self, RingHom.id_apply, IntermediateField.algebraMap_apply]
  rw [show (algebraMap ℕ slash_automatic_continuation_factor) j = (j : slash_automatic_continuation_factor) from rfl]
  ring

theorem adjoin_equals_target_field (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}).restrictScalars ℚ = adjoin_intermediate_field_field_extension_existence_3 z η := by
  refine (IntermediateField.adjoin_adjoin_left ℚ (η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  rw [adjoin_intermediate_field_field_extension_existence_3]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff, fin_lt_set_10]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j.val + 1 < z
    · exact Or.inl ⟨j, h, rfl⟩
    · right; congr 1; ext; omega

omit [CharZero slash_automatic_continuation_factor] in
theorem valuation_inequality_under_derivation (nu : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (e : ℕ) (d : Derivation ℤ slash_automatic_continuation_factor slash_automatic_continuation_factor)
    (h : ∀ f : slash_automatic_continuation_factor, nu f ≤ nu (d f) + ((e : ℤ) : WithTop ℤ)) :
    ∀ (k : ℤ) (f : slash_automatic_continuation_factor), valuation_bound_by_exp nu k f → valuation_bound_by_exp nu (k - e) (d f) := by
  intro k f hf
  unfold valuation_bound_by_exp at *
  have h1 := le_trans hf (h f)
  cases bilinear_form_action_on_basis : nu (d f) with
  | top => exact le_top
  | coe b =>
    rw [bilinear_form_action_on_basis, ← WithTop.coe_add] at h1
    have : k ≤ b + e := by exact_mod_cast h1
    exact_mod_cast (show k - e ≤ b by omega)

end torsion_valuation_setup

section Gen
variable {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor]

theorem int_lt_withtop_succ {k : ℤ} {x : WithTop ℤ} (h : ((k : ℤ) : WithTop ℤ) < x) : ((k + 1 : ℤ) : WithTop ℤ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe b => have : k < b := by exact_mod_cast h
             exact_mod_cast (show k + 1 ≤ b by omega)

theorem valuation_trivial_on_rationals_valuation_approximation_4 {z : ℕ} {η : Fin 10 → slash_automatic_continuation_factor} {σ : slash_automatic_continuation_factor} (nu : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (π : slash_automatic_continuation_factor)
    (prime_lift : valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) σ nu π) : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ slash_automatic_continuation_factor c) = 0 := by
  intro c hc
  have := prime_lift.1 (algebraMap ℚ (adjoin_intermediate_field_strict z η) c) (by simpa using hc)
  rwa [← IsScalarTower.algebraMap_apply] at this

theorem valuation_vanishes_on_aeval {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → slash_automatic_continuation_factor} (hG : global_witt_condition z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation slash_automatic_continuation_factor (WithTop ℤ)) (π : slash_automatic_continuation_factor)
    (prime_lift : valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π) (p : MvPolynomial (Fin 10) ℤ) :
    valuation_bound_by_exp nu 0 (aeval η p) := by
  have hQ := valuation_trivial_on_rationals_valuation_approximation_4 nu π prime_lift
  have hs : ∀ x ∈ adjoin_subalgebra_field_extension_existence_3 z η, 0 ≤ nu x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      by_cases h : j.val + 1 < z
      · exact elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.valuation_nonneg_on_residue_field nu prime_lift.1 ⟨η j, eta_component_in_set z η h⟩
      · have : j = w := Fin.ext (by simp [fin_lt_set_10] at hj; omega)
        subst this; exact prime_lift.2.1
    | algebraMap c => exact elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.valuation_nonneg_on_residue_field nu hQ c
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (nu.map_add x y)
    | mul x y _ _ hx hy => rw [nu.map_mul]; exact add_nonneg hx hy
  have hη : ∀ i, valuation_bound_by_exp nu 0 (η i) := fun i => by
    simpa [valuation_bound_by_exp] using elliptic_torsion_conjecture.G.valuation_nonnegativity_and_derivations.valuation_nonneg_on_integral_elements nu (adjoin_subalgebra_field_extension_existence_3 z η) hs (hG.2.2.1 i)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ slash_automatic_continuation_factor a = algebraMap ℚ slash_automatic_continuation_factor (a : ℚ) by simp]
    exact valuation_rational_valuation_approximation_4 nu hQ _
  | add p q hp hq => rw [map_add]; exact valuation_add_le_valuation_approximation_4 nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using valuation_mul_valuation_approximation_4 nu hp (hη n)

theorem transfer {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → slash_automatic_continuation_factor} (hG : global_witt_condition z δ ξ m η)
    (G : MvPolynomial (Fin 10) ℤ) (h : aeval η G = 0) : aeval ξ G = 0 := by
  have := hG.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G)
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at this
  exact this h

theorem differentiation_commutes_with_ring_hom (p : mv_poly_fin5 ℤ) : map (algebraMap ℤ ℚ) (D ℤ p) = D ℚ (map (algebraMap ℤ ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : D ℤ (C a : mv_poly_fin5 ℤ) = 0 := by
      rw [show (C a : mv_poly_fin5 ℤ) = algebraMap ℤ (mv_poly_fin5 ℤ) a from rfl, Derivation.map_algebraMap]
    have h2 : D ℚ (C (algebraMap ℤ ℚ a) : mv_poly_fin5 ℚ) = 0 := by
      rw [show (C (algebraMap ℤ ℚ a) : mv_poly_fin5 ℚ) = algebraMap ℚ (mv_poly_fin5 ℚ) (algebraMap ℤ ℚ a) from rfl,
        Derivation.map_algebraMap]
    rw [h1, map_zero, map_C, h2]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    have hX : map (algebraMap ℤ ℚ) (D ℤ (X n)) = D ℚ (X n) := by
      fin_cases n <;> simp [D_k_Xi_explicit]
    rw [Derivation.leibniz, map_add, map_mul, map_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hX, hp, map_X]

theorem iterated_derivative_aeval_agrees (y : Fin 5 → slash_automatic_continuation_factor) (j : ℕ) (i : Fin 5) :
    aeval y ((D ℤ)^[j] (X i)) = aeval y ((D ℚ)^[j] (X i)) := by
  have : ∀ p : mv_poly_fin5 ℤ, map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) = (D ℚ)^[j] (map (algebraMap ℤ ℚ) p) := by
    induction j with
    | zero => intro p; rfl
    | succ j ih => intro p; rw [Function.iterate_succ_apply', differentiation_commutes_with_ring_hom, ih, Function.iterate_succ_apply']
  rw [← aeval_map_algebraMap ℚ, this, map_X]

theorem weighted_mv_polynomial_eval (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → slash_automatic_continuation_factor) (μ : ℕ) (i : Fin 5) :
    aeval η (bind₁ lam (weighted_mv_polynomial μ i)) / (μ.factorial : slash_automatic_continuation_factor) =
      evaluate_lam_second_half lam η i - ev (evaluate_lam_first_half lam η) (difference_of_lam_evaluations lam η) μ (taylor_series_of_element (X i)) := by
  have hf : (μ.factorial : slash_automatic_continuation_factor) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hf]
  simp only [weighted_mv_polynomial, ev, taylor_series_of_element, map_sub, map_mul, map_sum, map_pow, map_natCast, second_half_variable, first_half_variable,
    bind₁_X_right, PowerSeries.coeff_mk, map_smul, aeval_bind₁, aeval_X, evaluate_lam_second_half, evaluate_lam_first_half, difference_of_lam_evaluations]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j.factorial ∣ μ.factorial :=
      Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hj)
    have differentiability_of_specific_matrix_map : (j.factorial : slash_automatic_continuation_factor) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_div hj' differentiability_of_specific_matrix_map, iterated_derivative_aeval_agrees, Algebra.smul_def, map_inv₀, map_natCast]
    field_simp
    rw [mul_comm]; rfl

theorem derivation_chain_rule_valuation_approximation_4 (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (η : Fin 10 → slash_automatic_continuation_factor) (p : MvPolynomial (Fin 10) ℤ) :
    d (aeval η p) = ∑ j, aeval η (pderiv j p) * d (η j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ slash_automatic_continuation_factor a = algebraMap ℚ slash_automatic_continuation_factor (a : ℚ) by simp, d.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

end Gen

section Main
open elliptic_torsion_conjecture.M.total_degree_bounds_2

theorem main_result_assembly_valuation_approximation_4 (h_deriv_rep_poly_field : elliptic_torsion_conjecture.E.derivation_represented_by_polynomial_field_extension_existence_3_2) (h_filtered_ideal : elliptic_torsion_conjecture.E.filtered_ideal_structure_field_extension_existence_3_2) (h_valuation_bound_6 : elliptic_torsion_conjecture.E.valuation_bound_on_filtered_level_field_extension_existence_3_2) (h_deriv_membership : elliptic_torsion_conjecture.M.derivative_solution_membership_in_set) :
    elliptic_torsion_conjecture.M.transfer_structure_and_integral_closure := by
  intro F _ _ y q h_g_exists_2 h_g_bound helper_prop_in_P z δ ξ lam mu m hδ hz hSt slash_automatic_continuation_factor _ _ η d all_evals_vanish hr0 h_matrix_identity_2 w hw diagonal_neg_x i hi n n'
    hn hn' quadratic_form_real_part_nonnegativity nu π prime_lift h_nu_pos
  by_contra H
  push_neg at H
  set Y := evaluate_lam_first_half lam η with h_diff_at_11
  set Q := evaluate_lam_second_half lam η with hq_exists
  have hQ := valuation_trivial_on_rationals_valuation_approximation_4 nu π prime_lift
  have hO := valuation_vanishes_on_aeval all_evals_vanish w hw nu π prime_lift
  have hy : ∀ j, valuation_bound_by_exp nu 0 (Y j) := fun j => hO _
  have hq : ∀ j, valuation_bound_by_exp nu 0 (Q j) := fun j => hO _
  have hr : ∀ Z : Fin 5 → slash_automatic_continuation_factor, aeval Z (poly_f ℤ) = 0 → 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 := by
    intro Z h; simp [poly_f, x0_2, x1_2] at h; linear_combination h
  have hhy_2 := hr Y hr0.1
  have hrq := hr Q hr0.2
  have kernel_nonzero : ∀ Z : Fin 5 → slash_automatic_continuation_factor, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 0 ≠ 0 ∧ Z 0 ≠ 1 := by
    intro Z morphism_evaluation_at_points
    exact ⟨fun h => by rw [h] at morphism_evaluation_at_points; simp at morphism_evaluation_at_points, fun h => by rw [h] at morphism_evaluation_at_points; simp at morphism_evaluation_at_points⟩
  have ht : valuation_bound_by_exp nu 1 (Q 0 - Y 0) := by
    have h0 : ((0 : ℤ) : WithTop ℤ) < nu (Q 0 - Y 0) := h_nu_pos
    have := int_lt_withtop_succ h0
    simpa [valuation_bound_by_exp] using this
  have hg : ∀ j ∈ ({2, 3, 4} : Finset (Fin 5)),
      valuation_bound_by_exp nu ((delta_pow_28 δ : ℕ) + 1) (ev Y (Q 0 - Y 0) (delta_pow_28 δ) (taylor_series_of_element (X j)) - Q j) := by
    intro j hj
    have h1 := H j hj
    rw [weighted_mv_polynomial_eval] at h1
    have h3 := valuation_neg_valuation_approximation_4 nu (int_lt_withtop_succ (k := ((delta_pow_28 δ : ℕ) : ℤ)) (by exact_mod_cast h1))
    rw [neg_sub] at h3
    exact h3
  have hwz : w.val < z := by omega
  have h_nk_plus_k_bound : ∀ x ∈ adjoin_intermediate_field_strict z η, d w x = 0 := derivation_vanishes_on_subalgebra z η (d w) fun j hj => by
    rw [h_matrix_identity_2 w hwz j (by omega), if_neg (fun h => by subst h; omega)]
  obtain ⟨exponent_phase, iterated_deriv_eq⟩ := derivation_factors_through_subalgebra z η (d w) h_nk_plus_k_bound
  have hσ1 : d w (η w) = 1 := by rw [h_matrix_identity_2 w hwz w hwz, if_pos rfl]
  have pred_trace : Transcendental (adjoin_intermediate_field_strict z η) (η w) :=
    elliptic_torsion_conjecture.M.valuation_subring_residue.transcendental_via_nonzero_derivation exponent_phase (by rw [iterated_deriv_eq, hσ1]; exact one_ne_zero)
  have homomorphism_lift_via_surjection := adjoin_equals_target_field z η w hw
  have hfin : FiniteDimensional (IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}) slash_automatic_continuation_factor := by
    have h := all_evals_vanish.2.2.2.2.1; rw [← homomorphism_lift_via_surjection] at h; exact h
  have hrank : Module.finrank (IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}) slash_automatic_continuation_factor ≤ sq_2 δ := by
    have h := all_evals_vanish.2.2.2.2.2.1; rw [← homomorphism_lift_via_surjection] at h; exact h
  set e := Module.finrank (IntermediateField.adjoin (adjoin_intermediate_field_strict z η) {η w}) slash_automatic_continuation_factor
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ j : Fin 10, j.val < z → ∀ (k : ℤ) (f : slash_automatic_continuation_factor), valuation_bound_by_exp nu k f → valuation_bound_by_exp nu (k - e) (d j f) := by
    intro j hj
    have hgen : ∀ l : Fin 10, l.val + 1 < z → d j (η l) ∈ adjoin_intermediate_field_strict z η := fun l hl => by
      rw [h_matrix_identity_2 j hj l (by omega)]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    have hσ : d j (η w) ∈ adjoin_intermediate_field_strict z η := by
      rw [h_matrix_identity_2 j hj w hwz]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    exact valuation_inequality_under_derivation nu e ((d j).restrictScalars ℤ)
      (elliptic_torsion_conjecture.G.valuation_derivation_inequality_instance (adjoin_intermediate_field_strict z η) slash_automatic_continuation_factor (η w) pred_trace hfin nu π prime_lift _
        (derivation_image_is_in_subring z η w (d j) (derivation_preserves_subalgebra_valuation_approximation_4 z η (d j) hgen) hσ))
  have local_cont_diff_congruence : ∀ (Z : Fin 5 → F) (if_then_pick : Fin 5 → Fin 10), (∀ j, aeval ξ (lam (if_then_pick j)) = Z j) →
      aeval Z (second_deriv_exists_at ℤ) ≠ 0 → aeval η (bind₁ (fun j => lam (if_then_pick j)) (second_deriv_exists_at ℤ)) ≠ 0 := by
    intro Z if_then_pick morphism_evaluation_at_points h_measure_bound h0
    apply h_measure_bound
    have := transfer all_evals_vanish _ h0
    rw [aeval_bind₁] at this
    have hf : (fun j => aeval ξ (lam (if_then_pick j))) = Z := funext morphism_evaluation_at_points
    rwa [hf] at this
  have aeval_lam_eq_y : ∀ j, aeval ξ (lam (Fin.castAdd 5 j)) = y j := fun j => by rw [hSt.2.2.1]; exact Fin.append_left y q j
  have h_quadratic_eq : ∀ j, aeval ξ (lam (Fin.natAdd 5 j)) = q j := fun j => by
    rw [hSt.2.2.1]; exact Fin.append_right y q j
  have h_cast_result := local_cont_diff_congruence y (Fin.castAdd 5) aeval_lam_eq_y h_g_exists_2.2
  have h_nat_add_bound := local_cont_diff_congruence q (Fin.natAdd 5) h_quadratic_eq h_g_bound.2
  have h_obtained_19 : aeval Y (second_deriv_exists_at ℤ) ≠ 0 := by rw [aeval_bind₁] at h_cast_result; exact h_cast_result
  have h_bound_128 : aeval Q (second_deriv_exists_at ℤ) ≠ 0 := by rw [aeval_bind₁] at h_nat_add_bound; exact h_nat_add_bound
  have htne : Q 0 - Y 0 ≠ 0 := by
    intro h0; apply helper_prop_in_P
    have := transfer all_evals_vanish (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) (by rw [map_sub]; exact h0)
    rw [map_sub, aeval_lam_eq_y, h_quadratic_eq] at this; exact this
  have hΔ : aeval η (distance_approximation_bounds z m) ≠ 0 := by
    intro h0
    have := transfer all_evals_vanish _ h0
    simp only [distance_approximation_bounds, map_prod] at this
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 this
    exact (hSt.2.2.2.2 j (by simpa [fin_ge_suffix] using hj)).2 hj0
  have h_u_le_pow13 : psi_alpha z lam m η ≠ 0 := mul_ne_zero (mul_ne_zero hΔ h_obtained_19) h_bound_128
  obtain ⟨coordinate_cell, hnl, -⟩ := elliptic_torsion_conjecture.M.unique_solution_existence slash_automatic_continuation_factor (d w) Y h_obtained_19
  have hC := h_filtered_ideal F slash_automatic_continuation_factor z δ ξ lam mu m η (by omega) hSt.2.1 hSt.2.2.2.1 all_evals_vanish h_u_le_pow13
  have delta_addition_formula : ∀ k φ ψ, φ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k → ψ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k → φ + ψ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k :=
    fun k φ ψ h1 h2 => ((hC.1 k).2 φ ψ h1 h2).1
  have dual_pair_neg : ∀ k φ, φ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k → -φ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k :=
    fun k φ h => ((hC.1 k).2 φ φ h h).2
  have submodule_finite_rank_le : ∀ k φ ψ, φ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k → ψ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k → φ - ψ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k :=
    fun k φ ψ h1 h2 => by rw [sub_eq_add_neg]; exact delta_addition_formula k _ _ h1 (dual_pair_neg k _ h2)
  have h_dual_pair : ∀ k, (0 : slash_automatic_continuation_factor) ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k := fun k => (hC.1 k).1
  have image_set_monotone : ∀ k k' φ, k ≤ k' → φ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k → φ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k' :=
    fun k k' φ h hφ => hC.2.2.1 k k' h hφ
  have eval_set_mul_mem : ∀ k k' k'' φ ψ, φ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k → ψ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k' → k + k' ≤ k'' →
      φ * ψ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k'' := fun k k' k'' φ ψ h1 h2 h3 => image_set_monotone _ _ _ h3 (hC.2.1 k k' φ ψ h1 h2)
  have h_dual_pair_step : ∀ k φ, φ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k → exponent_phase φ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η (k + 2) := fun k φ h => by
    rw [iterated_deriv_eq]; exact hC.2.2.2 (d w) w hwz (h_matrix_identity_2 w hwz) k φ h
  have h_dual_sep : ∀ (c : ℚ) k, algebraMap ℚ slash_automatic_continuation_factor c ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k := fun c k =>
    image_set_monotone 0 k _ (Nat.zero_le _) ⟨C c, by simp, by simp⟩
  have sigmoid_lt_one_x : ∀ j, (lam j).totalDegree ≤ 1 := fun j => (hSt.2.1.1 j).1.totalDegree_le
  have total_degree_le_3 : (second_deriv_exists_at ℤ).totalDegree ≤ 3 := by
    unfold second_deriv_exists_at x3 x4; exact le_trans (sub_totalDegree_le_max (totalDegree_pow_le_mul 3 (totalDegree_X_le_one _)) (totalDegree_pow_le_mul 2 (totalDegree_X_le_one _))) (by norm_num)
  have h_degree_bound_52 : (distance_approximation_bounds z m).totalDegree ≤ 10 * δ := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j hj =>
      ((elliptic_torsion_conjecture.E.iterated_derivative_bounds.total_degree_pderiv_le j (m j)).trans (Nat.sub_le _ _)).trans
        (hSt.2.2.2.1 j (by simpa [fin_ge_suffix] using hj)).2.1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hby : (bind₁ (fun j => lam (Fin.castAdd 5 j)) (second_deriv_exists_at ℤ)).totalDegree ≤ 3 :=
    (bind1_totalDegree_le _ (fun j => sigmoid_lt_one_x _) _).trans total_degree_le_3
  have hbq : (bind₁ (fun j => lam (Fin.natAdd 5 j)) (second_deriv_exists_at ℤ)).totalDegree ≤ 3 :=
    (bind1_totalDegree_le _ (fun j => sigmoid_lt_one_x _) _).trans total_degree_le_3
  set scaled_distance_bound := distance_approximation_bounds z m * bind₁ (fun j => lam (Fin.castAdd 5 j)) (second_deriv_exists_at ℤ) *
    bind₁ (fun j => lam (Fin.natAdd 5 j)) (second_deriv_exists_at ℤ) with cont_diff_congr
  have aeval_eq_psi_alpha : aeval η scaled_distance_bound = psi_alpha z lam m η := by
    simp only [cont_diff_congr, map_mul, aeval_bind₁, psi_alpha]; rfl
  have total_degree_bound_5 : scaled_distance_bound.totalDegree ≤ 10 * δ + 6 := (mul_totalDegree_le_add (mul_totalDegree_le_add h_degree_bound_52 hby) hbq).trans (by omega)
  have fint : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 19 * δ → aeval η p ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := by
    intro p hp
    refine ⟨map (algebraMap ℤ ℚ) (p * scaled_distance_bound), (degree_bound_with_log_term _ _).trans ((mul_totalDegree_le_add hp total_degree_bound_5).trans (by omega)), ?_⟩
    rw [aeval_map_algebraMap, map_mul, aeval_eq_psi_alpha, pow_one, mul_div_assoc, div_self h_u_le_pow13, mul_one]
  have h_r_bound_le_qy : Y 1 ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := fint _ ((sigmoid_lt_one_x _).trans (by omega))
  have h_q_plus_one_bound : Q 1 ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := fint _ ((sigmoid_lt_one_x _).trans (by omega))
  have flat_subproperty_from_valuation_separation : Q 0 - Y 0 ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := by
    have := fint (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) ((sub_totalDegree_le_max (sigmoid_lt_one_x _) (sigmoid_lt_one_x _)).trans (by omega))
    rwa [map_sub] at this
  have h_aeval_in_dual : aeval Q (second_deriv_exists_at ℤ) ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := by
    have := fint _ (hbq.trans (by omega)); rwa [aeval_bind₁] at this
  choose G hG using h_deriv_rep_poly_field F slash_automatic_continuation_factor z δ ξ m η (d w) w (by omega) hSt.2.2.2.1 all_evals_vanish hΔ hwz (h_matrix_identity_2 w hwz)
  have fderiv_of_smooth_map_differentiable : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 1 → exponent_phase (aeval η p) ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := by
    intro p hp
    refine ⟨(∑ j, map (algebraMap ℤ ℚ) (pderiv j p) * G j) *
      map (algebraMap ℤ ℚ) (bind₁ (fun j => lam (Fin.castAdd 5 j)) (second_deriv_exists_at ℤ) *
        bind₁ (fun j => lam (Fin.natAdd 5 j)) (second_deriv_exists_at ℤ)), ?_, ?_⟩
    · refine (mul_totalDegree_le_add ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
        mul_totalDegree_le_add ((degree_bound_with_log_term _ _).trans ((elliptic_torsion_conjecture.E.iterated_derivative_bounds.total_degree_pderiv_le j p).trans (Nat.sub_le _ _)))
          (hG j).1)) ((degree_bound_with_log_term _ _).trans (mul_totalDegree_le_add hby hbq))).trans ?_
      nlinarith
    · rw [pow_one, eq_div_iff h_u_le_pow13, ← aeval_eq_psi_alpha, iterated_deriv_eq, derivation_chain_rule_valuation_approximation_4]
      simp only [cont_diff_congr, map_mul, map_sum, aeval_map_algebraMap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hG j).2]; ring
  have h_deriv_in_dual : exponent_phase (Y 0) ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := fderiv_of_smooth_map_differentiable _ (sigmoid_lt_one_x _)
  have h_gen_diff_sep : exponent_phase (Q 0) ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := fderiv_of_smooth_map_differentiable _ (sigmoid_lt_one_x _)
  have hBK : ∀ Z : Fin 5 → slash_automatic_continuation_factor, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 1 ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 →
      ∀ a b, matrix_from_element_and_half (Z 0) a b ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := by
    intro Z morphism_evaluation_at_points jac_det_field a b
    rw [← aeval_eq_2 nu hQ morphism_evaluation_at_points]
    have hc : Z 1 * Z 0 * (Z 0 - 1) = 1 / 2 := by linear_combination morphism_evaluation_at_points / 2
    have h2 : (2 : slash_automatic_continuation_factor) ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 0 := by simpa using h_dual_sep 2 0
    have hh : (2⁻¹ : slash_automatic_continuation_factor) ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := by simpa using h_dual_sep 2⁻¹ 1
    have h1 : (1 : slash_automatic_continuation_factor) ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := by simpa using h_dual_sep 1 1
    fin_cases a <;> fin_cases b <;> simp [sl3_matrix_instance, sl3_matrix_from_parameters, x1_2, discriminant_coeff, x0_2, hc] <;>
      (first | exact h_dual_pair 1 | exact jac_det_field | exact dual_pair_neg 1 _ hh | exact dual_pair_neg 1 _ h1 |
        exact eval_set_mul_mem 0 1 1 _ _ h2 jac_det_field (by norm_num))
  have eval_ne_zero := hBK Y hhy_2 h_r_bound_le_qy
  have h_b_ne_zero := hBK Q hrq h_q_plus_one_bound
  have hnab : ∀ Z : Fin 5 → slash_automatic_continuation_factor, (∀ a b, matrix_from_element_and_half (Z 0) a b ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1) → exponent_phase (Z 0) ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 →
      ∀ k (v : Fin 3 → slash_automatic_continuation_factor), (∀ r, v r ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k) → ∀ r, modified_derivative_sequence exponent_phase (Z 0) v r ∈ dual_basis_structure_galois_valuation_descent z δ lam m η (k + 2) := by
    intro Z hB moller_character_formula k v ratio_le_sum_cross r
    simp only [modified_derivative_sequence, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine submodule_finite_rank_le _ _ _ (h_dual_pair_step k _ (ratio_le_sum_cross r)) (eval_set_mul_mem 1 (k + 1) _ _ _ moller_character_formula (delta_addition_formula _ _ _ (delta_addition_formula _ _ _
      (eval_set_mul_mem 1 k _ _ _ (hB r 0) (ratio_le_sum_cross 0) (by omega)) (eval_set_mul_mem 1 k _ _ _ (hB r 1) (ratio_le_sum_cross 1) (by omega)))
      (eval_set_mul_mem 1 k _ _ _ (hB r 2) (ratio_le_sum_cross 2) (by omega))) (by omega))
  have h_matrix_prop_2 : ∀ (M : Matrix (Fin 3) (Fin 3) slash_automatic_continuation_factor) (var_index_eq nat_index_eq pair_two_eq_add : ℕ), (∀ a, M a 0 ∈ dual_basis_structure_galois_valuation_descent z δ lam m η var_index_eq) →
      (∀ a, M a 1 ∈ dual_basis_structure_galois_valuation_descent z δ lam m η nat_index_eq) → (∀ a, M a 2 ∈ dual_basis_structure_galois_valuation_descent z δ lam m η pair_two_eq_add) →
      M.det ∈ dual_basis_structure_galois_valuation_descent z δ lam m η (var_index_eq + nat_index_eq + pair_two_eq_add) := by
    intro M var_index_eq nat_index_eq pair_two_eq_add h0 h1 h2
    have bound_on_bind_one_pow_height_bound_parameters : ∀ (x y u : slash_automatic_continuation_factor) (bounding_sequence index_degree unit_ball_embedding : ℕ), x ∈ dual_basis_structure_galois_valuation_descent z δ lam m η bounding_sequence → y ∈ dual_basis_structure_galois_valuation_descent z δ lam m η index_degree →
        u ∈ dual_basis_structure_galois_valuation_descent z δ lam m η unit_ball_embedding → bounding_sequence + index_degree + unit_ball_embedding = var_index_eq + nat_index_eq + pair_two_eq_add → x * y * u ∈ dual_basis_structure_galois_valuation_descent z δ lam m η (var_index_eq + nat_index_eq + pair_two_eq_add) :=
      fun x y u bounding_sequence index_degree unit_ball_embedding hx hy hu he => eval_set_mul_mem (bounding_sequence + index_degree) unit_ball_embedding _ _ _ (eval_set_mul_mem bounding_sequence index_degree _ _ _ hx hy le_rfl) hu (by omega)
    rw [Matrix.det_fin_three]
    refine submodule_finite_rank_le _ _ _ (delta_addition_formula _ _ _ (delta_addition_formula _ _ _ (submodule_finite_rank_le _ _ _ (submodule_finite_rank_le _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact bound_on_bind_one_pow_height_bound_parameters _ _ _ var_index_eq nat_index_eq pair_two_eq_add (h0 0) (h1 1) (h2 2) rfl
    · exact bound_on_bind_one_pow_height_bound_parameters _ _ _ var_index_eq pair_two_eq_add nat_index_eq (h0 0) (h2 1) (h1 2) (by omega)
    · exact bound_on_bind_one_pow_height_bound_parameters _ _ _ nat_index_eq var_index_eq pair_two_eq_add (h1 0) (h0 1) (h2 2) (by omega)
    · exact bound_on_bind_one_pow_height_bound_parameters _ _ _ nat_index_eq pair_two_eq_add var_index_eq (h1 0) (h2 1) (h0 2) (by omega)
    · exact bound_on_bind_one_pow_height_bound_parameters _ _ _ pair_two_eq_add var_index_eq nat_index_eq (h2 0) (h0 1) (h1 2) (by omega)
    · exact bound_on_bind_one_pow_height_bound_parameters _ _ _ pair_two_eq_add nat_index_eq var_index_eq (h2 0) (h1 1) (h0 2) (by omega)
  have h_power_ineq_3 := h_deriv_membership F (append_five y q) z δ ξ lam mu m slash_automatic_continuation_factor η (d i) i hδ hSt all_evals_vanish h_u_le_pow13 hi (h_matrix_identity_2 i hi)
  have log_lead_exists : ∀ r, n r ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := h_power_ineq_3.1 n hn
  have h_nf_nonzero : ∀ r, n' r ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 1 := h_power_ineq_3.2 n' hn'
  have c1 := hnab Y eval_ne_zero h_deriv_in_dual 1 n log_lead_exists
  have c2 := hnab Y eval_ne_zero h_deriv_in_dual _ _ c1
  have matrix_divisibility_implies_subspace_preservation := hnab Y eval_ne_zero h_deriv_in_dual _ _ c2
  have h_card_bound_18 := hnab Q h_b_ne_zero h_gen_diff_sep 1 n' h_nf_nonzero
  have s2_computable := hnab Q h_b_ne_zero h_gen_diff_sep _ _ h_card_bound_18
  have avg_point_eq := hnab Q h_b_ne_zero h_gen_diff_sep _ _ s2_computable
  have det_in_separation : (three_row_matrix_from_sequence exponent_phase (Y 0) n).det ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 9 :=
    h_matrix_prop_2 _ 1 3 5 (fun a => by simpa [three_row_matrix_from_sequence] using log_lead_exists a) (fun a => by simpa [three_row_matrix_from_sequence] using c1 a)
      (fun a => by simpa [three_row_matrix_from_sequence] using c2 a)
  have h_det_derivative_eq : ∀ r, ((three_row_matrix_from_sequence exponent_phase (Y 0) n).det • modified_derivative_sequence exponent_phase (Q 0) (modified_derivative_sequence exponent_phase (Q 0) (modified_derivative_sequence exponent_phase (Q 0) n')) -
      (three_row_matrix_from_sequence exponent_phase (Q 0) n').mulVec ((three_row_matrix_from_sequence exponent_phase (Y 0) n).adjugate.mulVec
        (modified_derivative_sequence exponent_phase (Y 0) (modified_derivative_sequence exponent_phase (Y 0) (modified_derivative_sequence exponent_phase (Y 0) n))))) r ∈ dual_basis_structure_galois_valuation_descent z δ lam m η 16 := by
    intro r
    rw [← Matrix.cramer_eq_adjugate_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cramer_apply]
    refine submodule_finite_rank_le _ _ _ (eval_set_mul_mem 9 7 _ _ _ det_in_separation (avg_point_eq r) le_rfl) (delta_addition_formula _ _ _ (delta_addition_formula _ _ _ ?_ ?_) ?_)
    · refine eval_set_mul_mem 1 15 _ _ _ (by simpa [three_row_matrix_from_sequence] using h_nf_nonzero r) (h_matrix_prop_2 _ 7 3 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, three_row_matrix_from_sequence] <;> first | exact matrix_divisibility_implies_subspace_preservation a | exact c1 a | exact c2 a
    · refine eval_set_mul_mem 3 13 _ _ _ (by simpa [three_row_matrix_from_sequence] using h_card_bound_18 r) (h_matrix_prop_2 _ 1 7 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, three_row_matrix_from_sequence] <;> first | exact matrix_divisibility_implies_subspace_preservation a | exact log_lead_exists a | exact c2 a
    · refine eval_set_mul_mem 5 11 _ _ _ (by simpa [three_row_matrix_from_sequence] using s2_computable r) (h_matrix_prop_2 _ 1 3 7 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, three_row_matrix_from_sequence] <;> first | exact matrix_divisibility_implies_subspace_preservation a | exact log_lead_exists a | exact c1 a
  have hε := h_valuation_bound_6 F slash_automatic_continuation_factor z δ ξ lam mu m η w hw hδ hSt.2.1 hSt.2.2.2.1 all_evals_vanish h_u_le_pow13 nu π prime_lift
  have h_pow_le_pow_11 : ∀ φ (k : ℕ), φ ∈ dual_basis_structure_galois_valuation_descent z δ lam m η k → k ≤ 20 → φ ≠ 0 →
      ((-(degree_bound_exponent_field_extension_existence_3 δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((degree_bound_exponent_field_extension_existence_3 δ : ℕ) : ℤ) : WithTop ℤ) :=
    fun φ k h hk kernel_nonzero => hε φ (image_set_monotone k 20 φ hk h) kernel_nonzero
  have hnb : ∀ r, valuation_bound_by_exp nu (-((degree_bound_exponent_field_extension_existence_3 δ : ℕ) : ℤ)) (n r) := by
    intro r
    by_cases h0 : n r = 0
    · rw [h0]; exact zero_all nu _
    · exact (h_pow_le_pow_11 _ 1 (log_lead_exists r) (by norm_num) h0).1
  have h_set_eq_singleton : torsion_valuation_setup (η w) exponent_phase (Y 0) := ⟨pred_trace, hfin, by rw [iterated_deriv_eq]; exact diagonal_neg_x, (kernel_nonzero Y hhy_2).1, (kernel_nonzero Y hhy_2).2⟩
  have h_scalar_det_zero := elliptic_torsion_conjecture.M.M_property_holds (adjoin_intermediate_field_strict z η) slash_automatic_continuation_factor (η w) exponent_phase (Y 0) h_set_eq_singleton n quadratic_form_real_part_nonnegativity
  have aeval_congruence_eq : aeval Q (second_deriv_exists_at ℚ) = aeval Q (second_deriv_exists_at ℤ) := by simp [second_deriv_exists_at, x3, x4]
  have hrk : e ≤ δ ^ 10 := hrank
  have hμ : δ ^ 28 = δ * δ ^ 27 := by ring
  have h_pow_le_pow : δ ^ 10 ≤ δ ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine main_contradiction_false nu hQ exponent_phase π prime_lift.2.2 hy hq ht hhy_2 hrq (delta_pow_28 δ) ?_ hg (d i) (d w) iterated_deriv_eq.symm e (degree_bound_exponent_field_extension_existence_3 δ)
    (degree_bound_exponent_field_extension_existence_3 δ) (degree_bound_exponent_field_extension_existence_3 δ) (degree_bound_exponent_field_extension_existence_3 δ) (degree_bound_exponent_field_extension_existence_3 δ) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure i hi) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure w hwz) n n' coordinate_cell hn hn' hnl hnb ?_ ?_ h_scalar_det_zero
    ?_ ?_ ?_ ?_
  · unfold delta_pow_28; exact le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
  · rw [aeval_congruence_eq]; exact_mod_cast (h_pow_le_pow_11 _ 1 h_aeval_in_dual (by norm_num) h_bound_128).2
  · exact_mod_cast (h_pow_le_pow_11 _ 1 flat_subproperty_from_valuation_separation (by norm_num) htne).2
  · exact_mod_cast (h_pow_le_pow_11 _ 9 det_in_separation (by norm_num) h_scalar_det_zero).2
  · intro r h_r_lt_poly_f; exact_mod_cast (h_pow_le_pow_11 _ 16 (h_det_derivative_eq r) (by norm_num) h_r_lt_poly_f).2
  · intro Ψ hΨ
    exact elliptic_torsion_conjecture.M.main_result_unconditional_matrix_derivation_solution (adjoin_intermediate_field_strict z η) slash_automatic_continuation_factor (η w) exponent_phase (Y 0) (Q 0) h_set_eq_singleton (kernel_nonzero Q hrq).1 (kernel_nonzero Q hrq).2 Ψ hΨ
  · have hA : 1024 * δ ^ 27 ≤ δ ^ 28 := by rw [hμ]; exact Nat.mul_le_mul_right _ hδ
    have hp : 0 < δ ^ 27 := by positivity
    unfold delta_pow_28 degree_bound_exponent_field_extension_existence_3; linarith

end Main

end

end elliptic_torsion_conjecture.M.valuation_approximation_3
