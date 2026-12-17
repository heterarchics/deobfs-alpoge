import Proofs.hensel_dvr_implications
import Proofs.laurent_series_derivative_5
import Proofs.bounded_holomorphic_subalgebra
import Proofs.hahn_nonneg_subalgebra
import Proofs.hahn_series_root_existence

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)


namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.laurent_series_solution_equivalence
open integral_covering_and_lifting nonneg_hahn_subalgebra

variable {R : Type} [CommRing R]

private lemma laurent_derivative_coeff_laurent_series_map_coefficients (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma laurent_series_derivative_in_subring {f : R⸨X⸩} (hf : f ∈ hahn_series_nonneg_subalgebra R) :
    LaurentSeries.derivative R f ∈ hahn_series_nonneg_subalgebra R := by
  rw [mem_hahn_nonneg_iff_coeff] at hf ⊢
  intro n hn
  rw [laurent_derivative_coeff_laurent_series_map_coefficients]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, mul_zero]
  · rw [h, Int.cast_zero, zero_mul]

private lemma witt_mul_coeff_one_char_p {a b : R⸨X⸩} (ha : a ∈ hahn_series_nonneg_subalgebra R) (hb : b ∈ hahn_series_nonneg_subalgebra R) :
    (a * b).coeff 1 = a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
  have h := congrArg (fun f : R⸨X⸩ => f.coeff 0)
    (smooth_approximation_tools_2.hensel_laurent_derivatives.laurent_series_derivative_properties.laurent_derivative_mul a b)
  simp only [HahnSeries.coeff_add] at h
  rw [coeff_zero_mul_of_mem (laurent_series_derivative_in_subring ha) hb, coeff_zero_mul_of_mem ha (laurent_series_derivative_in_subring hb),
    laurent_derivative_coeff_laurent_series_map_coefficients, laurent_derivative_coeff_laurent_series_map_coefficients, laurent_derivative_coeff_laurent_series_map_coefficients] at h
  simpa using h

private lemma cross_product_fin3_formula {A : Type} [CommRing A] (a b : Fin 3 → A) (l : Fin 3) :
    (a ⨯₃ b) l = a (l + 1) * b (l + 2) - a (l + 2) * b (l + 1) := by
  fin_cases l <;> simp [cross_apply]

private lemma aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling {A : Type} [CommRing A] [Algebra R A] {σ : Type}
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) (u : A) (v : σ → A) :
    aeval (fun j => u * v j) P = u ^ n * aeval v P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree := hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ j ∈ d.support, d j = n := by
    rw [← total_coeff_degree, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [this]
  ring

private lemma cross_coeff_relation_to_partial_deriv {G : quotient_etale_pderiv_vanishing R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : hensel_lift_data G x X ρ) (l : Fin 3) :
    x (l + 1) * (X (l + 2)).coeff 1 - x (l + 2) * (X (l + 1)).coeff 1 =
      ρ.coeff 0 * aeval x (pderiv l G) := by
  have hX : ∀ j, X j ∈ hahn_series_nonneg_subalgebra R := fun j => mem_hahn_nonneg_iff_coeff.2 (h.2.1 j).2
  have hρ : ρ ∈ hahn_series_nonneg_subalgebra R := mem_hahn_nonneg_iff_coeff.2 h.2.2.1
  have h1 := congrArg (fun f : R⸨X⸩ => f.coeff 0) (congrFun h.2.2.2.2 l)
  simp only [cross_product_fin3_formula, Pi.smul_apply, smul_eq_mul, braid_vector, HahnSeries.coeff_sub] at h1
  rw [coeff_zero_mul_of_mem (hX _) (laurent_series_derivative_in_subring (hX _)),
    coeff_zero_mul_of_mem (hX _) (laurent_series_derivative_in_subring (hX _)),
    coeff_zero_mul_of_mem hρ (aeval_mem_of_mem_nonneg_hahn_subalgebra _ _ hX), coeff_zero_aeval_eq_eval_nonneg_hahn_subalgebra _ _ hX,
    laurent_derivative_coeff_laurent_series_map_coefficients, laurent_derivative_coeff_laurent_series_map_coefficients] at h1
  have hx : (fun j => (X j).coeff 0) = x := funext fun j => (h.2.1 j).1
  rw [hx, (h.2.1 _).1, (h.2.1 _).1] at h1
  rw [show aeval x (pderiv l G) = eval x (pderiv l G) from rfl]
  simpa using h1

private lemma existence_of_modified_solution (hR : IsField R) {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} (hG : G.IsHomogeneous δ)
    {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : hensel_lift_data G x X ρ) (i : Fin 3) (hi : x i ≠ 0) :
    ∃ Y : Fin 3 → R⸨X⸩, (∀ j, Y j ∈ hahn_series_nonneg_subalgebra R ∧ (Y j).coeff 0 = x j) ∧
      Y i = algebraMap R R⸨X⸩ (x i) ∧ aeval Y G = 0 ∧ special_subalgebra Y = special_subalgebra X ∧
      ∀ l, x (l + 1) * (Y (l + 2)).coeff 1 - x (l + 2) * (Y (l + 1)).coeff 1 =
        ρ.coeff 0 * aeval x (pderiv l G) := by
  let _ : Field R := hR.toField
  have hX : ∀ j, X j ∈ hahn_series_nonneg_subalgebra R := fun j => mem_hahn_nonneg_iff_coeff.2 (h.2.1 j).2
  obtain ⟨z, hz, h_xc_apply⟩ := is_unit_of_coeff_zero_unit (hX i)
    (by rw [(h.2.1 i).1]; exact isUnit_iff_ne_zero.2 hi)
  have hc : ∀ a : R, (algebraMap R R⸨X⸩ a).coeff 0 = a := fun a => by
    rw [hahn_algebra_map_single_zero]; simp
  have hxz : x i * z.coeff 0 = 1 := by
    have := congrArg (fun f : R⸨X⸩ => f.coeff 0) h_xc_apply
    simp only [coeff_zero_mul_of_mem (hX i) hz, (h.2.1 i).1] at this
    simpa using this
  set u := algebraMap R R⸨X⸩ (x i) * z with h_u_exists_2
  have hu : u ∈ hahn_series_nonneg_subalgebra R := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hz
  have hu0 : u.coeff 0 = 1 := by
    rw [h_u_exists_2, coeff_zero_mul_of_mem (Subalgebra.algebraMap_mem _ _) hz, hc, hxz]
  have huX : ∀ j, (u * X j).coeff 0 = (X j).coeff 0 := fun j => by
    rw [coeff_zero_mul_of_mem hu (hX j), hu0, one_mul]
  have hunit : IsUnit u := by
    refine IsUnit.of_mul_eq_one (X i * algebraMap R R⸨X⸩ (x i)⁻¹) ?_
    calc u * (X i * algebraMap R R⸨X⸩ (x i)⁻¹)
        = algebraMap R R⸨X⸩ (x i * (x i)⁻¹) * (X i * z) := by rw [h_u_exists_2, map_mul]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hi, map_one, h_xc_apply, one_mul]
  refine ⟨fun j => u * X j, fun j => ⟨Subalgebra.mul_mem _ hu (hX j), by rw [huX, (h.2.1 j).1]⟩,
    ?_, ?_, bounded_holomorphic_subalgebra.subalgebra_invariant_under_unit_scaling X u hunit huX, fun l => ?_⟩
  · simp only [h_u_exists_2]
    rw [mul_assoc, mul_comm z, h_xc_apply, mul_one]
  · rw [aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hG, h.1, mul_zero]
  · simp only
    rw [witt_mul_coeff_one_char_p hu (hX _), witt_mul_coeff_one_char_p hu (hX _), hu0, (h.2.1 _).1, (h.2.1 _).1,
      ← cross_coeff_relation_to_partial_deriv h l]
    ring

private lemma equivalence_of_solutions_under_scaling (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {G : quotient_etale_pderiv_vanishing R} {x : Fin 3 → R}
    {Y Y' : Fin 3 → R⸨X⸩} {i j k : Fin 3} (hl : ∀ l, l = i ∨ l = j ∨ l = k) (hjk : j ≠ k)
    (hik : i ≠ k) (hY : ∀ l, Y l ∈ hahn_series_nonneg_subalgebra R ∧ (Y l).coeff 0 = x l)
    (hY' : ∀ l, Y' l ∈ hahn_series_nonneg_subalgebra R ∧ (Y' l).coeff 0 = x l)
    (h_diag_nonneg : Y i = algebraMap R R⸨X⸩ (x i)) (h_prime_ideal_gen : Y' i = algebraMap R R⸨X⸩ (x i))
    (aeval_y_g_zero : aeval Y G = 0) (h_aeval_zero_21 : aeval Y' G = 0) (hj : IsUnit ((Y j).coeff 1))
    (hj' : IsUnit ((Y' j).coeff 1)) (hk : IsUnit (aeval x (pderiv k G))) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), graded_automorphism μ Φ ∧ (fun l => Φ (Y l)) = Y' := by
  have hc : ∀ (a : R) (n : ℤ), (algebraMap R R⸨X⸩ a).coeff n = if n = 0 then a else 0 := by
    intro a n
    rw [hahn_algebra_map_single_zero, HahnSeries.coeff_single]
    split_ifs <;> simp_all
  have param : ∀ Z : Fin 3 → R⸨X⸩, (∀ l, Z l ∈ hahn_series_nonneg_subalgebra R ∧ (Z l).coeff 0 = x l) →
      IsUnit ((Z j).coeff 1) → ∃ (μ : Rˣ) (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), graded_automorphism μ Ψ ∧
        Ψ (single 1 1) = Z j - algebraMap R R⸨X⸩ (x j) := by
    intro Z morphism_evaluation_at_points h_j_in_z
    obtain ⟨Ψ, ⟨hΨ, cont_diff_eventually⟩, -⟩ := cells.height_with_iff.unique_aut_unit_jacobian R h_j_in_z.unit (Z j - algebraMap R R⸨X⸩ (x j))
      (by rw [HahnSeries.coeff_sub, hc]; simp) (fun n hn => by
        rw [HahnSeries.coeff_sub, hc]
        rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | rfl
        · rw [mem_hahn_nonneg_iff_coeff.1 (morphism_evaluation_at_points j).1 n h]; simp [h.ne]
        · rw [(morphism_evaluation_at_points j).2]; simp)
    exact ⟨_, Ψ, hΨ, cont_diff_eventually⟩
  obtain ⟨μ, Ψ, hΨ, cont_diff_eventually⟩ := param Y hY hj
  obtain ⟨μ', ker_cod_restrict, injectivity_proof, param_result⟩ := param Y' hY' hj'
  have f_is_additive := cells.height_with_iff.jacobian_groupoid_props R
  have hsymm := ((f_is_additive.2 μ).2 Ψ hΨ).1
  have hΦ := ((f_is_additive.2 μ⁻¹).2 Ψ.symm hsymm).2.1 μ' ker_cod_restrict injectivity_proof
  set Φ := Ψ.symm.trans ker_cod_restrict with def_phi
  have phi_cont_diff : ∀ a : R, Φ (algebraMap R R⸨X⸩ a) = algebraMap R R⸨X⸩ a := fun a => Φ.commutes a
  have h_phi_y_2 : Φ (Y j) = Y' j := by
    have e : Y j = (Y j - algebraMap R R⸨X⸩ (x j)) + algebraMap R R⸨X⸩ (x j) := by ring
    rw [e, map_add, phi_cont_diff, ← cont_diff_eventually, def_phi, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, param_result]
    ring
  have h_phi_y : Φ (Y i) = Y' i := by rw [h_diag_nonneg, phi_cont_diff, h_prime_ideal_gen]
  have h_phi_in_subalg : ∀ l, Φ (Y l) ∈ hahn_series_nonneg_subalgebra R ∧ (Φ (Y l)).coeff 0 = x l := fun l => by
    have := hΦ 0 (Y l) (mem_hahn_nonneg_iff_coeff.1 (hY l).1)
    refine ⟨mem_hahn_nonneg_iff_coeff.2 this.1, ?_⟩
    rw [this.2, zpow_zero, Units.val_one, one_mul, (hY l).2]
  refine ⟨_, Φ, hΦ, hahn_series_root_existence_2.hahn_series_root_uniqueness G _ Y' k (fun l => (h_phi_in_subalg l).1)
    (fun l => (hY' l).1) (fun l hl' => ?_) (by rw [(h_phi_in_subalg k).2, (hY' k).2]) ?_ h_aeval_zero_21 ?_⟩
  · rcases hl l with rfl | rfl | rfl
    · exact h_phi_y
    · exact h_phi_y_2
    · exact absurd rfl hl'
  · have := comp_aeval_apply (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (f := Y) G
    rw [aeval_y_g_zero, map_zero] at this
    exact this.symm
  · rw [coeff_zero_aeval_eq_eval_nonneg_hahn_subalgebra _ _ (fun l => (h_phi_in_subalg l).1)]
    have : (fun l => (Φ (Y l)).coeff 0) = x := funext fun l => (h_phi_in_subalg l).2
    rw [this]
    exact hk

private lemma fin3_modular_arithmetic (i : Fin 3) :
    i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  fin_cases i <;> decide

private lemma fin3_index_coverage_and_distinctness (i : Fin 3) :
    (∀ l, l = i ∨ l = i + 1 ∨ l = i + 2) ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 ∧ i ≠ i + 1 := by
  fin_cases i <;> decide

theorem solution_equivalence_main (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) (hR : IsField R) {δ : ℕ} {G : quotient_etale_pderiv_vanishing R}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → R} {X X' : Fin 3 → R⸨X⸩} {ρ ρ' : R⸨X⸩}
    (hX : hensel_lift_data G x X ρ) (hX' : hensel_lift_data G x X' ρ') (hx : x ≠ 0) (hg : braid_vector G x ≠ 0) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), graded_automorphism μ Φ ∧
      (special_subalgebra X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = special_subalgebra X' := by
  let _ : Field R := hR.toField
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨Y, hY, h_diag_nonneg, aeval_y_g_zero, h_modified_solution, h_continuous_ext⟩ := existence_of_modified_solution hR hG hX i hi
  obtain ⟨Y', hY', h_prime_ideal_gen, h_aeval_zero_21, h_remaining_8, modified_soln_prop⟩ := existence_of_modified_solution hR hG hX' i hi
  obtain ⟨e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve⟩ := fin3_modular_arithmetic i
  obtain ⟨hl, h12, h_height_bound_21, height_zero_one_bound⟩ := fin3_index_coverage_and_distinctness i
  suffices ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), graded_automorphism μ Φ ∧ (fun l => Φ (Y l)) = Y' by
    obtain ⟨μ, Φ, hΦ, h_last_component_19⟩ := this
    have is_unit_preserved_under_ring_map := bounded_holomorphic_subalgebra.subalgebra_map_under_iso Y Φ (fun l => by
      have := hΦ 0 (Y l) (mem_hahn_nonneg_iff_coeff.1 (hY l).1)
      rw [this.2, zpow_zero, Units.val_one, one_mul])
    refine ⟨μ, Φ, hΦ, ?_⟩
    rw [← h_modified_solution, is_unit_preserved_under_ring_map, ← h_remaining_8]
    exact congrArg special_subalgebra h_last_component_19
  have rel : ∀ (Z : Fin 3 → R⸨X⸩) (r : R), Z i = algebraMap R R⸨X⸩ (x i) →
      (∀ l, x (l + 1) * (Z (l + 2)).coeff 1 - x (l + 2) * (Z (l + 1)).coeff 1 =
        r * aeval x (pderiv l G)) →
      -(x i * (Z (i + 2)).coeff 1) = r * aeval x (pderiv (i + 1) G) ∧
        x i * (Z (i + 1)).coeff 1 = r * aeval x (pderiv (i + 2) G) ∧
        r * (x i * aeval x (pderiv i G) + x (i + 1) * aeval x (pderiv (i + 1) G) +
          x (i + 2) * aeval x (pderiv (i + 2) G)) = 0 := by
    intro Z r morphism_evaluation_at_points hZc
    have hci : (Z i).coeff 1 = 0 := by rw [morphism_evaluation_at_points, hahn_algebra_map_single_zero]; simp
    have a := hZc (i + 1)
    have b := hZc (i + 2)
    have c := hZc i
    rw [e1, e2, hci] at a
    rw [eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, hci] at b
    refine ⟨by linear_combination a, by linear_combination b, ?_⟩
    linear_combination (-x i) * c + (-x (i + 1)) * a + (-x (i + 2)) * b
  have h_delta_bound_3 : ρ.coeff 0 ≠ 0 := hX.2.2.2.1.ne_zero
  have h_rho_pos_2 : ρ'.coeff 0 ≠ 0 := hX'.2.2.2.1.ne_zero
  obtain ⟨a, b, d⟩ := rel Y _ h_diag_nonneg h_continuous_ext
  obtain ⟨a', b', -⟩ := rel Y' _ h_prime_ideal_gen modified_soln_prop
  have psi_single_dot_v_eq_psi_v := (mul_eq_zero.1 d).resolve_left h_delta_bound_3
  by_cases h2 : aeval x (pderiv (i + 2) G) = 0
  · have h1 : aeval x (pderiv (i + 1) G) ≠ 0 := by
      intro h1
      apply hg
      have h0 : aeval x (pderiv i G) = 0 := by
        rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at psi_single_dot_v_eq_psi_v
        exact (mul_eq_zero.1 psi_single_dot_v_eq_psi_v).resolve_left hi
      funext l
      rcases hl l with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    refine equivalence_of_solutions_under_scaling cells (i := i) (j := i + 2) (k := i + 1)
      (fun l => by rcases hl l with h | h | h <;> simp [h]) h12.symm height_zero_one_bound hY hY' h_diag_nonneg h_prime_ideal_gen aeval_y_g_zero h_aeval_zero_21
      (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 h1)
    · rw [hc, mul_zero, neg_zero] at a
      exact mul_ne_zero h_delta_bound_3 h1 a.symm
    · rw [hc, mul_zero, neg_zero] at a'
      exact mul_ne_zero h_rho_pos_2 h1 a'.symm
  · refine equivalence_of_solutions_under_scaling cells (i := i) (j := i + 1) (k := i + 2) hl h12 h_height_bound_21 hY hY' h_diag_nonneg h_prime_ideal_gen
      aeval_y_g_zero h_aeval_zero_21 (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_)
      (isUnit_iff_ne_zero.2 h2)
    · rw [hc, mul_zero] at b
      exact mul_ne_zero h_delta_bound_3 h2 b.symm
    · rw [hc, mul_zero] at b'
      exact mul_ne_zero h_rho_pos_2 h2 b'.symm

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.laurent_series_solution_equivalence
