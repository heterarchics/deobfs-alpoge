import Proofs.jacobian_chart_compatibility
import Proofs.hahn_series_base_change_3
import Proofs.power_series_basis_span

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.curve_point_valuation_bounds

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def curve_point_with_extra (C : step_function_structure_matrix_step_filtration_foundations R g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g + 1) + ∑ j, ((t j : ℕ) : R) • C.f j

def curve_point (C : step_function_structure_matrix_step_filtration_foundations R g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g) + ∑ j, ((u j : ℕ) : R) • C.f j

private theorem curve_coeff_in_ring (C : step_function_structure_matrix_step_filtration_foundations R g) (j : ℕ) : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩

theorem poly_of_4g1_indices_in_ring {C : step_function_structure_matrix_step_filtration_foundations R g} {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : curve_point_with_extra C t ∈ C.ring :=
  C.ring.add_mem (curve_coeff_in_ring C _) (C.ring.sum_mem fun _ _ => subalgebra_closed_under_smul_from_base _ _ (curve_coeff_in_ring C _))

theorem poly_of_4g_indices_in_ring {C : step_function_structure_matrix_step_filtration_foundations R g} {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : curve_point C u ∈ C.ring :=
  C.ring.add_mem (curve_coeff_in_ring C _) (C.ring.sum_mem fun _ _ => subalgebra_closed_under_smul_from_base _ _ (curve_coeff_in_ring C _))

private theorem valuation_preserved_by_linear_combination {k : ℕ} {ι : Type} (s : Finset ι) (c : ι → R) (h : ι → R⸨X⸩) {x : R⸨X⸩}
    (hx : leading_term_at_k k x) (hh : ∀ i ∈ s, ∀ n ≤ -(k : ℤ), (h i).coeff n = 0) :
    leading_term_at_k k (x + ∑ i ∈ s, c i • h i) := by
  have key : ∀ n ≤ -(k : ℤ), (∑ i ∈ s, c i • h i).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [HahnSeries.coeff_smul, hh i hi n hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hx.1, key _ le_rfl, add_zero]
  · rw [HahnSeries.coeff_add, hx.2 n hn, key _ hn.le, add_zero]

private theorem curve_f_j_coefficients_vanish_low {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [power_series_basis_span.coeff_negative_degree_of_basis hC (power_series_basis_span.not_in_basis_set_beyond_twice_g hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem poly_4g1_has_valuation_bound {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    leading_term_at_k (4 * g + 1) (curve_point_with_extra C t) :=
  valuation_preserved_by_linear_combination _ _ (fun j : Fin (4 * g + 1) => C.f j) (power_series_basis_span.f_k_weierstrass hC (by omega))
    fun j _ => curve_f_j_coefficients_vanish_low hC (by omega) j.2

theorem poly_4g_has_valuation_bound {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    leading_term_at_k (4 * g) (curve_point C u) :=
  valuation_preserved_by_linear_combination _ _ (fun j : Fin (4 * g) => C.f j) (power_series_basis_span.f_k_weierstrass hC (by omega))
    fun j _ => curve_f_j_coefficients_vanish_low hC (by omega) j.2

theorem poly_4g1_commutes_with_ring_map {R' : Type} [CommRing R'] (ρ : R →+* R') (C : step_function_structure_matrix_step_filtration_foundations R g) {N : ℕ}
    (t : Fin (4 * g + 1) → Fin (N + 1)) : (curve_point_with_extra C t).map ρ = curve_point_with_extra (C.map ρ) t := by
  rw [← BaseChange.hahn_series_map_ring_hom_apply_base_change_3, curve_point_with_extra, curve_point_with_extra, map_add, map_sum]
  simp only [BaseChange.hahn_series_map_ring_hom_apply_base_change_3, BaseChange.hahn_series_map_smul_base_change_3, map_natCast]
  rfl

theorem poly_4g_commutes_with_ring_map {R' : Type} [CommRing R'] (ρ : R →+* R') (C : step_function_structure_matrix_step_filtration_foundations R g) {N : ℕ}
    (u : Fin (4 * g) → Fin (N + 1)) : (curve_point C u).map ρ = curve_point (C.map ρ) u := by
  rw [← BaseChange.hahn_series_map_ring_hom_apply_base_change_3, curve_point, curve_point, map_add, map_sum]
  simp only [BaseChange.hahn_series_map_ring_hom_apply_base_change_3, BaseChange.hahn_series_map_smul_base_change_3, map_natCast]
  rfl

theorem aeval_two_vars_commutes_with_map {R' : Type} [CommRing R'] (ρ : R →+* R') (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩) :
    (MvPolynomial.aeval ![y, z] P).map ρ = MvPolynomial.aeval ![y.map ρ, z.map ρ] (MvPolynomial.map ρ P) := by
  have h : (BaseChange.hahn_series_map_ring_hom_hahn_series_linear_maps ρ).comp (MvPolynomial.aeval ![y, z]).toRingHom =
      (MvPolynomial.aeval ![y.map ρ, z.map ρ]).toRingHom.comp (MvPolynomial.map ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [BaseChange.hahn_series_map_ring_hom_apply_base_change_3, hahn_algebra_map_single_zero, BaseChange.hahn_series_map_single]
    · intro i
      fin_cases i <;> simp [BaseChange.hahn_series_map_ring_hom_apply_base_change_3]
  exact RingHom.congr_fun h P

theorem relation_preserved_under_map_curve_point_valuation_bounds {R' : Type} [CommRing R'] (ρ : R →+* R') {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F) :
    bivariate_vanishing_with_weighted_degree_bound a b (y.map ρ) (z.map ρ) (MvPolynomial.map ρ F) := by
  refine ⟨?_, fun m hm => hF.2 m ?_⟩
  · rw [← aeval_two_vars_commutes_with_map, hF.1]
    ext n
    simp
  · have : MvPolynomial.map ρ F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b =
        MvPolynomial.map ρ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b) := by simp
    rw [this] at hm
    exact MvPolynomial.support_map_subset _ _ hm


private theorem power_preserves_order_bound {a : ℕ} {y : R⸨X⸩} (hy : leading_term_at_k a y) (p : ℕ) : leading_term_at_k (p * a) (y ^ p) := by
  induction p with
  | zero =>
    refine ⟨by simp [HahnSeries.coeff_one], fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ p ih =>
    rw [pow_succ, show (p + 1) * a = p * a + a by ring]
    exact power_series_basis_span.weierstrass_mul ih hy

private theorem aeval_coeff_nonpositive_vanishes {a b W : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z)
    (Q : MvPolynomial (Fin 2) R) (hQ : ∀ m ∈ Q.support, m 0 * a + m 1 * b < W) :
    ∀ n ≤ -(W : ℤ), (MvPolynomial.aeval ![y, z] Q).coeff n = 0 := by
  intro n hn
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hw := hQ m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hahn_algebra_map_single_zero, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
    (power_series_basis_span.weierstrass_mul (power_preserves_order_bound hy (m 0)) (power_preserves_order_bound hz (m 1))).2 n (by push_cast; omega),
    smul_zero]

theorem derivative_valuation_bound_curve_point_valuation_bounds {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hu : IsUnit (a : R)) (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F) :
    leading_term_at_k ((a - 1) * b) ((↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F)) := by
  classical
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have hFG : F = G + MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b := by rw [hG]; ring
  have d_hyp : ∀ n ≤ -(((a - 1) * b : ℕ) : ℤ),
      (MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G)).coeff n = 0 := by
    intro n hn
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hw := hF.2 m hm
    rw [MvPolynomial.pderiv_monomial]
    by_cases h1 : m 1 = 0
    · simp [h1]
    refine aeval_coeff_nonpositive_vanishes hy hz _ (fun m' hm' => ?_) n hn
    rw [MvPolynomial.support_monomial] at hm'
    split_ifs at hm'
    · simp at hm'
    rw [Finset.mem_singleton] at hm'
    subst hm'
    have h0 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 := by simp
    have h_coeff_eq_15 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = m 1 - 1 := by simp
    rw [h0, h_coeff_eq_15]
    have e1 : (m 1 - 1) * b + b = m 1 * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]
    have e2 : (a - 1) * b + b = a * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
    have := hw
    generalize (m 1 - 1) * b = P at e1 ⊢
    generalize (a - 1) * b = Q at e2 ⊢
    generalize m 1 * b = P' at e1 this
    generalize a * b = Q' at e2 this
    omega
  have hpd : MvPolynomial.pderiv 1 F = MvPolynomial.pderiv 1 G + a • MvPolynomial.X 1 ^ (a - 1) := by
    rw [hFG, map_sub, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have hza := power_preserves_order_bound hz (a - 1)
  have homogeneous_form_eval_diophantine_approximation_main_2 : MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) =
      MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G) + a • z ^ (a - 1) := by
    rw [hpd, map_add, map_nsmul, map_pow, MvPolynomial.aeval_X]
    simp
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, homogeneous_form_eval_diophantine_approximation_main_2, HahnSeries.coeff_add, d_hyp _ le_rfl, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.1,
      zero_add, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact hu.val_inv_mul
  · rw [HahnSeries.coeff_smul, homogeneous_form_eval_diophantine_approximation_main_2, HahnSeries.coeff_add, d_hyp _ hn.le, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.2 n hn]
    simp

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.curve_point_valuation_bounds
