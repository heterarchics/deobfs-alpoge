module
public import Proofs.aeval_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open Polynomial Real Height bounded_height_framework.V.algebraic_independence_bounding interpolation_and_height_bounds

namespace bounded_height_interpolation

theorem existence_bounded_height_solution {G : ℕ → ℕ} (zero : height_aeval_bounds G) {n d d' N : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J)
    (hd : d ≤ n) (hd' : d' ≤ n) (hN : N = 2 * n ^ 2 + 1) (w : Fin N → Fin 2 → ℤ)
    (h_pos_weight : ∀ i k, |(w i k : ℝ)| ≤ exp J) {i₀ i₁ : Fin N} {pr rational_to_real_matrix : ℚ[X]} (hpr : pr.natDegree ≤ d)
    (hqr : rational_to_real_matrix.natDegree ≤ d') (τ : Fin N → ℚ) (hp : ∀ i, pr.eval (τ i) = w i 0)
    (hq : ∀ i, rational_to_real_matrix.eval (τ i) = w i 1) (h0 : τ i₀ = 0) (h1 : τ i₁ = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : variable_type_a d d' N → F), common_zero_of_integer_set (polynomial_system_ideal d d' N w i₀ i₁) u ∧
      ∀ v, logHeight₁ (u v) ≤ G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) := by
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ J + log (n + 2) := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    linarith
  have exp_add_log : exp (J + log (n + 2)) = exp J * (n + 2) := by rw [exp_add, exp_log (by positivity)]
  set u₀ : variable_type_a d d' N → ℚ := Sum.elim (fun j => pr.coeff j) (Sum.elim (fun j => rational_to_real_matrix.coeff j) τ) with h_u0_le_u
  have h_solution_exists : common_zero_of_integer_set (polynomial_system_ideal d d' N w i₀ i₁) (fun v => algebraMap ℚ (AlgebraicClosure ℚ) (u₀ v)) := by
    rw [vanishes_iff_system_satisfied]
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have h2 := hp i
      rw [eval_eq_sum_range' (n := d + 1) (by omega)] at h2
      simp only [h_u0_le_u, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => pr.coeff j * τ i ^ j), h2]
      simp
    · have h2 := hq i
      rw [eval_eq_sum_range' (n := d' + 1) (by omega)] at h2
      simp only [h_u0_le_u, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => rational_to_real_matrix.coeff j * τ i ^ j), h2]
      simp
    · simp [h_u0_le_u, h0]
    · simp [h_u0_le_u, h1]
  have h_card_eq_2 : Fintype.card (variable_type_a d d' N) ≤ 2 * n ^ 2 + 2 * n + 3 := by
    simp only [variable_type_a, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_intro_var_25 : ∀ f ∈ polynomial_system_ideal d d' N w i₀ i₁, basis_structure (2 * n ^ 2 + 2 * n + 3) (J + log (n + 2)) f := by
    refine bounded_coefficients_membership (by omega) (fun i k => ?_) ?_
    · have hmax : ((max d d' + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : max d d' + 1 ≤ n + 1)
      have h_exp_log_j : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [exp_add_log]
      push_cast at hmax ⊢
      nlinarith [h_pos_weight i k]
    · have h_exp_log_j : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [exp_add_log]
      nlinarith
  obtain ⟨F, residue_field_alg_inst, h_factor, u, -, h_factorization_2, h_approx_bound_10⟩ := zero _ _ _ _ h_card_eq_2 height_bound_with_discriminant_height_and_lattice_definitions h_intro_var_25 ⟨_, h_solution_exists⟩
  exact ⟨F, residue_field_alg_inst, h_factor, u, h_factorization_2, h_approx_bound_10⟩

theorem solution_coefficient_formula {F : Type} [Field F] [CharZero F] {n N : ℕ} {P A : ℚ[X][X]} {B p q : ℚ[X]}
    (hPdeg : valuation_height_bounds_4.heights_valuations_kahler.bounded_bivariate_polynomial P n)
    (h_condition : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω), aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y)
    (hp0 : 0 < p.natDegree) (hpn : p.natDegree ≤ n) (ext_implies_cohomological_dimension_growth_bound : q.natDegree ≤ n) (hN : 2 * n ^ 2 < N)
    (w : Fin N → Fin 2 → ℤ) (hw_mem : Function.Injective w) (hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0)
    (hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0) (i₀ i₁ : Fin N) (u : variable_type_a p.natDegree q.natDegree N → F)
    (hz : common_zero_of_integer_set (polynomial_system_ideal p.natDegree q.natDegree N w i₀ i₁) u) (j : Fin (p.natDegree + 1)) :
    u (Sum.inl j) = algebraMap ℚ F ((p.comp (C (uniformizer_x A B (w i₁) - uniformizer_x A B (w i₀)) * X +
      C (uniformizer_x A B (w i₀)))).coeff j) := by
  rw [vanishes_iff_system_satisfied] at hz
  obtain ⟨hxF, primitive_recursive_primitive_recursive_approximation_3, comap_pullback_fst, h_one_mem⟩ := hz
  set s : Fin N → ℚ := fun i => uniformizer_x A B (w i) with hs
  set σ : Fin N → F := fun i => u (Sum.inr (Sum.inr i)) with hσ
  set pt : F[X] := ∑ j : Fin (p.natDegree + 1), C (u (Sum.inl j)) * X ^ (j : ℕ) with existence_special_eigenvector
  set vanishing_of_t_entries : F[X] := ∑ j : Fin (q.natDegree + 1), C (u (Sum.inr (Sum.inl j))) * X ^ (j : ℕ) with hqt
  have int_eq_algebra_map : ∀ m : ℤ, (m : F) = algebraMap ℚ F (m : ℚ) := fun m => by simp
  have h_eval_eq_2 : ∀ i, pt.eval (σ i) = algebraMap ℚ F (w i 0 : ℚ) := fun i => by
    rw [← int_eq_algebra_map, ← hxF i]; simp [existence_special_eigenvector, eval_finsetSum, hσ]
  have eval_vanishing_entries : ∀ i, vanishing_of_t_entries.eval (σ i) = algebraMap ℚ F (w i 1 : ℚ) := fun i => by
    rw [← int_eq_algebra_map, ← primitive_recursive_primitive_recursive_approximation_3 i]; simp [hqt, eval_finsetSum, hσ]
  have h_trivial_ns : Function.Injective σ := by
    intro i j hij
    apply hw_mem
    funext k
    fin_cases k
    · have h1 := (h_eval_eq_2 i).symm.trans ((congrArg pt.eval hij).trans (h_eval_eq_2 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
    · have h1 := (eval_vanishing_entries i).symm.trans ((congrArg vanishing_of_t_entries.eval hij).trans (eval_vanishing_entries j))
      exact_mod_cast (algebraMap ℚ F).injective h1
  have h_nat_degree_le_2 : pt.natDegree ≤ p.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have h_natdegree_le_q : vanishing_of_t_entries.natDegree ≤ q.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (r : F) (R : ℚ[X][X]), (aevalAeval pt vanishing_of_t_entries R).eval r = aevalAeval (pt.eval r) (vanishing_of_t_entries.eval r) R :=
    fun r R => by simpa [coe_aeval_eq_eval] using aevalAeval_commutes_with_alg_hom ((Polynomial.aeval r).restrictScalars ℚ) pt vanishing_of_t_entries R
  have h_aeval_eval : ∀ (r : F) (R : ℚ[X]), (aeval pt R).eval r = aeval (pt.eval r) R := fun r R => by
    simpa [coe_aeval_eq_eval] using (aeval_algHom_apply ((Polynomial.aeval r).restrictScalars ℚ) pt R).symm
  have hcast : ∀ (x y : ℚ) (R : ℚ[X][X]),
      aevalAeval (algebraMap ℚ F x) (algebraMap ℚ F y) R = algebraMap ℚ F (R.evalEval x y) := fun x y R => by
    rw [← coe_aevalAeval_eq_evalEval]
    exact (aevalAeval_commutes_with_alg_hom (Algebra.ofId ℚ F) x y R).symm
  have h_realizable : aevalAeval pt vanishing_of_t_entries P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ h_trivial_ns (fun i => ?_) ?_
    · rw [homogeneous_form_eval_diophantine_approximation_main_2, h_eval_eq_2, eval_vanishing_entries, hcast, hw0 i, map_zero]
    · refine (aeval_aeval_natDegree_bound pt vanishing_of_t_entries hPdeg).trans_lt ?_
      have h1 := Nat.mul_le_mul_left n (h_nat_degree_le_2.trans hpn)
      have h2 := Nat.mul_le_mul_left n (h_natdegree_le_q.trans ext_implies_cohomological_dimension_growth_bound)
      simp only [Fintype.card_fin]
      nlinarith
  have h_b_stable : aeval pt B ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (σ i₀)) h0
    rw [h_aeval_eval, h_eval_eq_2, aeval_algebraMap_apply, eval_zero, coe_aeval_eq_eval] at h1
    exact hwB i₀ ((algebraMap ℚ F).injective (h1.trans (map_zero _).symm))
  obtain ⟨t, height_eq_one_when_in_ring, htp, -, htA⟩ := existence_of_interpolating_polynomial h_condition hp0 h_nat_degree_le_2 h_realizable h_b_stable
  have eval_sigma_eq : ∀ i, t.eval (σ i) = algebraMap ℚ F (s i) := by
    intro i
    have h1 := congrArg (eval (σ i)) htA
    rw [eval_mul, h_aeval_eval, homogeneous_form_eval_diophantine_approximation_main_2, h_eval_eq_2, eval_vanishing_entries, hcast, aeval_algebraMap_apply, coe_aeval_eq_eval] at h1
    rw [hs]
    simp only [uniformizer_x, map_div₀]
    exact eq_div_of_mul_eq (by simpa using hwB i) h1
  have height_of_finite_family_nonneg : t.coeff 0 = algebraMap ℚ F (s i₀) := by
    have h1 := eval_sigma_eq i₀
    rw [eq_X_add_C_of_natDegree_le_one height_eq_one_when_in_ring] at h1
    simpa [hσ, comap_pullback_fst] using h1
  have val_eq_one_x : t.coeff 1 = algebraMap ℚ F (s i₁ - s i₀) := by
    have h1 := eval_sigma_eq i₁
    rw [eq_X_add_C_of_natDegree_le_one height_eq_one_when_in_ring] at h1
    simp only [hσ, h_one_mem, eval_add, eval_mul, eval_C, eval_X, mul_one] at h1
    rw [map_sub, ← h1, height_of_finite_family_nonneg]
    ring
  have h_t_eq : t = (C (s i₁ - s i₀) * X + C (s i₀)).map (algebraMap ℚ F) := by
    rw [eq_X_add_C_of_natDegree_le_one height_eq_one_when_in_ring, height_of_finite_family_nonneg, val_eq_one_x]
    simp [Polynomial.map_add, Polynomial.map_mul]
  have h_pt_eq_comp : pt = (p.comp (C (s i₁ - s i₀) * X + C (s i₀))).map (algebraMap ℚ F) := by
    rw [← htp, h_t_eq, Polynomial.map_comp, ← aeval_rational_poly_eq_comp_map]
  have hc : pt.coeff j = u (Sum.inl j) := by
    rw [existence_special_eigenvector, finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow]
      split_ifs with h'
      · exact absurd (Fin.ext h'.symm) hb
      · rfl
    · simp
  rw [← hc, h_pt_eq_comp, coeff_map]

theorem exponential_bound_transitivity {n : ℕ} {d J Γ G' H x : ℝ} {k : ℤ} (hH : H = Γ * (1 + (J + log (n + 2)))) (left_kernel_of_one_minus_eps : 1 ≤ J)
    (hd : d ≤ n) (hΓ : 1 ≤ Γ) (hG : (n + 5) ^ 2 * Γ ≤ G') (hx : |x| ≤ exp J)
    (hk : |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|)) : |(k : ℝ)| ≤ exp (G' * J) := by
  have h_exp_log_j : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hsum : d + 1 + |x| ≤ exp (J + log (n + 2)) := by
    rw [exp_add, exp_log (by positivity)]
    have hnz : (0 : ℝ) ≤ n := by positivity
    nlinarith
  calc |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|) := hk
    _ ≤ exp ((d + 4) * H) * exp (J + log (n + 2)) := mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = exp ((d + 4) * H + (J + log (n + 2))) := (exp_add _ _).symm
    _ ≤ exp (G' * J) := exp_le_exp.2 (by rw [hH]; exact polynomial_bound_by_iterate_H left_kernel_of_one_minus_eps hd hΓ hG)

theorem multivariate_polynomial_interpolation_bound_bounded_height_interpolation {G' : ℕ → ℕ} {n : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (hT₀ : T₀ ⊆ T)
    (hcard : T.card ≤ G' n * T₀.card) {pr rational_to_real_matrix : ℚ[X]} (hpr : pr.natDegree ≤ G' n) (hqr : rational_to_real_matrix.natDegree ≤ G' n)
    (τ : (Fin 2 → ℤ) → ℚ) (hτ : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ rational_to_real_matrix.eval (τ z) = z 1) {a : ℤ} (ha : a ≠ 0)
    (hk : ∀ z ∈ T₀, ∃ k : ℤ, (k : ℚ) = a * τ z ∧ |(k : ℝ)| ≤ exp (G' n * J)) :
    ∃ (p : Fin 2 → ℚ[X]) (T' : Finset (Fin 2 → ℤ)), T' ⊆ T ∧ T.card ≤ G' n * T'.card ∧
      (∀ i, (p i).natDegree ≤ G' n) ∧ ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G' n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i := by
  have h_linear_map_3 : (C ((a : ℚ)⁻¹) * X).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le ((a : ℚ)⁻¹) 1
  refine ⟨![pr.comp (C ((a : ℚ)⁻¹) * X), rational_to_real_matrix.comp (C ((a : ℚ)⁻¹) * X)], T₀, hT₀, hcard, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hpr h_linear_map_3).trans (by simp))
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hqr h_linear_map_3).trans (by simp))
  · intro z hz
    obtain ⟨k, nat_degree_le_k, diophantine_approximation_property_holds_integral_extension_auto⟩ := hk z hz
    refine ⟨k, diophantine_approximation_property_holds_integral_extension_auto, ?_⟩
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hka : (a : ℚ)⁻¹ * k = τ z := by rw [nat_degree_le_k, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
    intro i
    fin_cases i
    · simp [eval_comp, hka, (hτ z hz).1]
    · simp [eval_comp, hka, (hτ z hz).2]

end bounded_height_interpolation

open bounded_height_interpolation in
theorem lift_implies_property (G G' : ℕ → ℕ) (hG : bounded_height_framework.V.algebraic_independence_bounding.Lift G G') (zero : height_aeval_bounds G) : bounded_height_interpolation G' := by
  intro n J P T left_kernel_of_one_minus_eps p_eq_maximal_ideal hPdeg morphism_evaluation_at_points h_eval_2
  obtain ⟨A, B, p, q, hB0, h_polarization, hp0, hpn, ext_implies_cohomological_dimension_growth_bound, h_condition⟩ := h_eval_2
  classical
  obtain ⟨wronskian_valuation_bounds_2, h_continuous_on_2⟩ := extended_nested_G_bound hG n
  have h_poly_growth_2 : ((n + 5) ^ 2 * G (2 * n ^ 2 + 2 * n + 3) : ℝ) ≤ G' n := by exact_mod_cast h_continuous_on_2
  have h_one_le_g : (1 : ℝ) ≤ G (2 * n ^ 2 + 2 * n + 3) := by exact_mod_cast wronskian_valuation_bounds_2
  have hn : 1 ≤ n := hp0.trans_le hpn
  have h_thousand_le : 2 * n ^ 2 + 2 * n + 3 ≤ G (2 * n ^ 2 + 2 * n + 3) :=
    le_trans ((Nat.lt_pow_self (by omega : 1 < 2 * n ^ 2 + 2 * n + 3 + 2)).le.trans' (by omega)) (hG.1.2 _)
  have h_gap_strict : (n + 5) ^ 2 * (2 * n ^ 2 + 2 * n + 3) ≤ G' n := le_trans (Nat.mul_le_mul_left _ h_thousand_le) h_continuous_on_2
  have cont_diff_composed : n * n + 1 ≤ G' n := by nlinarith
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := fun z hz => (morphism_evaluation_at_points z hz).2
  set T₀ := T.filter (fun z => B.eval (z 0 : ℚ) ≠ 0) with hT₀
  have hcard : T.card ≤ T₀.card + n * n := by
    have h2 := zero_set_card_bound p_eq_maximal_ideal hPdeg.1 hB0 h_polarization T house_zero_eq_zero_house_function_and_theta_polynomials
    have h1 : T ⊆ T₀ ∪ T.filter (fun z => B.eval (z 0 : ℚ) = 0) := by
      intro z hz
      by_cases h : B.eval (z 0 : ℚ) = 0 <;> simp [hT₀, hz, h]
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by omega))
  by_cases h_j_bound_2 : T₀.card ≤ 2 * n ^ 2
  · left
    have h1 : T.card ≤ G' n := by nlinarith
    have h2 : (1 : ℝ) ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
    have h3 : (T.card : ℝ) ≤ G' n := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ G' n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  right
  set N := 2 * n ^ 2 + 1 with hN
  obtain ⟨S, hST, h_encard_le_card⟩ := Finset.exists_subset_card_eq (show N ≤ T₀.card by omega)
  let e : S ≃ Fin N := S.equivFin.trans (finCongr h_encard_le_card)
  set w : Fin N → Fin 2 → ℤ := fun i => (e.symm i : Fin 2 → ℤ) with hw
  have h_w_mem_t : ∀ i, w i ∈ T₀ := fun i => hST (e.symm i).2
  have hw_mem : Function.Injective w := fun i j h => e.symm.injective (Subtype.ext h)
  have hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0 := fun i => house_zero_eq_zero_house_function_and_theta_polynomials _ (Finset.mem_filter.1 (h_w_mem_t i)).1
  have hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0 := fun i => (Finset.mem_filter.1 (h_w_mem_t i)).2
  have h_scaled_bound_6 : 3 ≤ N := by nlinarith
  set i₀ : Fin N := ⟨0, by omega⟩
  set i₁ : Fin N := ⟨1, by omega⟩
  set s : Fin N → ℚ := fun i => uniformizer_x A B (w i) with hs
  have theta_series_eq : ∀ i, p.eval (s i) = w i 0 ∧ q.eval (s i) = w i 1 := fun i => rational_point_solves_system h_condition (hw0 i) (hwB i)
  have h_injective_4 : Function.Injective s := by
    intro i j h
    apply hw_mem
    funext k
    fin_cases k
    · exact_mod_cast (theta_series_eq i).1.symm.trans ((congrArg p.eval h).trans (theta_series_eq j).1)
    · exact_mod_cast (theta_series_eq i).2.symm.trans ((congrArg q.eval h).trans (theta_series_eq j).2)
  have quad_eq_three_q : s i₁ - s i₀ ≠ 0 := sub_ne_zero.2 (h_injective_4.ne (by simp [i₀, i₁, Fin.ext_iff]))
  set tr : ℚ[X] := C (s i₁ - s i₀) * X + C (s i₀) with pred_trace
  have nat_degree_one : tr.natDegree = 1 := natDegree_linear quad_eq_three_q
  set pr := p.comp tr with hpr
  set rational_to_real_matrix := q.comp tr with hqr
  have h_pr_nat_degree : pr.natDegree = p.natDegree := by rw [hpr, natDegree_comp, nat_degree_one, mul_one]
  have rational_to_real_nat_degree : rational_to_real_matrix.natDegree = q.natDegree := by rw [hqr, natDegree_comp, nat_degree_one, mul_one]
  set τ : (Fin 2 → ℤ) → ℚ := fun z => (uniformizer_x A B z - s i₀) / (s i₁ - s i₀) with hτ
  have h_eval_tau_eq : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ rational_to_real_matrix.eval (τ z) = z 1 := by
    intro z hz
    have hz' := Finset.mem_filter.1 hz
    have h := rational_point_solves_system h_condition (house_zero_eq_zero_house_function_and_theta_polynomials z hz'.1) hz'.2
    have h_height_pair_u_one : tr.eval (τ z) = uniformizer_x A B z := by
      simp only [pred_trace, hτ, eval_add, eval_mul, eval_C, eval_X]
      field_simp
      ring
    simp only [hpr, hqr, eval_comp, h_height_pair_u_one]
    exact h
  have g_nonzero_tau : τ (w i₀) = 0 := by simp [hτ, s]
  have hτ1 : τ (w i₁) = 1 := by simp only [hτ]; exact div_self quad_eq_three_q
  obtain ⟨F, residue_field_alg_inst, h_factor, u, h_factorization_2, h_approx_bound_10⟩ := existence_bounded_height_solution zero left_kernel_of_one_minus_eps hpn ext_implies_cohomological_dimension_growth_bound hN w
    (fun i k => (morphism_evaluation_at_points (w i) (Finset.mem_filter.1 (h_w_mem_t i)).1).1 k) h_pr_nat_degree.le rational_to_real_nat_degree.le (fun i => τ (w i))
    (fun i => (h_eval_tau_eq _ (h_w_mem_t i)).1) (fun i => (h_eval_tau_eq _ (h_w_mem_t i)).2) g_nonzero_tau hτ1
  set H : ℝ := G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) with hH
  have h_alg_indep_apply : 0 ≤ H := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    positivity
  have coeff_log_height_le : ∀ j, logHeight₁ (pr.coeff j) ≤ H := by
    intro j
    by_cases hj : j ≤ p.natDegree
    · calc logHeight₁ (pr.coeff j) ≤ logHeight₁ (algebraMap ℚ F (pr.coeff j)) := logHeight_monotone_under_embedding _
        _ = logHeight₁ (u (Sum.inl ⟨j, by omega⟩)) := by
          rw [solution_coefficient_formula hPdeg h_condition hp0 hpn ext_implies_cohomological_dimension_growth_bound (by omega) w hw_mem hw0 hwB i₀ i₁ u h_factorization_2]
        _ ≤ H := h_approx_bound_10 _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), logHeight₁_zero]
      exact h_alg_indep_apply
  obtain ⟨a, ha, hk⟩ := rational_root_height_bound_interpolation_and_height_bounds pr (by omega) h_alg_indep_apply coeff_log_height_le
  have h1 : 1 ≤ T₀.card := by omega
  refine multivariate_polynomial_interpolation_bound_bounded_height_interpolation (Finset.filter_subset _ _) (by nlinarith) (h_pr_nat_degree.le.trans (by nlinarith))
    (rational_to_real_nat_degree.le.trans (by nlinarith)) τ h_eval_tau_eq ha (fun z hz => ?_)
  obtain ⟨k, nat_degree_le_k, diophantine_approximation_property_holds_integral_extension_auto⟩ := hk (τ z) (z 0) (h_eval_tau_eq z hz).1
  rw [h_pr_nat_degree] at diophantine_approximation_property_holds_integral_extension_auto
  exact ⟨k, nat_degree_le_k, exponential_bound_transitivity hH left_kernel_of_one_minus_eps (by exact_mod_cast hpn) h_one_le_g h_poly_growth_2 ((morphism_evaluation_at_points z (Finset.mem_filter.1 hz).1).1 0) diophantine_approximation_property_holds_integral_extension_auto⟩

end valuation_height_bounds_4.diophantine_counting_height_bounds
