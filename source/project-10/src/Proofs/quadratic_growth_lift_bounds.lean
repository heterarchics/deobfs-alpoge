module
public import Proofs.field_extension_transfer
public import Proofs.mv_poly_eval_elim
public import Proofs.polynomial_l1_norm_height

public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial bounded_height_framework.V.integral_over_ideal
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility mv_polynomial_coefficient_sum_abs multivariate_polynomial_height_axioms_hold nat_abs_sum_finset_sum_le_algebraic_height_bounds_5 nat_abs_sum_finset_prod_le_algebraic_height_bounds_5 nat_abs_sum_mul_le_algebraic_height_bounds_5
  nat_abs_sum_monomial_algebraic_height_bounds_5 monomial_totalDegree_le_sum)
open Fintype (card)

private theorem grow_fun_quadratic_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem six_b_le_b_plus_two_sq (b : ℕ) : 6 * b ≤ (b + 2) ^ 2 := by
  rcases Nat.lt_or_ge b 2 with h | h <;> nlinarith

private theorem as_plus_3a3_le_b_plus_two_sq {a b s : ℕ} (ha : a ≤ b) (hs : s ≤ b) :
    a * s + 3 * a + 3 ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem one_plus_sn_le_g_plus_two_sq {s n g : ℕ} (hs : s ≤ g) (hn : n ≤ g) :
    1 + (s + 1) * n ≤ (g + 2) ^ 2 := by
  nlinarith

private theorem b_plus_ab_le_b_plus_two_sq {a b : ℕ} (h : a ≤ b) : b + a * b ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem sorted_enumeration_exists {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    ∃ L : ℕ → ℕ, L 0 = g ∧ (∀ k, L (k + 1) = G (L k)) ∧ Monotone L ∧ L 10 ≤ G' g := by
  have fiber_product_construction : id ≤ G := fun b => by
    have := grow_fun_quadratic_lower_bound h.1 b
    simp only [id]
    nlinarith
  refine ⟨fun k => G^[k] g, rfl, fun k => Function.iterate_succ_apply' G k g,
    fun i j hij => Function.monotone_iterate_of_id_le fiber_product_construction hij g, ?_⟩
  exact (Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num : 10 ≤ 99) g).trans (h.2 g)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent a P)
    (hab : a ≤ b) : main_estimates_and_descent b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private theorem poly_of_mv_poly_degree_monotone_field_extension_transfer {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : poly_of_mv_poly_bounded_bounded_model_framework a q) (hab : a ≤ b) : poly_of_mv_poly_bounded_bounded_model_framework b q :=
  ⟨h.1.trans hab, fun k => poly_degree_monotone_algebraic_independence_bounding (h.2 k) hab⟩

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : bounded_dependence_with_constant a y x) (hab : a ≤ b) : bounded_dependence_with_constant b y x :=
  let ⟨H, h0, hH, hx⟩ := h
  ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding hH hab, hx⟩

private theorem field_extension_data.mono {g g' : ℕ} {X : transcendence_data_diophantine_approximation_framework_2} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : field_extension_data g X y c w)
    (hg : g ≤ g') : field_extension_data g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => monotone_in_degree_parameter_height_bound_implication_chain (h.size.1 j) hg,
    fun l => monotone_in_degree_parameter_height_bound_implication_chain (h.size.2.1 l) hg, fun i => monotone_in_degree_parameter_height_bound_implication_chain (h.size.2.2 i) hg⟩

private theorem divisibility_zero_polynomial {σ : Type} (b : ℕ) : main_estimates_and_descent b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem height_bound_constant_int {σ : Type} {b : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ b) :
    main_estimates_and_descent b (C m : MvPolynomial σ ℤ) := by
  change choice_admissibility 2 b _
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, nat_abs_sum_monomial_algebraic_height_bounds_5]
  exact h

private theorem degree_bound_of_one_bounded_complexity_framework {σ : Type} (b : ℕ) : main_estimates_and_descent b (1 : MvPolynomial σ ℤ) := by
  have h := height_bound_constant_int (σ := σ) (b := b) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [map_one] at h

private theorem g_tightness_prod {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {b : ℕ}
    (h : ∀ i ∈ s, main_estimates_and_descent b (f i)) : main_estimates_and_descent (s.card * b) (∏ i ∈ s, f i) := by
  change choice_admissibility 2 _ _
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (nat_abs_sum_finset_prod_le_algebraic_height_bounds_5 _ _).trans ?_⟩
  · exact (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).1).trans_eq (smul_eq_mul _ _)
  · calc ∏ i ∈ s, mv_polynomial_coefficient_sum_abs (f i) ≤ ∏ _i ∈ s, 2 ^ b := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * b) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem poly_height_mul_constant {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    {r : MvPolynomial σ ℤ} (hp : poly_of_mv_poly_bounded_bounded_model_framework a p) (hr : main_estimates_and_descent b r) :
    poly_of_mv_poly_bounded_bounded_model_framework (a + b) (p * Polynomial.C r) :=
  ⟨(Polynomial.natDegree_mul_C_le _ _).trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_mul_C]
    exact (multivariate_polynomial_height_axioms_hold σ 2 a b _ _ le_rfl).2.2.2.1 (hp.2 k) hr⟩

private theorem pred_const_poly {σ : Type} {b : ℕ} {r : MvPolynomial σ ℤ} (hr : main_estimates_and_descent b r) :
    poly_of_mv_poly_bounded_bounded_model_framework b (Polynomial.C r) :=
  ⟨by simp, fun k => by
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hr, divisibility_zero_polynomial b]⟩

private theorem poly_height_derivative {σ : Type} {b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : poly_of_mv_poly_bounded_bounded_model_framework b q) : poly_of_mv_poly_bounded_bounded_model_framework (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := h.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h0 : q.coeff (n + 1) = 0
  · rw [h0, zero_mul]
    exact divisibility_zero_polynomial _
  · have hn : n + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h0).trans h.1
    have hc : ((n : MvPolynomial σ ℤ) + 1) = C ((n + 1 : ℕ) : ℤ) := by simp
    rw [hc, two_mul]
    exact (multivariate_polynomial_height_axioms_hold σ 2 b b _ _ le_rfl).2.2.2.1 (h.2 (n + 1))
      (height_bound_constant_int ((Int.natAbs_natCast _).trans_le (hn.trans Nat.lt_two_pow_self.le)))

private theorem eval_rename_elim_eq_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (a.eval₂ (rename some).toRingHom (X none)) := by
  set v := fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x)
  have h := Polynomial.hom_eval₂ a (rename some).toRingHom (aeval v).toRingHom (X none)
  have hc : (aeval v).toRingHom.comp (rename some).toRingHom = ring_hom_from_pq c x := by
    ext i <;> simp [ring_hom_from_pq, v]
  rw [hc] at h
  simpa [poly_eval_via_split_hom, v] using h.symm

private theorem height_bound_eval_rename {σ : Type} {b : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : poly_of_mv_poly_bounded_bounded_model_framework b a) :
    main_estimates_and_descent (3 * b) (a.eval₂ (rename some).toRingHom (X none : MvPolynomial (Option σ) ℤ)) := by
  have hX : ∀ i : σ, choice_admissibility 2 1 (X (some i) : MvPolynomial (Option σ) ℤ) := fun i =>
    ⟨by simp [totalDegree_X], by rw [X, nat_abs_sum_monomial_algebraic_height_bounds_5]; norm_num⟩
  have log_height_bound : ∀ k ∈ a.support,
      ((rename some).toRingHom (a.coeff k) * X none ^ k).totalDegree ≤ 3 * b ∧
        mv_polynomial_coefficient_sum_abs ((rename some).toRingHom (a.coeff k) * X none ^ k) ≤ 2 ^ (2 * b) := by
    intro k hk
    have hk : k ≤ b := (Polynomial.le_natDegree_of_mem_supp k hk).trans h.1
    have hr : choice_admissibility 2 (b + b * 1) (rename some (a.coeff k)) := by
      rw [← aeval_X_left_apply (rename some (a.coeff k)), aeval_rename]
      exact (multivariate_polynomial_height_axioms_hold σ 2 b 1 (a.coeff k) (a.coeff k) le_rfl).2.2.2.2.2 _ _ (h.2 k) hX
    rw [X_pow_eq_monomial]
    refine ⟨(totalDegree_mul _ _).trans ?_, (nat_abs_sum_mul_le_algebraic_height_bounds_5 _ _).trans ?_⟩
    · have hm := monomial_totalDegree_le_sum (Finsupp.single (none : Option σ) k) (1 : ℤ)
      rw [Finsupp.sum_single_index rfl] at hm
      exact (Nat.add_le_add hr.1 hm).trans (by omega)
    · rw [nat_abs_sum_monomial_algebraic_height_bounds_5]
      simpa [two_mul] using hr.2
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  change choice_admissibility 2 _ _
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => (log_height_bound k hk).1),
    (nat_abs_sum_finset_sum_le_algebraic_height_bounds_5 _ _).trans ?_⟩
  have hcard : a.support.card ≤ 2 ^ b := by
    refine (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans ?_
    rw [Finset.card_range]
    have := h.1
    have := Nat.lt_two_pow_self (n := b)
    omega
  calc ∑ k ∈ a.support, mv_polynomial_coefficient_sum_abs ((rename some).toRingHom (a.coeff k) * X none ^ k)
      ≤ ∑ _k ∈ a.support, 2 ^ (2 * b) := Finset.sum_le_sum fun k hk => (log_height_bound k hk).2
    _ = a.support.card * 2 ^ (2 * b) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ b * 2 ^ (2 * b) := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (3 * b) := by rw [← pow_add]; ring_nf

private theorem degree_bound_aeval_2 {G : ℕ → ℕ} (hR : size_bound_class.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {ι : Type}
    {b : ℕ} {w : ι → E.K} (hw : ∀ l, bounded_dependence_with_constant b E.y (w l)) {P : MvPolynomial ι ℤ}
    (hP : main_estimates_and_descent b P) : bounded_dependence_with_constant (G b) E.y (aeval w P) :=
  (hR E b ι).1 w _ hw ⟨P, 1, hP, degree_bound_of_one_bounded_complexity_framework b, by simp, by simp⟩

theorem field_combined_lift_preservation : growth_bound_polynomial := by
  intro free cover identities tree G G' hlift f_is_additive deriv generator exchange g X τ γ ι _ _ _ y c w
    hX hs B _ ξ hB h_sized hξ
  classical
  obtain ⟨ht_component, h_intro_var_36, -⟩ := f_is_additive
  obtain ⟨L, l_pos, h_decomposition, height_bound_le, field_descent_valuation_2⟩ := sorted_enumeration_exists hlift g
  have hsq : ∀ k, (L k + 2) ^ 2 ≤ L (k + 1) := fun k => by
    rw [h_decomposition]
    exact grow_fun_quadratic_lower_bound hlift.1 (L k)
  have hsg : X.s ≤ g := by have := hX.card_le; omega
  have g_in_closure : ∀ k, g ≤ L k := fun k => l_pos ▸ height_bound_le (Nat.zero_le k)
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have up : ∀ {k x}, bounded_dependence_with_constant (G (L k)) y x → bounded_dependence_with_constant (L (k + 1)) y x := fun h => by
    rwa [h_decomposition]
  have mono : ∀ {i j x}, bounded_dependence_with_constant (L i) y x → i ≤ j → bounded_dependence_with_constant (L j) y x := fun h hij =>
    monotone_in_degree_parameter_height_bound_implication_chain h (height_bound_le hij)
  have base : ∀ {k x}, bounded_dependence_with_constant g y x → bounded_dependence_with_constant (L k) y x := fun h => monotone_in_degree_parameter_height_bound_implication_chain h (g_in_closure _)
  have bound_add_diophantine_approximation_bounds_7 : ∀ {k a b}, bounded_dependence_with_constant (L k) y a → bounded_dependence_with_constant (L k) y b →
      bounded_dependence_with_constant (L (k + 1)) y (a + b) := fun ha hb => up (ht_component E _ _ _ ha hb).1
  have hmul : ∀ {k a b}, bounded_dependence_with_constant (L k) y a → bounded_dependence_with_constant (L k) y b →
      bounded_dependence_with_constant (L (k + 1)) y (a * b) := fun ha hb => up (ht_component E _ _ _ ha hb).2.1
  have hinv : ∀ {k a}, bounded_dependence_with_constant (L k) y a → bounded_dependence_with_constant (L (k + 1)) y a⁻¹ :=
    fun ha => up (ht_component E _ _ _ ha ha).2.2.2.1
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → bounded_dependence_with_constant (L 1) y (m : X.K) := fun m hm => by
    have hT := hX.size.2.2 ⟨0, hs⟩
    have h := (ht_component E g _ _ hT hT).2.2.2.2.2 m hm
    rwa [h_decomposition, l_pos]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ {k}, 1 ≤ k → bounded_dependence_with_constant (L k) y (0 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 0 (by simp)) hk
  have house_one_le_one_house_function_and_theta_polynomials : ∀ {k}, 1 ≤ k → bounded_dependence_with_constant (L k) y (1 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])) hk
  have heval : ∀ {k} {μ : Type} {v : μ → X.K} {P : MvPolynomial μ ℤ},
      (∀ l, bounded_dependence_with_constant (L k) y (v l)) → main_estimates_and_descent (L k) P → bounded_dependence_with_constant (L (k + 1)) y (aeval v P) :=
    fun boolean_component_weight hP => up (degree_bound_aeval_2 h_intro_var_36 E boolean_component_weight hP)
  have bound_monotone_exponent : ∀ k, G (L k) = L (k + 1) := fun k => (h_decomposition k).symm
  obtain ⟨B', _, η, root, par, rk, pos, hcard, hentry, bounded_integral_power_and_root, hT, hη, hrk, reduce_polynomial_identity_to_S, tree_last_prop⟩ :=
    tree X hs B ξ hξ
  have eta_bound_2 : ∀ β i, bounded_dependence_with_constant g y (η β i) := fun β i => by
    rcases hentry β i with h | ⟨β', i', h⟩ <;> rw [h]
    exacts [hX.size.2.2 i, h_sized β' i']
  obtain ⟨ϑ, W, h_threshold_pos, h_bound_45, h_int_structure, hW, hW', exists_orthogonal_nilpotent_element, hgen⟩ := generator g X τ γ ι y c w hX
  rw [← l_pos, bound_monotone_exponent, zero_add] at h_threshold_pos h_bound_45
  have hD : ∀ a β i, bounded_dependence_with_constant (L 2) y (X.D a (η β i)) := by
    intro a β i
    have hc0 : ∀ j, bounded_dependence_with_constant (L 1) y (X.D a (c j)) := fun j => by
      rw [X.vertical a _ (by rw [hX.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
      exact house_zero_eq_zero_house_function_and_theta_polynomials le_rfl
    have analytic_approx : ∀ i, bounded_dependence_with_constant (L 1) y (X.D a (X.T i)) := fun i => by
      rw [X.dual]
      split_ifs
      exacts [house_one_le_one_house_function_and_theta_polynomials le_rfl, house_zero_eq_zero_house_function_and_theta_polynomials le_rfl]
    exact up (deriv (L 1) X τ γ ι y c w (X.D a) (hX.mono (g_in_closure 1)) hc0 analytic_approx _ (base (eta_bound_2 β i)))
  have nonvanishing_log_representation : ∀ β, bounded_dependence_with_constant (L 5) y (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β)) := fun β =>
    up ((h_intro_var_36 E (L 4) (Fin X.s)).2 (Matrix.of fun a i => X.D a (η β i) / η β i)
      (by rw [Fintype.card_fin]; exact hsg.trans (g_in_closure 4)) fun a i => by
        rw [Matrix.of_apply, div_eq_mul_inv]
        exact hmul (mono (hD a β i) (by norm_num)) (hinv (base (eta_bound_2 β i))))
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), main_estimates_and_descent (L 1) P ∧
      n ≠ 0 ∧ m ≠ 0 ∧ bounded_dependence_with_constant (L 3) y n ∧ bounded_dependence_with_constant (L 3) y m ∧ (β ≠ root →
        ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
        ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) P) = n ∧
        ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) P) = m ∧
        wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η (par β)) * η (par β) (pos β) * n =
          -(wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, divisibility_zero_polynomial _, one_ne_zero, one_ne_zero, house_one_le_one_house_function_and_theta_polynomials (by norm_num),
        house_one_le_one_house_function_and_theta_polynomials (by norm_num), fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hX (η β) (η (par β)) (pos β)
        (fun i => ⟨eta_bound_2 β i, eta_bound_2 (par β) i⟩) (hη β).1 (hη (par β)).1 (reduce_polynomial_identity_to_S β h).2
      rw [← l_pos, bound_monotone_exponent, zero_add] at hPb
      have pair_fst_arg : ∀ l, bounded_dependence_with_constant (L 2) y
          (Sum.elim c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) l) := by
        rintro (j | _ | i)
        exacts [base (hX.size.1 j), base (eta_bound_2 _ _), base (eta_bound_2 _ _)]
      have hd : ∀ i, main_estimates_and_descent (L 2) (pderiv i P) := fun i => by
        refine poly_degree_monotone_algebraic_independence_bounding ((multivariate_polynomial_height_axioms_hold _ 2 (L 1) (L 1) P P le_rfl).2.2.2.2.1 i hPb) ?_
        have : 6 * L 1 ≤ L 2 := (six_b_le_b_plus_two_sq _).trans (hsq 1)
        omega
      refine ⟨P, _, _, hPb, h1, h2, ?_, ?_, fun _ => ⟨h0, rfl, rfl, h3⟩⟩ <;>
        rw [mv_polynomial_eval_sum_elim] <;> exact heval pair_fst_arg (hd _)
  choose P du dual_deriv_bound hPb h_du_ne_zero h_choose_fifth h_extra_28 hp_bound hP using hex
  have w_subset_symm : bounded_dependence_with_constant (L 3) y (poly_eval_via_split_hom c X.T ϑ (Polynomial.derivative W)) := by
    rw [eval_rename_elim_eq_aeval]
    refine heval (fun o => ?_) (poly_degree_monotone_algebraic_independence_bounding (height_bound_eval_rename (poly_height_derivative h_bound_45))
      (by rw [← mul_assoc]; exact (six_b_le_b_plus_two_sq _).trans (hsq 1)))
    rcases o with _ | j | i
    exacts [mono h_threshold_pos (by norm_num), base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨a₀, h_cond_p0_prime, ha₀, ha₀', hsub, h_sub, nonzero_witness⟩ : ∃ a₀ h_cond_p0_prime : X.K, a₀ ≠ 0 ∧ h_cond_p0_prime ≠ 0 ∧
      a₀ - h_cond_p0_prime = ϑ ∧ bounded_dependence_with_constant (L 2) y a₀ ∧ bounded_dependence_with_constant (L 2) y h_cond_p0_prime := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], house_one_le_one_house_function_and_theta_polynomials (by norm_num),
        house_one_le_one_house_function_and_theta_polynomials (by norm_num)⟩
    · refine ⟨ϑ + ϑ, ϑ, ?_, h, by ring, bound_add_diophantine_approximation_bounds_7 h_threshold_pos h_threshold_pos, mono h_threshold_pos (by norm_num)⟩
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero h
  let E₀ : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β)) ∪ Finset.univ.image du ∪
    Finset.univ.image dual_deriv_bound ∪ {poly_eval_via_split_hom c X.T ϑ (Polynomial.derivative W), a₀, h_cond_p0_prime}
  have h_disjoint_surj_2 : ∀ x ∈ E₀, x ≠ 0 ∧ bounded_dependence_with_constant (L 5) y x := by
    intro x hx
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    exacts [⟨(hη p.1).2.1 p.2, base (eta_bound_2 _ _)⟩, ⟨(hη β).1, nonvanishing_log_representation β⟩,
      ⟨h_du_ne_zero β, mono (h_extra_28 β) (by norm_num)⟩, ⟨h_choose_fifth β, mono (hp_bound β) (by norm_num)⟩,
      ⟨hW', mono w_subset_symm (by norm_num)⟩, ⟨ha₀, mono h_sub (by norm_num)⟩,
      ⟨ha₀', mono nonzero_witness (by norm_num)⟩]
  have h_card_le_3 : card B' ≤ L 1 := by
    have h0 := hsq 0
    rw [l_pos] at h0
    exact hcard.trans ((one_plus_sn_le_g_plus_two_sq hsg hB).trans h0)
  have h_e0_card_le_l2 : E₀.card ≤ L 2 := by
    have h : E₀.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_le_three)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
        · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
            exact Finset.card_image_le.trans (by simp)
        · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    have hsL : X.s ≤ L 1 := hsg.trans (g_in_closure 1)
    have : card B' * X.s + 3 * card B' + 3 ≤ L 2 := (as_plus_3a3_le_b_plus_two_sq h_card_le_3 hsL).trans (hsq 1)
    omega
  let F₀ : Finset X.K := E₀ ∪ E₀.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ bounded_dependence_with_constant (L 6) y x ∧ x⁻¹ ∈ F₀ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(h_disjoint_surj_2 x h).1, mono (h_disjoint_surj_2 x h).2 (by norm_num),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (h_disjoint_surj_2 z hz).1, hinv (h_disjoint_surj_2 z hz).2, ?_⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hz
  have h_card_bound_10 : F₀.card ≤ L 3 :=
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)).trans (by
      have : 6 * L 2 ≤ L 3 := (six_b_le_b_plus_two_sq (L 2)).trans (hsq 2)
      omega)
  have h_e0_subset_f0 : ∀ x, x ∈ E₀ → x ∈ F₀ := fun x hx => Finset.mem_union_left _ hx
  have hrep : ∀ f : F₀, ∃ q a, main_estimates_and_descent (L 7) q ∧ poly_of_mv_poly_bounded_bounded_model_framework (L 7) a ∧ ring_hom_from_pq c X.T q ≠ 0 ∧
      ring_hom_from_pq c X.T q * f.1 = poly_eval_via_split_hom c X.T ϑ a := fun f => by
    rw [← bound_monotone_exponent]
    exact hgen (L 6) (g_in_closure 6) f.1 (hF₀ f.1 f.2).2.1
  choose q num hqb h_num_bound hq hnum using hrep
  have h_card_le_l : F₀.card ≤ L 7 := h_card_bound_10.trans (height_bound_le (by norm_num))
  let dl : MvPolynomial (γ ⊕ Fin X.s) ℤ := ∏ f : F₀, q f
  have val_bound_shift : main_estimates_and_descent (L 8) dl := by
    refine poly_degree_monotone_algebraic_independence_bounding (g_tightness_prod _ _ fun f _ => hqb f) ?_
    rw [Finset.card_univ, Fintype.card_coe]
    have : L 7 + F₀.card * L 7 ≤ L 8 := (b_plus_ab_le_b_plus_two_sq h_card_le_l).trans (hsq 7)
    omega
  have h_is_unit : ring_hom_from_pq c X.T dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hq f
  have poly_eval_mul_c : ∀ p r, poly_eval_via_split_hom c X.T ϑ (p * Polynomial.C r) =
      poly_eval_via_split_hom c X.T ϑ p * ring_hom_from_pq c X.T r := fun p r => by
    simp only [poly_eval_via_split_hom, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have eval_nonzero : ∀ f : F₀, ∃ p, poly_of_mv_poly_bounded_bounded_model_framework (L 8) p ∧
      ring_hom_from_pq c X.T dl * f.1 = poly_eval_via_split_hom c X.T ϑ p := by
    intro f
    refine ⟨num f * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g), poly_of_mv_poly_degree_monotone_field_extension_transfer
      (poly_height_mul_constant (h_num_bound f) (g_tightness_prod _ _ fun g _ => hqb g)) ?_, ?_⟩
    · have : (Finset.univ.erase f).card ≤ L 7 := Finset.card_erase_le.trans
        (by rw [Finset.card_univ, Fintype.card_coe]; exact h_card_le_l)
      exact (b_plus_ab_le_b_plus_two_sq this).trans (hsq 7)
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), poly_eval_mul_c, ← hnum,
        map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {ring_hom_from_pq c X.T dl, (ring_hom_from_pq c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = ring_hom_from_pq c X.T dl ∨ x = (ring_hom_from_pq c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h =>
      (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  have bounded_dependence_eval : bounded_dependence_with_constant (L 9) y (ring_hom_from_pq c X.T dl) := by
    rw [mv_polynomial_eval_sum_elim]
    refine heval (fun l => ?_) val_bound_shift
    rcases l with j | i
    exacts [base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨F, f_contains_f0, h_finset, h_finset_cover, hF0, h_cont_inv, h_card_le_g⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (ring_hom_from_pq c X.T dl)⁻¹ ∈ F ∧
      (∀ x ∈ F, x ∈ F₀ ∨ x = ring_hom_from_pq c X.T dl ∨ x = (ring_hom_from_pq c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {ring_hom_from_pq c X.T dl, (ring_hom_from_pq c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases,
      ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      exacts [(hF₀ x h).1, h_is_unit, inv_ne_zero h_is_unit]
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.2
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hFs : ∀ x ∈ F, bounded_dependence_with_constant (L 10) y x := fun x hx => by
    rcases h_finset_cover x hx with h | rfl | rfl
    exacts [mono (hF₀ x h).2.1 (by norm_num), mono bounded_dependence_eval (by norm_num), hinv bounded_dependence_eval]
  have slope_eq_lambda : ∀ f : F, ∃ p, poly_of_mv_poly_bounded_bounded_model_framework (L 9) p ∧ ring_hom_from_pq c X.T dl * f.1 = poly_eval_via_split_hom c X.T ϑ p := by
    intro f
    rcases h_finset_cover f.1 f.2 with h | h | h
    · obtain ⟨p, hpb, hp⟩ := eval_nonzero ⟨f.1, h⟩
      exact ⟨p, poly_of_mv_poly_degree_monotone_field_extension_transfer hpb (height_bound_le (by norm_num)), hp⟩
    · refine ⟨Polynomial.C (dl * dl), pred_const_poly (poly_degree_monotone_algebraic_independence_bounding
        ((multivariate_polynomial_height_axioms_hold _ 2 (L 8) (L 8) dl dl le_rfl).2.2.2.1 val_bound_shift val_bound_shift) ?_), ?_⟩
      · have : 6 * L 8 ≤ L 9 := (six_b_le_b_plus_two_sq (L 8)).trans (hsq 8)
        omega
      · rw [h, poly_eval_via_split_hom, Polynomial.eval₂_C, map_mul]
    · refine ⟨Polynomial.C 1, pred_const_poly (degree_bound_of_one_bounded_complexity_framework _), ?_⟩
      rw [h, mul_inv_cancel₀ h_is_unit, poly_eval_via_split_hom, Polynomial.eval₂_C, map_one]
  choose el h_el_prop slope_eq_lambda using slope_eq_lambda
  have surj_or_wronskian : ∀ x, ((((∃ p : B' × Fin X.s, η p.1 p.2 = x) ∨ ∃ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β) = x) ∨
      ∃ β, du β = x) ∨ ∃ β, dual_deriv_bound β = x) → x ∈ F₀ := by
    intro x hx
    refine h_e0_subset_f0 _ ?_
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl hx
  have eta_in_f0 : ∀ β i, η β i ∈ F₀ := fun β i => surj_or_wronskian _ (Or.inl (Or.inl (Or.inl ⟨(β, i), rfl⟩)))
  have h_inv_wronskian : ∀ β, (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β))⁻¹ ∈ F₀ := fun β =>
    (hF₀ _ (surj_or_wronskian _ (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))).2.2
  have h_inv_in_f : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (surj_or_wronskian _ (Or.inl (Or.inr ⟨β, rfl⟩)))).2.2
  have h_inv_in_f0 : ∀ β, (dual_deriv_bound β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (surj_or_wronskian _ (Or.inr ⟨β, rfl⟩))).2.2
  have poly_eval_inv_in_f0 : (poly_eval_via_split_hom c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (h_e0_subset_f0 _ (by simp [E₀]))).2.2
  have h_mem_f0_2 : a₀ ∈ F₀ := h_e0_subset_f0 _ (by simp [E₀])
  have h_mem_f0 : h_cond_p0_prime ∈ F₀ := h_e0_subset_f0 _ (by simp [E₀])
  let 𝓜 : auxiliary_structure_system_frame γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, h_cont_inv f.1 f.2⟩
      fr := fun β i => ⟨η β i, f_contains_f0 _ (eta_in_f0 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, f_contains_f0 _ (h_inv_in_f β)⟩
      u' := fun β => ⟨(dual_deriv_bound β)⁻¹, f_contains_f0 _ (h_inv_in_f0 β)⟩
      lattice_elem_from_scalars := fun β => ⟨(wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β))⁻¹, f_contains_f0 _ (h_inv_wronskian β)⟩
      monic := ⟨h_int_structure, fun _ => Polynomial.monic_X⟩
      relfinrank_le_poly_degree := fun β => (hη β).2.2
      adjoin_single_finite_dim_le_degree := hrk
      step := fun β h => ⟨(reduce_polynomial_identity_to_S β h).1, fun i hi => Subtype.ext ((reduce_polynomial_identity_to_S β h).2 i hi)⟩ }
  let e : {x // x ∈ F} := ⟨_, f_contains_f0 _ poly_eval_inv_in_f0⟩
  have fiber_product_construction : valuation_extension_condition_polynomial_eliminability 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2),
      fun i => congrFun bounded_integral_power_and_root i, ?_, ?_⟩
    · change (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [bounded_integral_power_and_root]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, field_inverse_identity (hη β).1 (hη (par β)).1 (h_du_ne_zero β) (h_choose_fifth β) h3⟩
      · change (du β)⁻¹ * ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_du_ne_zero β)
      · change (dual_deriv_bound β)⁻¹ * ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_choose_fifth β)
  have h_card_bound_6 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hX.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S)
      (v' : {x // x ∈ F} → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (ideal_of_evaluation_map c) c' → IsUnit (ring_hom_from_pq c' T' 𝓜.dl) →
      poly_eval_via_split_hom c' T' Θ 𝓜.W = 0 → (∀ f, ring_hom_from_pq c' T' 𝓜.dl * v' f = poly_eval_via_split_hom c' T' Θ (𝓜.el f)) →
      ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (ideal_of_evaluation_map (combine_evaluation_data c X.T ϑ Subtype.val)) (combine_evaluation_data c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c
      X.T ϑ Subtype.val c' T' Θ v' h_int_structure exists_orthogonal_nilpotent_element hW slope_eq_lambda
      (free X.K X.κ γ (Fin X.s) c X.T h_card_bound_6 X.basis.1 S c' T' hc') hunit hΘ hv'
  let property_B_monotone_in_R : {x // x ∈ F} := ⟨a₀, f_contains_f0 _ h_mem_f0_2⟩
  let sa' : {x // x ∈ F} := ⟨h_cond_p0_prime, f_contains_f0 _ h_mem_f0⟩
  let eval_sum_poly : {x // x ∈ F} := ⟨(ring_hom_from_pq c X.T dl)⁻¹, h_finset⟩
  have hG' : ∀ {k}, k ≤ 10 → L k ≤ G' g := fun hk => (height_bound_le hk).trans field_descent_valuation_2
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val,
    ⟨?_, poly_degree_monotone_algebraic_independence_bounding val_bound_shift (hG' (by norm_num)), poly_of_mv_poly_degree_monotone_field_extension_transfer h_bound_45 (hG' (by norm_num)),
      fun f => poly_of_mv_poly_degree_monotone_field_extension_transfer (h_el_prop f) (hG' (by norm_num)),
      fun β => poly_degree_monotone_algebraic_independence_bounding (hPb β) (hG' (by norm_num))⟩,
    monotone_in_degree_parameter_height_bound_implication_chain h_threshold_pos (hG' (by norm_num)), fun f => monotone_in_degree_parameter_height_bound_implication_chain (hFs f.1 f.2) field_descent_valuation_2,
    ?_, ?_, h_is_unit, hW, slope_eq_lambda, ?_, ?_⟩
  · rw [Fintype.card_coe]
    have := hX.card_le
    have h3 : L 3 ≤ L 9 := height_bound_le (by norm_num)
    have h1 : L 1 ≤ L 9 := height_bound_le (by norm_num)
    have hg : g ≤ L 9 := g_in_closure 9
    have : 6 * L 9 ≤ L 10 := (six_b_le_b_plus_two_sq (L 9)).trans (hsq 9)
    have := hG' (le_refl 10)
    omega
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') fiber_product_construction
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨property_B_monotone_in_R, sa', eval_sum_poly, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_t_mem_invariant := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_t_mem_invariant (MvPolynomial.X (Sum.inr (some property_B_monotone_in_R)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [ideal_of_evaluation_map, RingHom.mem_ker, map_sub, aeval_X, combine_evaluation_data, Sum.elim_inr,
          Option.elim_some, Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := h_t_mem_invariant (MvPolynomial.X (Sum.inr (some eval_sum_poly)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [ideal_of_evaluation_map, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename,
        combine_evaluation_data, Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← mv_polynomial_eval_sum_elim]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_is_unit))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, combine_evaluation_data, Sum.elim_inr,
      Sum.elim_comp_inl, Option.elim_some, Option.elim_none, ← mv_polynomial_eval_sum_elim] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_t_mem_invariant fiber_product_construction).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := tree_last_prop β
    exact ⟨β', π, h⟩

end bounded_height_framework.V.algebraic_independence_bounding.Field
