module
public import Proofs.field_extension_transfer
public import Proofs.mv_poly_eval_elim
public import Proofs.polynomial_l1_norm_height
public import Proofs.witt_vector_filtration_eval

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial Module bounded_height_framework.V.integral_over_ideal
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_coefficient_sum_abs mv_polynomial_l1_norm_mul_le max_coeff_prod_le_prod_polynomial_l1_norm_height mv_polynomial_l1_norm_finset_sum_le mv_polynomial_l1_norm_monomial max_coeff_one_polynomial_l1_norm_height)
open Fintype (card)

namespace growth_bound_polynomial

theorem le_four_b_plus_four_implies_le_G_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {a b : ℕ} (h : a ≤ 4 * b + 4) : a ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

theorem product_le_G_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {a c b : ℕ} (ha : a ≤ b) (hc : c ≤ b) : a * c ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith [Nat.mul_le_mul ha hc]

theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [add_comm, Function.iterate_add_apply]
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_four_b_plus_four_implies_le_G_b hG (by omega))

theorem le_four_iterate_plus_four_implies_iterate_succ {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {a k b : ℕ} (h : a ≤ 4 * G^[k] b + 4) : a ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_four_b_plus_four_implies_le_G_b hG h

theorem product_le_iterate_G_succ {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {a c k b : ℕ} (ha : a ≤ G^[k] b) (hc : c ≤ G^[k] b) :
    a * c ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact product_le_G_b hG ha hc

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : main_estimates_and_descent a P) : main_estimates_and_descent b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {a b : ℕ} {x : K} (h : a ≤ b)
    (hx : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

theorem pred_holds_for_one {σ : Type} (k : ℕ) : main_estimates_and_descent k (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show mv_polynomial_coefficient_sum_abs (1 : MvPolynomial σ ℤ) ≤ 2 ^ k
  rw [max_coeff_one_polynomial_l1_norm_height]
  exact Nat.one_le_two_pow

theorem content_zero_bounded {σ : Type} (k : ℕ) : main_estimates_and_descent k (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem product_degree_bound_homogenization_degree_bounds_2 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) (hQ : main_estimates_and_descent b Q) :
    main_estimates_and_descent (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (mv_polynomial_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem g_tightness_prod {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, main_estimates_and_descent k (f i)) :
    main_estimates_and_descent (s.card * k) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (max_coeff_prod_le_prod_polynomial_l1_norm_height s f).trans ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ k fun i hi => (hf i hi).1
  · refine (Finset.prod_le_pow_card s _ (2 ^ k) fun i hi => (hf i hi).2).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm]

theorem max_coeff_pderiv_le {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (pderiv i P) ≤ P.totalDegree * mv_polynomial_coefficient_sum_abs P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
  rw [show mv_polynomial_coefficient_sum_abs P = ∑ m ∈ P.support, (P.coeff m).natAbs from rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, mv_polynomial_l1_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.finsupp_apply_le_sum m i).trans (le_totalDegree hm))

theorem pderiv_height {σ : Type} {k : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent k P) (i : σ) :
    main_estimates_and_descent (2 * k) (pderiv i P) := by
  refine ⟨(bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_vector_frobenius.pderiv_total_degree_le_polynomial_l1_norm_height i P).trans (hP.1.trans (by omega)), ?_⟩
  refine (max_coeff_pderiv_le i P).trans ?_
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2

theorem max_coeff_rename_le {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (rename f P) ≤ mv_polynomial_coefficient_sum_abs P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, mv_polynomial_l1_norm_monomial]


theorem poly_height_le_mono {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hp : bounded_univariate_poly_of_mv a p) :
    bounded_univariate_poly_of_mv b p :=
  ⟨hp.1.trans h, fun k => integrality_degree_monotone_polynomial_homogenization_lift h (hp.2 k)⟩

theorem poly_eval_map_eq_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {n : ℕ} (hn : a.natDegree < n) :
    poly_eval_via_split_hom c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k) := by
  rw [poly_eval_via_split_hom, Polynomial.eval₂_eq_sum_range' _ hn, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, eval_hom_eq_aeval]
  rfl

theorem coeff_bound_preserved_under_rename_growth_bound_polynomial {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) (n b : ℕ) (ha : ∀ k, main_estimates_and_descent b (a.coeff k)) :
    main_estimates_and_descent (b + 2 * n) (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_⟩
  · refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (ha k).1) ?_)
    rw [totalDegree_X_pow]
    have := Finset.mem_range.1 hk
    omega
  · calc ∑ k ∈ Finset.range n, mv_polynomial_coefficient_sum_abs (rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ)
        ≤ ∑ _k ∈ Finset.range n, 2 ^ b := Finset.sum_le_sum fun k _ => (mv_polynomial_l1_norm_mul_le _ _).trans (by
          rw [X_pow_eq_monomial, mv_polynomial_l1_norm_monomial, Int.natAbs_one, mul_one]
          exact (max_coeff_rename_le _ _).trans (ha k).2)
      _ = n * 2 ^ b := by simp
      _ ≤ 2 ^ (b + 2 * n) := by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega)))

theorem derivative_coeff_double_bound {σ : Type} {b : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : bounded_univariate_poly_of_mv b W)
    (k : ℕ) : main_estimates_and_descent (2 * b) ((Polynomial.derivative W).coeff k) := by
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact content_zero_bounded _
  have hk : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  have hQ : main_estimates_and_descent b ((k : MvPolynomial σ ℤ) + 1) := by
    rw [hC]
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    show mv_polynomial_coefficient_sum_abs (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) ≤ 2 ^ b
    rw [C_apply, mv_polynomial_l1_norm_monomial, Int.natAbs_natCast]
    exact hk.trans Nat.lt_two_pow_self.le
  rw [two_mul]
  exact product_degree_bound_homogenization_degree_bounds_2 (hW.2 (k + 1)) hQ

theorem sat_mono_in_g {g g' : ℕ} {X : transcendence_data_diophantine_approximation_framework_2} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : basis_structure g X y c w) : basis_structure g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => approximation_monotone_in_degree_approximation_ring_operations h (hS.size.1 j),
    fun l => approximation_monotone_in_degree_approximation_ring_operations h (hS.size.2.1 l), fun i => approximation_monotone_in_degree_approximation_ring_operations h (hS.size.2.2 i)⟩

variable {G : ℕ → ℕ}

theorem aeval_preserves_valuation_bound_growth_bound_polynomial (f_is_additive : size_bound_class.entropy_admissibility G) (E : alg_indep_data_algebraic_independence_bounding) {ι : Type} (w : ι → E.K) {k : ℕ}
    (hw : ∀ l, bounded_dependence_with_constant k E.y (w l)) {P : MvPolynomial ι ℤ} (hP : main_estimates_and_descent k P) : bounded_dependence_with_constant (G k) E.y (aeval w P) :=
  (f_is_additive.2.1 E k ι).1 w _ hw ⟨P, 1, hP, pred_holds_for_one k, by simp, by simp⟩

theorem iterated_valuation_bound (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) (deriv : field_derivation_closure G) {g : ℕ} {X : transcendence_data_diophantine_approximation_framework_2} {τ γ ι : Type}
    [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : basis_structure g X y c w)
    (hs : 0 < X.s) (u : Fin X.s → X.K) (hu : ∀ i, bounded_dependence_with_constant g y (u i)) :
    bounded_dependence_with_constant (G^[4] g) y (wronskian_determinant_diophantine_approximation_framework_2_2 X.D u) := by
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg : g ≤ G g := le_four_b_plus_four_implies_le_G_b hG (by omega)
  have valuation_subring_integral_2 : bounded_dependence_with_constant g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → bounded_dependence_with_constant (G g) y (m : X.K) := fun m hm =>
    (f_is_additive.1 E g _ _ valuation_subring_integral_2 valuation_subring_integral_2).2.2.2.2.2 m hm
  have h0 : bounded_dependence_with_constant (G g) y (0 : X.K) := by simpa using hconst 0 (by simp)
  have h1 : bounded_dependence_with_constant (G g) y (1 : X.K) := by simpa using hconst 1 (by simpa using Nat.one_le_two_pow)
  have hD : ∀ a x, bounded_dependence_with_constant (G g) y x → bounded_dependence_with_constant (G (G g)) y (X.D a x) := fun a x hx =>
    deriv (G g) X τ γ ι y c w (X.D a) (sat_mono_in_g hg hS)
      (fun j => by
        rw [X.vertical a (c j) (by rw [hS.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
        exact h0)
      (fun i => by
        rw [X.dual a i]
        split_ifs
        · exact h1
        · exact h0) x hx
  have hgg : G g ≤ G (G g) := le_four_b_plus_four_implies_le_G_b hG (by omega)
  have hentry : ∀ a i, bounded_dependence_with_constant (G (G (G g))) y (X.D a (u i) / u i) := fun a i => by
    rw [div_eq_mul_inv]
    exact (f_is_additive.1 E _ _ _ (hD a _ (approximation_monotone_in_degree_approximation_ring_operations hg (hu i)))
      (approximation_monotone_in_degree_approximation_ring_operations hgg (f_is_additive.1 E _ _ _ (hu i) (hu i)).2.2.2.1)).2.1
  have hcard : Fintype.card (Fin X.s) ≤ G (G (G g)) := by
    have := hS.card_le
    have h3 : G (G g) ≤ G (G (G g)) := le_four_b_plus_four_implies_le_G_b hG (by omega)
    simp only [Fintype.card_fin]
    omega
  exact (f_is_additive.2.1 E _ (Fin X.s)).2 _ hcard fun a i => hentry a i

end growth_bound_polynomial

open growth_bound_polynomial in
theorem field_combined_lift_preservation_conclusion : growth_bound_polynomial := by
  intro free cover identities tree G G' hL f_is_additive deriv generator exchange g X τ γ ι _ _ _ y c w hS hs B _ ξ hB h_choose_6 hξ
  classical
  have hG := hL.1
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have lv : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => iterate_monotone_teichmuller_lift_construction_3 hG h g
  have up : ∀ {i j : ℕ} {x : X.K}, i ≤ j → bounded_dependence_with_constant (G^[i] g) y x → bounded_dependence_with_constant (G^[j] g) y x :=
    fun h hx => approximation_monotone_in_degree_approximation_ring_operations (lv _ _ h) hx
  have T_lower_bound_via_x : ∀ {j : ℕ} {x : X.K}, bounded_dependence_with_constant g y x → bounded_dependence_with_constant (G^[j] g) y x :=
    fun hx => approximation_monotone_in_degree_approximation_ring_operations (lv 0 _ (Nat.zero_le _)) hx
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have h_n : card γ ≤ g := by have := hS.card_le; omega
  obtain ⟨B', _, η, root, par, rk, pos, hcard, h_p_divides, bounded_integral_power_and_root, hT, hη, hrk, reduce_polynomial_identity_to_S, tree_last_prop⟩ := tree X hs B ξ hξ
  have h_theta_bound_6 : ∀ β i, bounded_dependence_with_constant g y (η β i) := fun β i => by
    rcases h_p_divides β i with h | ⟨β', i', h⟩
    · rw [h]
      exact hS.size.2.2 i
    · rw [h]
      exact h_choose_6 β' i'
  have valuation_subring_integral_2 : bounded_dependence_with_constant g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have house_one_le_one_house_function_and_theta_polynomials : bounded_dependence_with_constant (G^[1] g) y (1 : X.K) := by
    simpa using (f_is_additive.1 E g _ _ valuation_subring_integral_2 valuation_subring_integral_2).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨ϑ, W, delta_kernel_prop, h_bound_60, h_int_structure, hW, hW', exists_orthogonal_nilpotent_element, hgen⟩ := generator g X τ γ ι y c w hS
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), main_estimates_and_descent (G g) P ∧ n ≠ 0 ∧ m ≠ 0 ∧
      bounded_dependence_with_constant (G^[3] g) y n ∧ bounded_dependence_with_constant (G^[3] g) y m ∧ (β ≠ root →
      ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η (par β)) * η (par β) (pos β) * n = -(wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, content_zero_bounded _, one_ne_zero, one_ne_zero, up (by norm_num) house_one_le_one_house_function_and_theta_polynomials, up (by norm_num) house_one_le_one_house_function_and_theta_polynomials,
        fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hS (η β) (η (par β)) (pos β)
        (fun i => ⟨h_theta_bound_6 β i, h_theta_bound_6 (par β) i⟩) (hη β).1 (hη (par β)).1 (reduce_polynomial_identity_to_S β h).2
      have complex_sign_to_zmod2 : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, main_estimates_and_descent (G^[2] g) Q → bounded_dependence_with_constant (G^[3] g) y
          (ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) Q) := fun Q hQ => by
        rw [eval_hom_eq_aeval]
        refine aeval_preserves_valuation_bound_growth_bound_polynomial f_is_additive E _ (fun l => ?_) hQ
        rcases l with j | (_ | i)
        · exact T_lower_bound_via_x (j := 2) (hS.size.1 j)
        · exact T_lower_bound_via_x (j := 2) (h_theta_bound_6 _ _)
        · exact T_lower_bound_via_x (j := 2) (h_theta_bound_6 _ _)
      have hd : ∀ i, main_estimates_and_descent (G^[2] g) (pderiv i P) := fun i =>
        integrality_degree_monotone_polynomial_homogenization_lift (le_four_iterate_plus_four_implies_iterate_succ hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega))
          (pderiv_height hPb i)
      exact ⟨P, _, _, hPb, h1, h2, complex_sign_to_zmod2 _ (hd _), complex_sign_to_zmod2 _ (hd _), fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du dual_deriv_bound hPb h_du_ne_zero h_choose_fifth h_extra_31 hp_bound hP using hex
  have hlj : ∀ β, bounded_dependence_with_constant (G^[4] g) y (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β)) := fun β =>
    iterated_valuation_bound hG f_is_additive deriv hS hs (η β) (h_theta_bound_6 β)
  have h_bounded_dep_13 : bounded_dependence_with_constant (G^[2] g) y ϑ := up (i := 1) (by norm_num) delta_kernel_prop
  obtain ⟨a₀, h_cond_p0_prime, ha₀, ha₀', hsub, h_sub_2, nonzero_witness⟩ : ∃ a₀ h_cond_p0_prime : X.K, a₀ ≠ 0 ∧ h_cond_p0_prime ≠ 0 ∧ a₀ - h_cond_p0_prime = ϑ ∧
      bounded_dependence_with_constant (G^[3] g) y a₀ ∧ bounded_dependence_with_constant (G^[3] g) y h_cond_p0_prime := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], up (by norm_num) house_one_le_one_house_function_and_theta_polynomials, up (by norm_num) house_one_le_one_house_function_and_theta_polynomials⟩
    · refine ⟨ϑ + ϑ, ϑ, by rw [← two_mul]; exact mul_ne_zero two_ne_zero h, h, by ring,
        (f_is_additive.1 E _ _ _ h_bounded_dep_13 h_bounded_dep_13).1, up (by norm_num) h_bounded_dep_13⟩
  have w_subset_symm : bounded_dependence_with_constant (G^[3] g) y (poly_eval_via_split_hom c X.T ϑ (Polynomial.derivative W)) := by
    have hn : (Polynomial.derivative W).natDegree < W.natDegree + 1 :=
      (Polynomial.natDegree_derivative_le W).trans_lt (by omega)
    rw [poly_eval_map_eq_aeval c X.T ϑ _ hn]
    refine aeval_preserves_valuation_bound_growth_bound_polynomial f_is_additive E _ (fun o => ?_)
      (integrality_degree_monotone_polynomial_homogenization_lift ?_ (coeff_bound_preserved_under_rename_growth_bound_polynomial _ _ _ (derivative_coeff_double_bound h_bound_60)))
    · rcases o with _ | j | i
      · exact h_bounded_dep_13
      · exact T_lower_bound_via_x (j := 2) (hS.size.1 j)
      · exact T_lower_bound_via_x (j := 2) (hS.size.2.2 i)
    · have := h_bound_60.1
      exact le_four_iterate_plus_four_implies_iterate_succ hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega)
  let true_side_finset : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β)) ∪ Finset.univ.image du ∪ Finset.univ.image dual_deriv_bound ∪
      {poly_eval_via_split_hom c X.T ϑ (Polynomial.derivative W), a₀, h_cond_p0_prime}
  have h_trans : ∀ x ∈ true_side_finset, x ≠ 0 ∧ bounded_dependence_with_constant (G^[4] g) y x := by
    intro x hx
    simp only [true_side_finset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    · exact ⟨(hη p.1).2.1 p.2, T_lower_bound_via_x (h_theta_bound_6 _ _)⟩
    · exact ⟨(hη β).1, hlj β⟩
    · exact ⟨h_du_ne_zero β, up (by norm_num) (h_extra_31 β)⟩
    · exact ⟨h_choose_fifth β, up (by norm_num) (hp_bound β)⟩
    · exact ⟨hW', up (by norm_num) w_subset_symm⟩
    · exact ⟨ha₀, up (by norm_num) h_sub_2⟩
    · exact ⟨ha₀', up (by norm_num) nonzero_witness⟩
  let F₀ : Finset X.K := true_side_finset ∪ true_side_finset.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ x⁻¹ ∈ F₀ ∧ bounded_dependence_with_constant (G^[5] g) y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(h_trans x h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), up (by norm_num) (h_trans x h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (h_trans z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz, ?_⟩
      exact (f_is_additive.1 E _ _ _ (h_trans z hz).2 (h_trans z hz).2).2.2.2.1
  have h_true_side_subset : ∀ x ∈ true_side_finset, x ∈ F₀ := fun x h => Finset.mem_union_left _ h
  have eta_in_f0 : ∀ β i, η β i ∈ F₀ := fun β i => h_true_side_subset _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have h_inv_wronskian : ∀ β, (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β))⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_true_side_subset _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))).2.1
  have h_inv_in_f : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_true_side_subset _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))).2.1
  have h_inv_in_f0 : ∀ β, (dual_deriv_bound β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (h_true_side_subset _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))).2.1
  have poly_eval_inv_in_f0 : (poly_eval_via_split_hom c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (h_true_side_subset _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).2.1
  have h_mem_f0_2 : a₀ ∈ F₀ :=
    h_true_side_subset _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h_mem_f0 : h_cond_p0_prime ∈ F₀ := h_true_side_subset _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have h_coeff_val_bound : card B' ≤ G^[3] g := by
    have h1 : X.s + 1 ≤ G^[1] g := le_four_iterate_plus_four_implies_iterate_succ hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h2 : card B ≤ G^[1] g := le_four_iterate_plus_four_implies_iterate_succ hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h3 : (X.s + 1) * card B ≤ G^[2] g := product_le_iterate_G_succ hG h1 h2
    exact hcard.trans (le_four_iterate_plus_four_implies_iterate_succ hG (k := 2) (b := g) (by omega))
  have h_exists_prop : true_side_finset.card ≤ G^[5] g := by
    have h_unit_valuation : X.s ≤ G^[3] g := hsg.trans (lv 0 3 (by norm_num))
    have h4 : card B' * X.s ≤ G^[4] g := product_le_iterate_G_succ hG h_coeff_val_bound h_unit_valuation
    have im_lower_bound_relaxation := lv 3 4 (by norm_num)
    have hc : true_side_finset.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_three))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      exact Finset.card_image_le.trans (by simp)
    exact hc.trans (le_four_iterate_plus_four_implies_iterate_succ hG (k := 4) (b := g) (by omega))
  have h_n_ne_zero : F₀.card ≤ G^[6] g := by
    have : F₀.card ≤ true_side_finset.card + true_side_finset.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact this.trans (le_four_iterate_plus_four_implies_iterate_succ hG (k := 5) (b := g) (by omega))
  have hrep : ∀ f : {x // x ∈ F₀}, ∃ (q : MvPolynomial (γ ⊕ Fin X.s) ℤ)
      (a : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), main_estimates_and_descent (G^[6] g) q ∧ bounded_univariate_poly_of_mv (G^[6] g) a ∧
        ring_hom_from_pq c X.T q ≠ 0 ∧ ring_hom_from_pq c X.T q * f.1 = poly_eval_via_split_hom c X.T ϑ a :=
    fun f => hgen (G^[5] g) (lv 0 5 (by norm_num)) f.1 (hF₀ f.1 f.2).2.2
  choose q num hqb h_num_bound hq hnum using hrep
  have poly_eval_mul_c : ∀ p r, poly_eval_via_split_hom c X.T ϑ (p * Polynomial.C r) = poly_eval_via_split_hom c X.T ϑ p * ring_hom_from_pq c X.T r := fun p r => by
    simp only [poly_eval_via_split_hom, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have three_n_le_gn : F₀.card * G^[6] g ≤ G^[7] g := product_le_iterate_G_succ hG h_n_ne_zero le_rfl
  obtain ⟨dl, val_bound_shift, h_is_unit, eval_nonzero⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, main_estimates_and_descent (G^[7] g) dl ∧
      ring_hom_from_pq c X.T dl ≠ 0 ∧ ∀ f : {x // x ∈ F₀}, ∃ p, bounded_univariate_poly_of_mv (G^[8] g) p ∧
        ring_hom_from_pq c X.T dl * f.1 = poly_eval_via_split_hom c X.T ϑ p := by
    refine ⟨∏ f' : {x // x ∈ F₀}, q f', ?_, ?_,
      fun f => ⟨num f * Polynomial.C (∏ f' ∈ Finset.univ.erase f, q f'), ?_, ?_⟩⟩
    · refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (g_tightness_prod Finset.univ q fun i _ => hqb i)
      simpa using three_n_le_gn
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun f' _ => hq f'
    · have he : (Finset.univ.erase f).card * G^[6] g ≤ G^[7] g :=
        (Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (by simp))).trans three_n_le_gn
      have h_iterate_growth := lv 6 7 (by norm_num)
      have z_sub_x_ne_zero : G^[6] g + (Finset.univ.erase f).card * G^[6] g ≤ G^[8] g :=
        le_four_iterate_plus_four_implies_iterate_succ hG (k := 7) (b := g) (by omega)
      refine ⟨(Polynomial.natDegree_mul_C_le _ _).trans ((h_num_bound f).1.trans (h_iterate_growth.trans (lv 7 8 (by norm_num)))),
        fun k => ?_⟩
      rw [Polynomial.coeff_mul_C]
      exact integrality_degree_monotone_polynomial_homogenization_lift z_sub_x_ne_zero (product_degree_bound_homogenization_degree_bounds_2 ((h_num_bound f).2 k) (g_tightness_prod _ _ fun i _ => hqb i))
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), poly_eval_mul_c, ← hnum, map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {ring_hom_from_pq c X.T dl, (ring_hom_from_pq c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = ring_hom_from_pq c X.T dl ∨ x = (ring_hom_from_pq c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, f_contains_f0, h_finset, h_finset_cover, hF0, h_cont_inv, hFc⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (ring_hom_from_pq c X.T dl)⁻¹ ∈ F ∧ (∀ x ∈ F, x ∈ F₀ ∨ x = ring_hom_from_pq c X.T dl ∨ x = (ring_hom_from_pq c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {ring_hom_from_pq c X.T dl, (ring_hom_from_pq c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_,
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact (hF₀ x h).1
      · exact h_is_unit
      · exact inv_ne_zero h_is_unit
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have h_product_one_valuation := lv 7 8 (by norm_num)
  have slope_eq_lambda : ∀ f : {x // x ∈ F}, ∃ p, bounded_univariate_poly_of_mv (G^[8] g) p ∧ ring_hom_from_pq c X.T dl * f.1 = poly_eval_via_split_hom c X.T ϑ p := by
    intro f
    rcases h_finset_cover f.1 f.2 with h | h | h
    · exact eval_nonzero ⟨f.1, h⟩
    · refine ⟨Polynomial.C (dl * dl), ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_C]
        split_ifs
        · exact integrality_degree_monotone_polynomial_homogenization_lift (le_four_iterate_plus_four_implies_iterate_succ hG (k := 7) (b := g) (by omega)) (product_degree_bound_homogenization_degree_bounds_2 val_bound_shift val_bound_shift)
        · exact content_zero_bounded _
      · rw [h]
        show _ = Polynomial.eval₂ (ring_hom_from_pq c X.T) ϑ (Polynomial.C (dl * dl))
        rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ⟨by simp, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_one]
        split_ifs
        · exact pred_holds_for_one _
        · exact content_zero_bounded _
      · rw [h, mul_inv_cancel₀ h_is_unit]
        simp only [poly_eval_via_split_hom, Polynomial.eval₂_one]
  choose el h_el_prop slope_eq_lambda using slope_eq_lambda
  have bounded_dependence_eval : bounded_dependence_with_constant (G^[8] g) y (ring_hom_from_pq c X.T dl) := by
    rw [eval_hom_eq_aeval]
    refine aeval_preserves_valuation_bound_growth_bound_polynomial f_is_additive E _ (fun l => ?_) val_bound_shift
    rcases l with j | i
    · exact T_lower_bound_via_x (j := 7) (hS.size.1 j)
    · exact T_lower_bound_via_x (j := 7) (hS.size.2.2 i)
  have h_bounded_dependence_8 : bounded_dependence_with_constant (G^[9] g) y (ring_hom_from_pq c X.T dl)⁻¹ := (f_is_additive.1 E _ _ _ bounded_dependence_eval bounded_dependence_eval).2.2.2.1
  have h_det_norm_lower_bound : G^[9] g ≤ G' g := (lv 9 99 (by norm_num)).trans (hL.2 g)
  have hFs : ∀ x ∈ F, bounded_dependence_with_constant (G' g) y x := by
    intro x hx
    refine approximation_monotone_in_degree_approximation_ring_operations h_det_norm_lower_bound ?_
    rcases h_finset_cover x hx with h | rfl | rfl
    · exact up (by norm_num) (hF₀ x h).2.2
    · exact up (by norm_num) bounded_dependence_eval
    · exact h_bounded_dependence_8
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
  have hmb : system_size_bound (G' g) 𝓜 := by
    have one_le_pow_eighteen := lv 1 8 (by norm_num)
    have h_iterate_mono := lv 8 9 (by norm_num)
    refine ⟨?_, integrality_degree_monotone_polynomial_homogenization_lift (h_product_one_valuation.trans (h_iterate_mono.trans h_det_norm_lower_bound)) val_bound_shift,
      poly_height_le_mono ((show G g ≤ G^[8] g from one_le_pow_eighteen).trans (h_iterate_mono.trans h_det_norm_lower_bound)) h_bound_60,
      fun f => poly_height_le_mono (h_iterate_mono.trans h_det_norm_lower_bound) (h_el_prop f),
      fun β => integrality_degree_monotone_polynomial_homogenization_lift ((show G g ≤ G^[8] g from one_le_pow_eighteen).trans (h_iterate_mono.trans h_det_norm_lower_bound)) (hPb β)⟩
    have hΦ : Fintype.card {x // x ∈ F} = F.card := Fintype.card_coe F
    have h_lv_zero_six := lv 0 6 (by norm_num)
    have h_radical_pos := lv 3 6 (by norm_num)
    have h7 : X.s + card γ + F.card + card B' ≤ G^[7] g := le_four_iterate_plus_four_implies_iterate_succ hG (k := 6) (b := g) (by
      simp only [Function.iterate_zero_apply] at h_lv_zero_six
      omega)
    show X.s + card γ + Fintype.card {x // x ∈ F} + card B' ≤ G' g
    rw [hΦ]
    exact h7.trans ((lv 7 9 (by norm_num)).trans h_det_norm_lower_bound)
  let e : {x // x ∈ F} := ⟨_, f_contains_f0 _ poly_eval_inv_in_f0⟩
  have fiber_product_construction : valuation_extension_condition_polynomial_eliminability 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun bounded_integral_power_and_root i, ?_, ?_⟩
    · show (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [bounded_integral_power_and_root]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, field_inverse_identity (hη β).1 (hη (par β)).1 (h_du_ne_zero β) (h_choose_fifth β) h3⟩
      · show (du β)⁻¹ * ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_du_ne_zero β)
      · show (dual_deriv_bound β)⁻¹ * ring_hom_from_pq c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_choose_fifth β)
  have h_card_bound_11 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hS.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {x // x ∈ F} → S),
      ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (ideal_of_evaluation_map c) c' → IsUnit (ring_hom_from_pq c' T' 𝓜.dl) → poly_eval_via_split_hom c' T' Θ 𝓜.W = 0 →
      (∀ f, ring_hom_from_pq c' T' 𝓜.dl * v' f = poly_eval_via_split_hom c' T' Θ (𝓜.el f)) →
      ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (ideal_of_evaluation_map (combine_evaluation_data c X.T ϑ Subtype.val)) (combine_evaluation_data c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' h_int_structure exists_orthogonal_nilpotent_element hW slope_eq_lambda (free X.K X.κ γ (Fin X.s) c X.T h_card_bound_11 X.basis.1 S c' T' hc') hunit hΘ hv'
  let property_B_monotone_in_R : {x // x ∈ F} := ⟨a₀, f_contains_f0 _ h_mem_f0_2⟩
  let sa' : {x // x ∈ F} := ⟨h_cond_p0_prime, f_contains_f0 _ h_mem_f0⟩
  let eval_sum_poly : {x // x ∈ F} := ⟨(ring_hom_from_pq c X.T dl)⁻¹, h_finset⟩
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, hmb,
    approximation_monotone_in_degree_approximation_ring_operations ((lv 1 9 (by norm_num)).trans h_det_norm_lower_bound) delta_kernel_prop, fun f => hFs f.1 f.2, ?_, ?_, h_is_unit, hW, slope_eq_lambda, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS' := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') fiber_product_construction
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS'.1, hS'.1⟩, rfl⟩, hS'.2⟩
  · refine ⟨property_B_monotone_in_R, sa', eval_sum_poly, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_t_mem_invariant := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_t_mem_invariant (MvPolynomial.X (Sum.inr (some property_B_monotone_in_R)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [ideal_of_evaluation_map, RingHom.mem_ker, map_sub, aeval_X, combine_evaluation_data, Sum.elim_inr, Option.elim_some,
          Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := h_t_mem_invariant (MvPolynomial.X (Sum.inr (some eval_sum_poly)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [ideal_of_evaluation_map, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, combine_evaluation_data,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← eval_hom_eq_aeval]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_is_unit))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, combine_evaluation_data, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← eval_hom_eq_aeval] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_t_mem_invariant fiber_product_construction).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := tree_last_prop β
    exact ⟨β', π, h⟩

end bounded_height_framework.V.algebraic_independence_bounding.Field
