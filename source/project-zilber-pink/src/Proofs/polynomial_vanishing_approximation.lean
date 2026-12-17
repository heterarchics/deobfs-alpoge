import Proofs.bounded_complex_properties
import Proofs.fast_growing_bounds_algebraic_2
import Proofs.polynomial_field_subring

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex
open MvPolynomial Finsupp
variable {σ τ K : Type} [CommRing K] {b c R : ℕ} {ζ : ℂ}

theorem elem_pred_monotone {z : K} (h : vanishing_ideal_cone_geometry b z) (l : b ≤ c) : vanishing_ideal_cone_geometry c z :=
  let ⟨P, p, q, r, s⟩ := h; ⟨P, p, q.trans l, fun i => (r i).trans (Nat.cast_le.2 l), s⟩
theorem integer_is {n : ℤ} {z : K} (l : 1 ≤ b) (h : |n| ≤ 1) (e : z = n) : vanishing_ideal_cone_geometry b z := by
  refine ⟨Polynomial.X - Polynomial.C n, Polynomial.X_sub_C_ne_zero n, by rwa [Polynomial.natDegree_X_sub_C],
    fun i => le_trans ?_ (Nat.one_le_cast.2 l), by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, e, eq_intCast, sub_self]⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with p q q
  · omega
  · norm_num
  · rwa [zero_sub, abs_neg]
  · norm_num
theorem mv_poly_pred_monotone {P : MvPolynomial σ K} (h : analytic_path_structure b P) (l : b ≤ c) : analytic_path_structure c P := ⟨h.1.trans l, fun m => elem_pred_monotone (h.2 m) l⟩
theorem rename_preserves_coeff_bound {P : MvPolynomial σ K} {f : σ → τ} (l : 1 ≤ b) (i : Function.Injective f) (h : analytic_path_structure b P) : analytic_path_structure b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases k : ∃ u, mapDomain f u = m
    · obtain ⟨u, rfl⟩ := k
      rw [coeff_rename_mapDomain f i]
      exact h.2 u
    · exact integer_is (n := 0) l zero_le_one ((coeff_rename_eq_zero f P m fun u e => (k ⟨u, e⟩).elim).trans Int.cast_zero.symm)⟩
theorem variable_satisfies (l : 1 ≤ b) (i : σ) : analytic_path_structure b (X i : MvPolynomial σ K) := ⟨(isHomogeneous_X K i).totalDegree_le.trans l, fun m => by
  classical
  rw [X, coeff_monomial]
  split_ifs
  exacts [integer_is (n := 1) l le_rfl Int.cast_one.symm, integer_is (n := 0) l zero_le_one Int.cast_zero.symm]⟩
theorem product_difference_satisfies (l : 2 ≤ b) (i j i' j' : σ) : analytic_path_structure b (X i * X j - X i' * X j' : MvPolynomial σ K) :=
  ⟨(((isHomogeneous_X K i).mul (isHomogeneous_X K j)).sub ((isHomogeneous_X K i').mul (isHomogeneous_X K j'))).totalDegree_le.trans l,
    fun m => by
    classical
    have l := one_le_two.trans l
    simp only [X, monomial_mul, coeff_sub, coeff_monomial, mul_one]
    split_ifs
    exacts [integer_is (n := 0) l zero_le_one (by simp), integer_is (n := 1) l le_rfl (by simp), integer_is (n := -1) l le_rfl (by simp),
      integer_is (n := 0) l zero_le_one (by simp)]⟩
theorem sum_monomials_polynomial_vanishing_integer_approximation {s : Finset τ} {f : τ → σ →₀ ℕ} {a : τ → ℤ} (i : Function.Injective f) (h : ∀ t ∈ s, ((f t).sum fun _ e => e) ≤ R)
    (h' : ∀ t, |a t| ≤ R) : spectral_gap_data R (∑ t ∈ s, monomial (f t) (a t)) := by
  classical
  refine ⟨totalDegree_finsetSum_le fun t u => (totalDegree_monomial_le _ _).trans (h t u), fun m => ?_⟩
  simp only [coeff_sum, coeff_monomial]
  by_cases k : ∃ t, f t = m
  · obtain ⟨t, rfl⟩ := k
    simp only [i.eq_iff, Finset.sum_ite_eq']
    split_ifs
    exacts [h' t, Nat.cast_nonneg R]
  · rw [Finset.sum_eq_zero fun t _ => if_neg fun e => k ⟨t, e⟩]
    exact Nat.cast_nonneg R
theorem frame_e_is_root_of_cubic (a : vanishing_ideal_cone_geometry R ζ) : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ spectral_gap_data R P ∧ aeval (fun _ => ζ) P = 0 := by
  obtain ⟨p, p0, d, s, e⟩ := a
  refine ⟨p.toMvPolynomial (), fun z => p0 (Polynomial.toMvPolynomial_injective () (z.trans (map_zero _).symm)), ?_,
    (aeval_toMvPolynomial _ _ _).trans e⟩
  rw [show p.toMvPolynomial () = ∑ i ∈ Finset.range (p.natDegree + 1), monomial (single () i) (p.coeff i) from
    (Polynomial.aeval_eq_sum_range _).trans (Finset.sum_congr rfl fun i _ => by
      rw [X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one])]
  exact sum_monomials_polynomial_vanishing_integer_approximation (single_injective ()) (fun i u => (sum_single_index rfl).le.trans ((Finset.mem_range_succ_iff.1 u).trans d)) s
theorem span_element_scaling (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) {x : ℚ} (h : vanishing_ideal_cone_geometry c x) : ∃ w : ℤ, |w| ≤ (c.factorial * c : ℕ) ∧ (w : ℂ) = c.factorial * x := by
  obtain ⟨P, p, q, r, s⟩ := h
  obtain ⟨u, v⟩ := (bounded_complex_number_property_holds_root_norm_and_integrality c x ⟨P, p, q, r, (Polynomial.aeval_algebraMap_apply ℂ x P).trans (by rw [s, map_zero])⟩).2.2.2.2.2.2 x rfl
  obtain ⟨d, e⟩ := Nat.dvd_factorial x.pos u
  refine ⟨d * x.num, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (e ▸ Nat.le_mul_of_pos_left d x.pos)) v (abs_nonneg _) (Nat.cast_nonneg _)
  · have : (x.num : ℂ) = x.den * x := by exact_mod_cast (Rat.den_mul_eq_num x).symm
    rw [e, Int.cast_mul, this]
    push_cast
    ring
theorem fin_n_vector (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (q : ∀ z : ℂ, vanishing_ideal_cone_geometry b z → ∃ q : Polynomial ℚ, q.natDegree ≤ c ∧ (∀ i, vanishing_ideal_cone_geometry c (q.coeff i)) ∧ Polynomial.aeval ζ q = z)
    (l : c + b ≤ R) (l' : c.factorial * c ≤ R) {G : MvPolynomial σ ℂ} (h : analytic_path_structure b G) :
    ∃ H : MvPolynomial (Option σ) ℤ, spectral_gap_data R H ∧ ∀ x, aeval (fun o => o.elim ζ x) H = 0 ↔ eval x G = 0 := by
  choose Q q_bracket_bound pm_identity ev_negation_identity using fun m => q _ (h.2 m)
  choose w w_of_EE_identity w_of_WEx_identity using fun t : (σ →₀ ℕ) × ℕ => span_element_scaling bounded_complex_number_property_holds_root_norm_and_integrality (pm_identity t.1 t.2)
  refine ⟨∑ t ∈ G.support ×ˢ Finset.range (c + 1), monomial (single none t.2 + mapDomain some t.1) (w t),
    sum_monomials_polynomial_vanishing_integer_approximation (fun t t' e => ?_) (fun t u => ?_) fun t => (w_of_EE_identity t).trans (Nat.cast_le.2 l'), fun x => ?_⟩
  · have n : ∀ m : σ →₀ ℕ, mapDomain some m none = 0 := fun m => mapDomain_notin_range _ _ (by simp)
    have e2 : t.2 = t'.2 := by simpa [n] using DFunLike.congr_fun e none
    simp only [e2, add_right_inj] at e
    exact Prod.ext (mapDomain_injective (Option.some_injective σ) e) e2
  · rw [sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl, sum_mapDomain_index_inj (Option.some_injective σ)]
    exact (add_le_add (Finset.mem_range_succ_iff.1 (Finset.mem_product.1 u).2)
      ((le_totalDegree (Finset.mem_product.1 u).1).trans h.1)).trans l
  refine Iff.trans (Eq.congr_left ?_) (mul_eq_zero_iff_left (Nat.cast_ne_zero.2 c.factorial_ne_zero))
  rw [map_sum, Finset.sum_product, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← ev_negation_identity m, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (q_bracket_bound m)), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), prod_single_index (by exact pow_zero _),
    prod_mapDomain_index_inj (Option.some_injective σ), eq_intCast, w_of_WEx_identity, Rat.smul_def, mul_assoc, mul_assoc]
  rfl
theorem eval_smul_zero_forall {P : MvPolynomial σ ℂ} {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0) (s : ℂ) : eval (s • x) P = 0 :=
  (congrArg _ (sum_homogeneousComponent P).symm).trans ((map_sum _ _ _).trans (Finset.sum_eq_zero fun n l =>
    (theta_series_lie_algebra.hom_preserves_smul (homogeneousComponent_isHomogeneous n P) s x).trans
      (mul_eq_zero_of_right _ ((row_update_single P x).1 h n (Finset.mem_range_succ_iff.1 l)))))
end fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex
