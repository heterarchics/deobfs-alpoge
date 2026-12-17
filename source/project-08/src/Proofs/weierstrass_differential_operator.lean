module
public import Proofs.mod_p_galois_torsion

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open MvPolynomial Filter Topology

namespace weierstrass_differential_operator_2

noncomputable def sum_natAbs_coeffs {σ : Type*} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

variable {σ : Type*}

theorem coeff_sum_eq_on_support_subset {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    sum_natAbs_coeffs P = ∑ m ∈ s, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem mvpoly_coeff_sum_triangle (P Q : MvPolynomial σ ℤ) : sum_natAbs_coeffs (P + Q) ≤ sum_natAbs_coeffs P + sum_natAbs_coeffs Q := by
  classical
  rw [coeff_sum_eq_on_support_subset (s := P.support ∪ Q.support) support_add,
    coeff_sum_eq_on_support_subset (s := P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_eq_on_support_subset (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem height_finset_sum_le_iterated_pderiv_height {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_natAbs_coeffs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_natAbs_coeffs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_natAbs_coeffs]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvpoly_coeff_sum_triangle _ _).trans (Nat.add_le_add_left ih _)

theorem nat_abs_of_monomial (m : σ →₀ ℕ) (c : ℤ) : sum_natAbs_coeffs (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, sum_natAbs_coeffs]
  · simp [sum_natAbs_coeffs, support_monomial, hc]

theorem sum_finsupp_fin3 (m : Fin 3 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 + m 2 := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_three]

noncomputable def weierstrass_differential_operator (P : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  pderiv 0 P * X 1 + pderiv 1 P * (6 * X 0 ^ 2 - X 2)

theorem operator_on_monomial_weierstrass_differential_operator (m : Fin 3 →₀ ℕ) (c : ℤ) :
    weierstrass_differential_operator (monomial m c) =
      monomial (m - Finsupp.single 0 1 + Finsupp.single 1 1) (c * m 0) +
      (monomial (m - Finsupp.single 1 1 + Finsupp.single 0 2) (6 * (c * m 1)) +
      monomial (m - Finsupp.single 1 1 + Finsupp.single 2 1) (-(c * m 1))) := by
  have reduction_coordinate_height_dichotomy : (6 * X 0 ^ 2 - X 2 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.single 0 2) 6 + monomial (Finsupp.single 2 1) (-1) := by
    rw [X_pow_eq_monomial, X, sub_eq_add_neg, ← map_neg, show (6 : MvPolynomial (Fin 3) ℤ) = C 6 from rfl,
      C_mul_monomial, mul_one]
  rw [weierstrass_differential_operator, pderiv_monomial, pderiv_monomial, reduction_coordinate_height_dichotomy, X, mul_add, monomial_mul_monomial, monomial_mul_monomial,
    monomial_mul_monomial]
  rw [mul_one, mul_neg_one, mul_comm _ (6 : ℤ)]

theorem operator_additive_weierstrass_differential_operator {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) ℤ) :
    weierstrass_differential_operator (∑ i ∈ s, f i) = ∑ i ∈ s, weierstrass_differential_operator (f i) := by
  simp only [weierstrass_differential_operator, map_sum, Finset.sum_mul, Finset.sum_add_distrib]

theorem monomial_shifted_degree_bound (m : Fin 3 →₀ ℕ) (i j : Fin 3) (e : ℕ) (a : ℤ) :
    (monomial (m - Finsupp.single i 1 + Finsupp.single j e) (a * m i)).totalDegree ≤
      m 0 + m 1 + m 2 + e - 1 := by
  by_cases hi : m i = 0
  · simp [hi]
  · refine (totalDegree_monomial_le _ _).trans ?_
    refine (le_of_eq (sum_finsupp_fin3 _)).trans ?_
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega

theorem operator_degree_bound (P : MvPolynomial (Fin 3) ℤ) :
    (weierstrass_differential_operator P).totalDegree ≤ P.totalDegree + 1 := by
  conv_lhs => rw [P.as_sum, operator_additive_weierstrass_differential_operator]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  have hm' := le_totalDegree hm
  rw [sum_finsupp_fin3] at hm'
  rw [operator_on_monomial_weierstrass_differential_operator]
  have reduction_coordinate_height_dichotomy : 6 * (P.coeff m * m 1) = (6 * P.coeff m) * m 1 := by ring
  have hn : -(P.coeff m * m 1) = (-P.coeff m) * m 1 := by ring
  rw [reduction_coordinate_height_dichotomy, hn]
  refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_add _ _).trans (max_le ?_ ?_))) <;>
    refine (monomial_shifted_degree_bound _ _ _ _ _).trans ?_ <;> omega

theorem operator_coefficient_bound (P : MvPolynomial (Fin 3) ℤ) :
    sum_natAbs_coeffs (weierstrass_differential_operator P) ≤ 7 * P.totalDegree * sum_natAbs_coeffs P := by
  conv_lhs => rw [P.as_sum, operator_additive_weierstrass_differential_operator]
  refine (height_finset_sum_le_iterated_pderiv_height _ _).trans ?_
  rw [sum_natAbs_coeffs, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' := le_totalDegree hm
  rw [sum_finsupp_fin3] at hm'
  rw [operator_on_monomial_weierstrass_differential_operator]
  refine (mvpoly_coeff_sum_triangle _ _).trans ((Nat.add_le_add_left (mvpoly_coeff_sum_triangle _ _) _).trans ?_)
  simp only [nat_abs_of_monomial, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  norm_num
  nlinarith [Nat.zero_le (P.coeff m).natAbs]

noncomputable def iterated_operator_x0 (k : ℕ) : MvPolynomial (Fin 3) ℤ := weierstrass_differential_operator^[k] (X 0)

theorem iterated_operator_bounds (k : ℕ) :
    (iterated_operator_x0 k).totalDegree ≤ k + 1 ∧ sum_natAbs_coeffs (iterated_operator_x0 k) ≤ 7 ^ k * k.factorial := by
  induction k with
  | zero => simp [iterated_operator_x0, sum_natAbs_coeffs, support_X]
  | succ k ih =>
    rw [iterated_operator_x0, Function.iterate_succ_apply', ← iterated_operator_x0]
    refine ⟨(operator_degree_bound _).trans (by omega), (operator_coefficient_bound _).trans ?_⟩
    rw [Nat.factorial_succ, pow_succ]
    calc 7 * (iterated_operator_x0 k).totalDegree * sum_natAbs_coeffs (iterated_operator_x0 k) ≤ 7 * (k + 1) * (7 ^ k * k.factorial) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = 7 ^ k * 7 * ((k + 1) * k.factorial) := by ring

open PeriodPair in
theorem deriv_weierstrass_nonvanishing (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    ¬ (Λ.derivWeierstrassP =ᶠ[𝓝 z] 0) := by
  intro h
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hconn : IsPreconnected (Λ.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (Set.countable_coe_iff.mp (countable_of_Lindelof_of_discrete (X := Λ.lattice)))).isPreconnected
  have house_zero_eq_zero_house_function_and_theta_polynomials : Set.EqOn Λ.derivWeierstrassP 0 (Λ.lattice : Set ℂ)ᶜ :=
    Λ.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz h
  have hconst : Set.EqOn Λ.weierstrassP (fun _ => Λ.weierstrassP z) (Λ.lattice : Set ℂ)ᶜ := by
    refine hopen.eqOn_of_deriv_eq hconn Λ.analyticOnNhd_weierstrassP.differentiableOn
      (differentiableOn_const _) (fun w hw => ?_) hz rfl
    simpa [deriv_weierstrassP] using house_zero_eq_zero_house_function_and_theta_polynomials hw
  have box_extension_bound : Λ.weierstrassP =ᶠ[𝓝[≠] 0] fun _ => Λ.weierstrassP z := by
    filter_upwards [nhdsWithin_le_nhds (Λ.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    exact hconst fun hl => hw ⟨hl, hw0⟩
  have add_order_eq_n := Λ.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr box_extension_bound, meromorphicOrderAt_const] at add_order_eq_n
  split_ifs at add_order_eq_n
  · exact WithTop.top_ne_coe (a := (-2 : ℤ)) add_order_eq_n
  · simp at add_order_eq_n

open PeriodPair in
theorem deriv_weierstrass_formula (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    HasDerivAt Λ.derivWeierstrassP (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) z := by
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have H_product_rule : ∀ w ∉ Λ.lattice, Λ.derivWeierstrassP w *
      (deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)) = 0 := by
    intro w hw
    have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP w) w := by
      simpa using ((Λ.analyticOnNhd_weierstrassP w hw).differentiableAt).hasDerivAt
    have hQ := ((Λ.analyticOnNhd_derivWeierstrassP w hw).differentiableAt).hasDerivAt
    have hL := hQ.pow 2
    have hR := ((hP.pow 3).const_mul 4).sub (hP.const_mul Λ.g₂) |>.sub_const Λ.g₃
    have hE : (fun v => Λ.derivWeierstrassP v ^ 2) =ᶠ[𝓝 w]
        fun v => 4 * Λ.weierstrassP v ^ 3 - Λ.g₂ * Λ.weierstrassP v - Λ.g₃ := by
      filter_upwards [hopen.mem_nhds hw] with v boolean_component_weight using Λ.derivWeierstrassP_sq v boolean_component_weight
    have := hL.unique (hR.congr_of_eventuallyEq hE)
    push_cast at this
    linear_combination this / 2
  have h1 := Λ.analyticOnNhd_weierstrassP z hz
  have h2 := (Λ.analyticOnNhd_derivWeierstrassP z hz).deriv
  have hA : AnalyticAt ℂ (fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)) z := by
    fun_prop
  have complex_sign_to_zmod2 : deriv Λ.derivWeierstrassP z = 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    rcases (Λ.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h (deriv_weierstrass_nonvanishing Λ hz)
    · have hlim : Tendsto (fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2))
          (𝓝[≠] z) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h, nhdsWithin_le_nhds (hopen.mem_nhds hz)] with w hw hw'
        exact ((mul_eq_zero.mp (H_product_rule w hw')).resolve_left hw).symm
      exact sub_eq_zero.mp (tendsto_nhds_unique (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim)
  exact complex_sign_to_zmod2 ▸ ((Λ.analyticOnNhd_derivWeierstrassP z hz).differentiableAt).hasDerivAt

noncomputable def weierstrass_triple (Λ : PeriodPair) (z : ℂ) : Fin 3 → ℂ :=
  ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2]

theorem aeval_chain_rule (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) (P : MvPolynomial (Fin 3) ℤ) :
    HasDerivAt (fun w => aeval (weierstrass_triple Λ w) P) (aeval (weierstrass_triple Λ z) (weierstrass_differential_operator P)) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [weierstrass_differential_operator] using hasDerivAt_const z (algebraMap ℤ ℂ a)
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp only [weierstrass_differential_operator, map_add, add_mul]
    ring
  | mul_X p i hp =>
    have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP z) z := by
      simpa using ((Λ.analyticOnNhd_weierstrassP z hz).differentiableAt).hasDerivAt
    fin_cases i
    · convert hp.mul hP using 1
      · funext w; simp [weierstrass_triple]
      · simp [weierstrass_differential_operator, weierstrass_triple, pderiv_X]; ring
    · convert hp.mul (deriv_weierstrass_formula Λ hz) using 1
      · funext w; simp [weierstrass_triple]
      · simp [weierstrass_differential_operator, weierstrass_triple, pderiv_X]; ring
    · convert hp.mul (hasDerivAt_const z (Λ.g₂ / 2)) using 1
      · funext w; simp [weierstrass_triple]
      · simp [weierstrass_differential_operator, weierstrass_triple, pderiv_X]; ring

theorem iterated_deriv_weierstrass_formula (Λ : PeriodPair) (k : ℕ) {z : ℂ} (hz : z ∉ Λ.lattice) :
    iteratedDeriv k Λ.weierstrassP z = aeval (weierstrass_triple Λ z) (iterated_operator_x0 k) := by
  induction k generalizing z with
  | zero => simp [iterated_operator_x0, weierstrass_triple]
  | succ k ih =>
    have hE : iteratedDeriv k Λ.weierstrassP =ᶠ[𝓝 z] fun w => aeval (weierstrass_triple Λ w) (iterated_operator_x0 k) := by
      filter_upwards [Λ.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ, hE.deriv_eq, (aeval_chain_rule Λ hz _).deriv]
    simp only [iterated_operator_x0, Function.iterate_succ_apply']

end weierstrass_differential_operator_2

theorem main_theorem_main_result_and_hypothesis_chain_2 : weierstrass_differential_operator_2 := fun k =>
  ⟨weierstrass_differential_operator_2.iterated_operator_x0 k, (weierstrass_differential_operator_2.iterated_operator_bounds k).1,
    (weierstrass_differential_operator_2.iterated_operator_bounds k).2, fun Λ _ hz => weierstrass_differential_operator_2.iterated_deriv_weierstrass_formula Λ k hz⟩

end valuation_height_bounds_4.main_result_and_hypothesis_chain
