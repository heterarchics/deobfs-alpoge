import Proofs.iterated_exp_monotonicity

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.lift_growth_iteration
open iterated_exp_monotonicity

variable {R : Type} [CommRing R] {g : ℕ}

private theorem ring_seminorm_nat_le (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : R) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : R) + 1) ≤ ν (k : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem nat_le_two_pow_algebraic_independence_bounding (s : ℕ) : s ≤ 2 ^ s := Nat.lt_two_pow_self.le

private theorem cx_bounded_by_ex {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_ex_compose (k m s : ℕ) : ex^[k] (ex^[m] s) = ex^[m + k] s := by
  rw [← Function.iterate_add_apply, Nat.add_comm]

private theorem fin2_finsupp_sum (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private theorem mv_poly_X_total_degree_diophantine_approximation_degree_bounds (i : Fin 2) (k : ℕ) : (X i ^ k : MvPolynomial (Fin 2) R).totalDegree ≤ k := by
  rw [X_pow_eq_monomial]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem support_degree_constraint_bounds_total_degree {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial (Fin 2) R}
    (hF : support_degree_constraint_integral_covering_and_lifting a b F) : F.totalDegree ≤ b := by
  have hG : (F - X 1 ^ a + X 0 ^ b).totalDegree ≤ b := by
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun m hm => ?_
    have hw := hF m hm
    rw [fin2_finsupp_sum]
    by_contra hc
    have h1 : b * a ≤ (m 0 + m 1) * a := Nat.mul_le_mul_right a (not_le.mp hc).le
    have h2 : m 1 * a ≤ m 1 * b := Nat.mul_le_mul_left (m 1) hab
    nlinarith
  have hF' : F = (F - X 1 ^ a + X 0 ^ b) + X 1 ^ a - X 0 ^ b := by ring
  rw [hF']
  exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le hG ((mv_poly_X_total_degree_diophantine_approximation_degree_bounds 1 a).trans hab))) (mv_poly_X_total_degree_diophantine_approximation_degree_bounds 0 b))

private theorem pderiv_total_degree_le_sub_one (F : MvPolynomial (Fin 2) R) : (pderiv 1 F).totalDegree ≤ F.totalDegree := by
  conv_lhs => unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hm' : m + Finsupp.single 1 1 ∈ F.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    intro h
    rw [h, zero_mul] at hm
    exact hm rfl
  have := le_totalDegree hm'
  rw [fin2_finsupp_sum] at this ⊢
  simp only [Finsupp.add_apply, Finsupp.single_apply] at this
  simp at this
  omega

private theorem pderiv_coeff_seminorm_bound (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {F : MvPolynomial (Fin 2) R} {E : ℕ}
    (total_coeff_degree : F.totalDegree ≤ 2 ^ E) (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ E) (m : Fin 2 →₀ ℕ) :
    ν ((pderiv 1 F).coeff m) ≤ 2 ^ (2 * E) := by
  rw [coeff_pderiv]
  by_cases h0 : F.coeff (m + Finsupp.single 1 1) = 0
  · rw [h0, zero_mul, map_zero]
    positivity
  · have hm' : m + Finsupp.single 1 1 ∈ F.support := mem_support_iff.2 h0
    have hdm := le_totalDegree hm'
    rw [fin2_finsupp_sum] at hdm
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hdm
    simp at hdm
    have hk : m 1 + 1 ≤ 2 ^ E := by omega
    have hn : ν ((m 1 : R) + 1) ≤ 2 ^ E := by
      have := ring_seminorm_nat_le ν hν (m 1 + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hk)
    calc ν (F.coeff (m + Finsupp.single 1 1) * ((m 1 : R) + 1))
        ≤ ν (F.coeff (m + Finsupp.single 1 1)) * ν ((m 1 : R) + 1) := map_mul_le_mul ν _ _
      _ ≤ 2 ^ E * 2 ^ E := mul_le_mul (hc _) hn (by positivity) (by positivity)
      _ = 2 ^ (2 * E) := by rw [← pow_add, two_mul]

private theorem seminorm_bound_monotone (f_is_additive : seminorm_closure_properties) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : bounded_by_m ν s y)
    (hs : s ≤ s') : bounded_by_m ν s' y :=
  ((f_is_additive R ν hν).2.1 s y h).1 s' hs

private theorem approx_add_diophantine_approximation_degree_bounds (f_is_additive : seminorm_closure_properties) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} (hs : 1 ≤ s) {y z : R⸨X⸩}
    (hy : bounded_by_m ν s y) (hz : bounded_by_m ν s z) : bounded_by_m ν (2 * s) (y + z) := by
  have h := (f_is_additive R ν hν).2.2.1 (Fin 2) Finset.univ ![y, z] s
    (by simpa using (Nat.pow_le_pow_right (by norm_num) hs : 2 ^ 1 ≤ 2 ^ s))
    (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h

private theorem approx_combination (f_is_additive : seminorm_closure_properties) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {C : step_function_structure_matrix_step_filtration_foundations R g} {a s : ℕ} (hs : 1 ≤ s)
    (map_6 : a ≤ s) (b : Fin a → ℕ) (hb : ∀ h, b h ≤ s) (hf : ∀ j ≤ a, bounded_by_m ν s (C.f j)) :
    bounded_by_m ν (8 * s) (C.snd_via_image fun h => (b h : R)) := by
  have log_height_bound : ∀ h ∈ (Finset.univ : Finset (Fin a)), bounded_by_m ν (2 * s) ((b h : R) • C.f h) := by
    intro h _
    refine ((f_is_additive R ν hν).2.1 s _ (hf h h.2.le)).2.2.2.1 _ ?_
    exact (ring_seminorm_nat_le ν hν _).trans (by exact_mod_cast (hb h).trans (nat_le_two_pow_algebraic_independence_bounding s))
  have hsum := (f_is_additive R ν hν).2.2.1 (Fin a) Finset.univ (fun h => (b h : R) • C.f h) (2 * s)
    (by simp; exact map_6.trans ((nat_le_two_pow_algebraic_independence_bounding s).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))) log_height_bound
  have h := approx_add_diophantine_approximation_degree_bounds f_is_additive hν (by omega) (seminorm_bound_monotone f_is_additive hν (hf a le_rfl) (by omega : s ≤ 2 * (2 * s))) hsum
  exact seminorm_bound_monotone f_is_additive hν h (by omega)

private theorem approx_pderiv_eval (f_is_additive : seminorm_closure_properties) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (total_coeff_degree : F.totalDegree ≤ s) (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s)
    (hy : bounded_by_m ν s y) (hz : bounded_by_m ν s z) : bounded_by_m ν (ex^[6] s) (aeval ![y, z] (pderiv 1 F)) := by
  have h3 : s ≤ ex^[3] s := iterate_monotone_teichmuller_lift_construction_3 (Nat.zero_le 3) s
  have h4 : 2 * ex^[3] s ≤ ex^[4] s := by
    rw [show ex^[4] s = ex (ex^[3] s) from Function.iterate_succ_apply' ex 3 s]
    exact cx_bounded_by_ex (by omega)
  have hd : (pderiv 1 F).totalDegree ≤ ex^[4] s :=
    (pderiv_total_degree_le_sub_one F).trans (total_coeff_degree.trans (h3.trans (iterate_monotone_teichmuller_lift_construction_3 (by norm_num) s)))
  have hcd : ∀ m, ν ((pderiv 1 F).coeff m) ≤ 2 ^ ex^[4] s := fun m =>
    (pderiv_coeff_seminorm_bound ν hν (total_coeff_degree.trans (h3.trans (nat_le_two_pow_algebraic_independence_bounding _))) hc m).trans
      (pow_le_pow_right₀ (by norm_num) h4)
  have h_matroid_closure : s ≤ ex^[4] s := iterate_monotone_teichmuller_lift_construction_3 (Nat.zero_le 4) s
  have := (f_is_additive R ν hν).2.2.2.1 (ex^[4] s) y z (pderiv 1 F) (seminorm_bound_monotone f_is_additive hν hy h_matroid_closure) (seminorm_bound_monotone f_is_additive hν hz h_matroid_closure) hd hcd
  have e : ex (ex (ex^[4] s)) = ex^[6] s := by rw [← iterate_ex_compose 2 4 s]; rfl
  rwa [e] at this

theorem main_diophantine_approximation_bound_diophantine_approximation_degree_bounds (h_qexp_compat : coprime_interpolation_property) (computable_height_bound_3 : seminorm_closure_properties) {C : step_function_structure_matrix_step_filtration_foundations R g} (hg : 0 < g) {t : R}
    {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R} (hd : C.chain_determinant_condition t b b' d)
    (h₁ : leading_term_at_k (2 * g) (C.f (2 * g))) (h₂ : leading_term_at_k (2 * g + 1) (C.f (2 * g + 1)))
    (h₃ : leading_term_at_k (4 * g + 2) (C.snd_via_image fun h => (b h : R))) (h₄ : leading_term_at_k (4 * g + 3) (C.snd_via_image fun h => (b' h : R)))
    (h₅ : ∀ F₁, polynomial_coefficient_vanishing_integral_covering_and_lifting (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      leading_term_at_k (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)))
    (h₆ : ∀ F₂, polynomial_coefficient_vanishing_integral_covering_and_lifting (4 * g + 2) (4 * g + 3) (C.snd_via_image fun h => (b h : R)) (C.snd_via_image fun h => (b' h : R)) F₂ →
      ∀ y : R⸨X⸩, leading_term_at_k (4 * g ^ 2 - 1) y →
      leading_term_at_k (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.snd_via_image fun h => (b h : R), C.snd_via_image fun h => (b' h : R)] (pderiv 1 F₂) +
        y * C.f (12 * (4 * g ^ 2 - 1) + 1)))
    (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (n : ℕ) (hn : 10000 * g ^ 4 ≤ ex^[n] g)
    (hf : ∀ j ≤ 12 * (4 * g ^ 2 - 1) + 1, bounded_by_m ν (ex^[n] g) (C.f j)) (ht : ν t ≤ 2 ^ ex^[n] g)
    (hb : ∀ h, b h ≤ ex^[n] g) (hb' : ∀ h, b' h ≤ ex^[n] g) :
    ν d ≤ 2 ^ ex^[n + 40] g := by
  obtain ⟨F₁, F₂, F₃, y, hF₁, hF₂, rfl, h_iterated_bounds, rfl⟩ := hd
  set s₀ := ex^[n] g with hs₀
  set s₁ := ex s₀ with hs₁
  have hg2 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have g_sq_le_g_four : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have h_one_le_s0 : 10000 ≤ s₀ := by omega
  have height_zero_one_bound : s₀ ≤ s₁ := iterate_monotone_teichmuller_lift_construction_3 (Nat.zero_le 1) s₀
  have z_sub_x_ne_zero : 8 * s₀ ≤ s₁ := cx_bounded_by_ex (by omega)
  have hM : 4 * g + 3 ≤ 12 * (4 * g ^ 2 - 1) + 1 := by omega
  have hf₁ : ∀ j ≤ 12 * (4 * g ^ 2 - 1) + 1, bounded_by_m ν s₁ (C.f j) := fun j hj => seminorm_bound_monotone computable_height_bound_3 hν (hf j hj) height_zero_one_bound
  have hfb : bounded_by_m ν s₁ (C.snd_via_image fun h => (b h : R)) :=
    seminorm_bound_monotone computable_height_bound_3 hν (approx_combination computable_height_bound_3 hν (by omega) (by omega) b hb (fun j hj => hf j (by omega))) z_sub_x_ne_zero
  have h_second : bounded_by_m ν s₁ (C.snd_via_image fun h => (b' h : R)) :=
    seminorm_bound_monotone computable_height_bound_3 hν (approx_combination computable_height_bound_3 hν (by omega) (by omega) b' hb' (fun j hj => hf j (by omega))) z_sub_x_ne_zero
  have h_coprime_2 : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hab₁ : 2 * g * (2 * g + 1) ≤ s₁ := by
    have : 2 * g * (2 * g + 1) = 4 * g ^ 2 + 2 * g := by ring
    omega
  have h_shift_le_2 : bounded_by_m ν s₁ (C.f (2 * g)) := hf₁ (2 * g) (by omega)
  have h_shift_le : bounded_by_m ν s₁ (C.f (2 * g + 1)) := hf₁ (2 * g + 1) (by omega)
  have hc₁ := ((h_qexp_compat R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) h_coprime_2 h₁ h₂).2 F₁ hF₁).2.2 ν s₁ hν
    h_shift_le_2 h_shift_le hab₁
  have hy₀ := approx_pderiv_eval computable_height_bound_3 hν ((support_degree_constraint_bounds_total_degree (by omega) hF₁.1).trans (by omega)) hc₁
    h_shift_le_2 h_shift_le
  have iterate_height_bound : s₀ ≤ ex^[6] s₁ := height_zero_one_bound.trans (iterate_monotone_teichmuller_lift_construction_3 (Nat.zero_le 6) s₁)
  have h_iterate_growth : 2 * ex^[6] s₁ ≤ ex^[7] s₁ := by
    rw [show ex^[7] s₁ = ex (ex^[6] s₁) from Function.iterate_succ_apply' ex 6 s₁]
    exact cx_bounded_by_ex (by omega)
  have hy : bounded_by_m ν (ex^[7] s₁) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) :=
    seminorm_bound_monotone computable_height_bound_3 hν (((computable_height_bound_3 R ν hν).2.1 _ _ hy₀).2.2.2.1 t
      (ht.trans (pow_le_pow_right₀ (by norm_num) iterate_height_bound))) h_iterate_growth
  have coprime_consecutive : (4 * g + 2).Coprime (4 * g + 3) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hab₂ : (4 * g + 2) * (4 * g + 3) ≤ s₁ := by
    have : (4 * g + 2) * (4 * g + 3) = 16 * g ^ 2 + 20 * g + 6 := by ring
    omega
  have hc₂ := ((h_qexp_compat R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) coprime_consecutive h₃ h₄).2 F₂ hF₂).2.2 ν s₁ hν
    hfb h_second hab₂
  have hw₀ := approx_pderiv_eval computable_height_bound_3 hν ((support_degree_constraint_bounds_total_degree (by omega) hF₂.1).trans (by omega)) hc₂ hfb h_second
  have h_iterate_le_10 : ex^[6] s₁ ≤ ex^[7] s₁ := iterate_monotone_teichmuller_lift_construction_3 (by norm_num) s₁
  have apply_bound_lemma : s₁ ≤ ex^[7] s₁ := iterate_monotone_teichmuller_lift_construction_3 (Nat.zero_le 7) s₁
  have h_product_one_valuation : 2 * ex^[7] s₁ + 1 ≤ ex^[8] s₁ := by
    rw [show ex^[8] s₁ = ex (ex^[7] s₁) from Function.iterate_succ_apply' ex 7 s₁]
    have := cx_bounded_by_ex (c := 3) (x := ex^[7] s₁) (by omega)
    omega
  have H_product_rule := ((computable_height_bound_3 R ν hν).2.1 _ _ hy).2.2.2.2.1 _ (seminorm_bound_monotone computable_height_bound_3 hν (hf₁ _ le_rfl) apply_bound_lemma)
  have hw : bounded_by_m ν (2 * ex^[8] s₁) (aeval ![C.snd_via_image fun h => (b h : R), C.snd_via_image fun h => (b' h : R)] (pderiv 1 F₂) +
      t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)) :=
    approx_add_diophantine_approximation_degree_bounds computable_height_bound_3 hν (by omega) (seminorm_bound_monotone computable_height_bound_3 hν hw₀ (h_iterate_le_10.trans (by omega))) (seminorm_bound_monotone computable_height_bound_3 hν H_product_rule h_product_one_valuation)
  have h_iterate_mono : 2 * ex^[8] s₁ ≤ ex^[9] s₁ := by
    rw [show ex^[9] s₁ = ex (ex^[8] s₁) from Function.iterate_succ_apply' ex 8 s₁]
    exact cx_bounded_by_ex (by omega)
  set A := 4 * g ^ 2 - 1 with hA
  have h_poly_coeff_nonneg : 0 < A := by omega
  have h_coprime_13a : A.Coprime (13 * A + 1) := (Nat.coprime_mul_right_add_right A 1 13).2 (Nat.coprime_one_right _)
  have integrality_result := h₅ F₁ hF₁
  have h_wm_formula := h₆ F₂ hF₂ _ integrality_result
  have u_pow_pos : s₁ ≤ ex^[9] s₁ := iterate_monotone_teichmuller_lift_construction_3 (Nat.zero_le 9) s₁
  have h_bound_product_3 : A * (13 * A + 1) ≤ ex^[9] s₁ := by
    have e1 : A * (13 * A + 1) ≤ 4 * g ^ 2 * (13 * (4 * g ^ 2) + 1) := Nat.mul_le_mul (by omega) (by omega)
    have e2 : 4 * g ^ 2 * (13 * (4 * g ^ 2) + 1) = 208 * g ^ 4 + 4 * g ^ 2 := by ring
    omega
  have hc₃ := ((h_qexp_compat R A (13 * A + 1) _ _ h_poly_coeff_nonneg (by omega) h_coprime_13a integrality_result h_wm_formula).2 F₃ h_iterated_bounds).2.2 ν (ex^[9] s₁) hν
    (seminorm_bound_monotone computable_height_bound_3 hν hy (iterate_monotone_teichmuller_lift_construction_3 (by norm_num) s₁)) (seminorm_bound_monotone computable_height_bound_3 hν hw h_iterate_mono) h_bound_product_3 0
  refine hc₃.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [iterate_ex_compose, hs₁, show ex s₀ = ex^[1] s₀ from rfl, iterate_ex_compose, hs₀, iterate_ex_compose]
  exact iterate_monotone_teichmuller_lift_construction_3 (by omega) g

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.lift_growth_iteration
