import Proofs.polynomial_growth_bounds_4
import Proofs.poly_nonvanishing_dense_2

namespace multivariable_power_series_bounds

open MvPolynomial Filter Topology

variable {τ : Type} [Fintype τ] {Z : Set ((τ → ℂ) × ℂ)} {D : MvPolynomial τ ℂ} {P : Polynomial (MvPolynomial τ ℂ)}
  {C : ℝ}

omit [Fintype τ] in
private theorem local_uniqueness_of_root_branch {u : τ → ℂ} {b : (τ → ℂ) → ℂ} (hb : ContinuousAt b u)
    (h : P.derivative.eval₂ (eval u) (b u) ≠ 0) : ∀ᶠ z : (τ → ℂ) × ℂ in 𝓝 (u, b u),
      P.eval₂ (eval z.1) z.2 = P.eval₂ (eval z.1) (b z.1) → z.2 = b z.1 := by
  let G (z : (τ → ℂ) × ℂ) : ℂ :=
    ∑ k ∈ P.support, eval z.1 (P.coeff k) * ∑ i ∈ Finset.range k, z.2 ^ i * b z.1 ^ (k - 1 - i)
  have hc : ContinuousAt G (u, b u) := by
    have hb' : ContinuousAt (fun z : (τ → ℂ) × ℂ => b z.1) (u, b u) :=
      ContinuousAt.comp (f := Prod.fst) hb continuousAt_fst
    refine tendsto_finsetSum _ fun k _ => ContinuousAt.mul
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousAt (tendsto_finsetSum _ fun i _ => ?_)
    exact (continuousAt_snd.pow i).mul (hb'.pow _)
  have h0 : G (u, b u) ≠ 0 := by
    rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum] at h
    simpa only [G, geom_sum₂_self, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul,
      map_natCast, Polynomial.eval₂_natCast, mul_assoc] using h
  filter_upwards [hc.eventually_ne h0] with z hz e
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hz)
  rw [← sub_eq_zero, Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    ← Finset.sum_sub_distrib] at e
  rw [← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, geom_sum₂_mul, mul_sub]

private theorem differentiability_of_product_coeff {u : τ → ℂ} {s : Finset ℂ} {b : ℂ → (τ → ℂ) → ℂ}
    (h : ∀ v ∈ s, DifferentiableAt ℂ (b v) u) (j : ℕ) :
    DifferentiableAt ℂ (fun u => (∏ v ∈ s, (Polynomial.X - Polynomial.C (b v u))).coeff j) u := by
  induction s using Finset.cons_induction generalizing j with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine .sub ?_ (h.1.mul (ih h.2 j))
    cases j with
    | zero => simp
    | succ j => simpa only [Polynomial.coeff_X_mul] using ih h.2 j

private theorem coeff_norm_bound_of_roots {s : Finset ℂ} {B : ℝ} (h : ∀ v ∈ s, ‖v‖ ≤ B) (j : ℕ) :
    ‖(∏ v ∈ s, (Polynomial.X - Polynomial.C v)).coeff j‖ ≤ (1 + B) ^ s.card := by
  induction s using Finset.cons_induction generalizing j with
  | empty => cases j <;> simp [Polynomial.coeff_one]
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    have hB := (norm_nonneg a).trans h.1
    rw [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Finset.card_cons, pow_succ',
      add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans
      (mul_le_mul h.1 (ih h.2 j) (norm_nonneg _) hB)))
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, norm_zero]
      positivity
    | succ j => simpa only [Polynomial.coeff_X_mul] using ih h.2 j

private theorem local_root_factorization (root : ∀ z ∈ Z, P.eval₂ (eval z.1) z.2 = 0)
    (simple : ∀ z ∈ Z, eval z.1 D ≠ 0 → P.derivative.eval₂ (eval z.1) z.2 ≠ 0)
    (branch : ∀ z ∈ Z, eval z.1 D ≠ 0 → ∃ b : (τ → ℂ) → ℂ, DifferentiableAt ℂ b z.1 ∧ b z.1 = z.2 ∧
      ∀ᶠ u in 𝓝 z.1, (u, b u) ∈ Z)
    (closed : ∀ z ∈ closure Z, eval z.1 D ≠ 0 → z ∈ Z) (bound : ∀ z ∈ Z, ‖z.2‖ ≤ C * ‖z.1‖)
    {V : (τ → ℂ) → Finset ℂ} (hV : ∀ u, eval u D ≠ 0 → ∀ v, v ∈ V u ↔ (u, v) ∈ Z) {u : τ → ℂ}
    (h : eval u D ≠ 0) : ∃ b : ℂ → (τ → ℂ) → ℂ, (∀ v ∈ V u, DifferentiableAt ℂ (b v) u) ∧
      ∀ᶠ w in 𝓝 u, V w = (V u).image (b · w) ∧ Set.InjOn (b · w) (V u) := by
  choose! b box_power box_scalar_multiple card_le_two_pow_threshold using fun v (ratio_le_sum_cross : v ∈ V u) => branch (u, v) ((hV u h v).1 ratio_le_sum_cross) h
  refine ⟨b, box_power, ?_⟩
  have inj : ∀ᶠ w in 𝓝 u, ∀ v ∈ V u, ∀ v' ∈ V u, b v w = b v' w → v = v' := by
    simp only [eventually_all_finset]
    intro v ratio_le_sum_cross v' hv'
    rcases eq_or_ne v v' with rfl | kernel_nonzero
    · exact .of_forall fun _ _ => rfl
    · have := ((box_power v ratio_le_sum_cross).continuousAt.sub (box_power v' hv').continuousAt).eventually_ne (y := 0)
        (by simpa only [Pi.sub_apply, box_scalar_multiple v ratio_le_sum_cross, box_scalar_multiple v' hv', sub_ne_zero] using kernel_nonzero)
      exact this.mono fun w hw e => absurd (sub_eq_zero.2 e) hw
  have surj : ∀ᶠ w in 𝓝 u, ∀ y ∈ Metric.closedBall (0 : ℂ) (C * ‖u‖ + 1), (w, y) ∈ Z → ∃ v ∈ V u, b v w = y := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    by_cases hy : (u, y) ∈ Z
    · have ratio_le_sum_cross := (hV u h y).2 hy
      have := local_uniqueness_of_root_branch (P := P) (box_power y ratio_le_sum_cross).continuousAt (by rw [box_scalar_multiple y ratio_le_sum_cross]; exact simple _ hy h)
      rw [box_scalar_multiple y ratio_le_sum_cross] at this
      filter_upwards [this, (continuousAt_fst (p := (u, y))).eventually (card_le_two_pow_threshold y ratio_le_sum_cross)] with z h1 h2 h3
      exact ⟨y, ratio_le_sum_cross, (h1 ((root _ h3).trans (root _ h2).symm)).symm⟩
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun c => hy (closed _ c h)] with z h1 h2
      exact absurd (subset_closure h2) h1
  have of_target : ∀ᶠ w in 𝓝 u, C * ‖w‖ < C * ‖u‖ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (lt_add_one _)
  filter_upwards [inj, surj, of_target, (eventually_all_finset _).2 card_le_two_pow_threshold,
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne h] with w h1 h2 h3 h4 h5
  refine ⟨Finset.ext fun y => ?_, fun v ratio_le_sum_cross v' hv' => h1 v ratio_le_sum_cross v' hv'⟩
  rw [hV w h5, Finset.mem_image]
  exact ⟨fun hy => h2 y (mem_closedBall_zero_iff.2 ((bound _ hy).trans h3.le)) hy,
    fun ⟨v, ratio_le_sum_cross, e⟩ => e ▸ h4 v ratio_le_sum_cross⟩

theorem local_weierstrass_preparation (root : ∀ z ∈ Z, P.eval₂ (eval z.1) z.2 = 0)
    (simple : ∀ z ∈ Z, eval z.1 D ≠ 0 → P.derivative.eval₂ (eval z.1) z.2 ≠ 0)
    (branch : ∀ z ∈ Z, eval z.1 D ≠ 0 → ∃ b : (τ → ℂ) → ℂ, DifferentiableAt ℂ b z.1 ∧ b z.1 = z.2 ∧
      ∀ᶠ u in 𝓝 z.1, (u, b u) ∈ Z)
    (closed : ∀ z ∈ closure Z, eval z.1 D ≠ 0 → z ∈ Z) (bound : ∀ z ∈ Z, ‖z.2‖ ≤ C * ‖z.1‖)
    {u₀ : τ → ℂ} (h₀ : eval u₀ D ≠ 0) : ∃ Q : Polynomial (MvPolynomial τ ℂ), Q.Monic ∧ Q.natDegree ≤ P.natDegree ∧
      (∀ᶠ u in 𝓝 u₀, ∀ v, (u, v) ∈ Z → Q.eval₂ (eval u) v = 0) ∧
      ∀ u, eval u D ≠ 0 → ∃ s : Finset ℂ, s.card = Q.natDegree ∧ ∀ v ∈ s, (u, v) ∈ Z := by
  classical
  let V (u : τ → ℂ) : Finset ℂ := (P.map (eval u)).roots.toFinset.filter fun v => (u, v) ∈ Z
  have hV (u) (hu : eval u D ≠ 0) (v) : v ∈ V u ↔ (u, v) ∈ Z := by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      ((Polynomial.mem_roots fun e => simple (u, v) h hu ?_).2 ?_), h⟩⟩
    · rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e, map_zero, Polynomial.eval_zero]
    · rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact root (u, v) h
  have card (u) : (V u).card ≤ P.natDegree := (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  clear_value V
  let R (u : τ → ℂ) : Polynomial ℂ := ∏ v ∈ V u, (Polynomial.X - Polynomial.C v)
  have poly (j : ℕ) : ∃ q : MvPolynomial τ ℂ, ∀ᶠ u in 𝓝 u₀, (R u).coeff j = eval u q := by
    refine local_analytic_function_is_polynomial (D := D) (a := fun u => (R u).coeff j) (C := (1 + |C|) ^ P.natDegree)
      (e := P.natDegree) (fun u hu => ?_)
      (fun u hu => ?_) h₀
    · obtain ⟨b, box_power, box_scalar_multiple⟩ := local_root_factorization root simple branch closed bound hV hu
      refine (differentiability_of_product_coeff box_power j).congr_of_eventuallyEq (box_scalar_multiple.mono fun w hw => ?_)
      simp only [R]
      rw [hw.1, Finset.prod_image hw.2]
    · refine (coeff_norm_bound_of_roots (B := |C| * ‖u‖) (fun v ratio_le_sum_cross => (bound _ ((hV u hu v).1 ratio_le_sum_cross)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) j).trans ?_
      have h1 : 0 ≤ |C| * ‖u‖ := by positivity
      rw [← mul_pow]
      exact (pow_le_pow_right₀ (by linarith) (card u)).trans
        (pow_le_pow_left₀ (by linarith) (by nlinarith [abs_nonneg C, norm_nonneg u]) _)
  choose q hq using poly
  obtain ⟨b, -, box_scalar_multiple⟩ := local_root_factorization root simple branch closed bound hV h₀
  have hd := Polynomial.degree_sum_fin_lt fun j : Fin (V u₀).card => q j
  have deg := Polynomial.natDegree_eq_of_degree_eq_some
    ((Polynomial.degree_add_eq_left_of_degree_lt (hd.trans_eq (Polynomial.degree_X_pow _).symm)).trans
      (Polynomial.degree_X_pow _))
  refine ⟨_, Polynomial.monic_X_pow_add hd, deg.trans_le (card u₀), ?_, fun u hu => ⟨V u, Eq.trans ?_ deg.symm,
    fun v ratio_le_sum_cross => (hV u hu v).1 ratio_le_sum_cross⟩⟩
  swap
  · refine (nonvanishing_set_preconnected_multivariable_power_series_bounds_2 D).constant (f := fun u => (V u).card) (fun w hw => ?_) hu h₀
    obtain ⟨b, -, k⟩ := local_root_factorization root simple branch closed bound hV hw
    exact ((continuousAt_const (y := (V w).card)).congr (k.mono fun x hx => by
      simp only [hx.1, Finset.card_image_of_injOn hx.2])).continuousWithinAt
  filter_upwards [box_scalar_multiple, eventually_all.2 fun j : Fin (V u₀).card => hq j,
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne h₀] with u h1 h2 h3 v ratio_le_sum_cross
  have m : (R u).Monic := Polynomial.monic_prod_of_monic _ _ fun v _ => Polynomial.monic_X_sub_C v
  have d : (R u).natDegree = (V u₀).card := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, h1.1, Finset.card_image_of_injOn h1.2]
  have e : (R u).eval v = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ((hV u h3 v).2 ratio_le_sum_cross) (by simp)
  rw [m.as_sum, d, Finset.sum_range] at e
  simpa [Polynomial.eval₂_finsetSum, Polynomial.eval_finsetSum, h2] using e

end multivariable_power_series_bounds
