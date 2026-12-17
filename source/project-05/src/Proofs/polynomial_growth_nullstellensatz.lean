import Proofs.nullstellensatz_parametrization

namespace multivariate_polynomial_homogeneous.nullstellensatz_parametrization

open MvPolynomial Filter Topology
section

private theorem polynomial_growth_implies_polynomial_nullstellensatz_parametrization (e : ℕ) : ∀ {h : ℂ → ℂ}, Differentiable ℂ h →
    (∃ C : ℝ, ∀ s, 1 ≤ ‖s‖ → ‖h s‖ ≤ C * ‖s‖ ^ e) →
    ∃ p : Polynomial ℂ, p.natDegree ≤ e ∧ ∀ s, h s = p.eval s := by
  induction e with
  | zero =>
    rintro h hd ⟨C, hC⟩
    obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    refine ⟨.C (h 0), by simp, fun s => ?_⟩
    rw [Polynomial.eval_C]
    refine hd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨max C C', ?_⟩) _ _
    rintro _ ⟨s, rfl⟩
    rcases le_total 1 ‖s‖ with e | e
    · exact le_max_of_le_left (by simpa using hC s e)
    · exact le_max_of_le_right (hC' s (by simpa using e))
  | succ e ih =>
    rintro h hd ⟨C, hC⟩
    obtain ⟨p, h1, h2⟩ := ih (h := dslope h 0) (differentiableOn_univ.1
      ((Complex.differentiableOn_dslope univ_mem).2 hd.differentiableOn)) ⟨C + ‖h 0‖, fun s hs => by
        have s0 : 0 < ‖s‖ := by linarith
        rw [dslope_of_ne _ (norm_pos_iff.1 s0), slope_def_field, sub_zero, norm_div,
          div_le_iff₀ s0, mul_assoc, ← pow_succ, add_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hC s hs)
          (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hs)))⟩
    refine ⟨.C (h 0) + .X * p, ?_, fun s => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_mul_le.trans ?_))
      have := Polynomial.natDegree_X_le (R := ℂ)
      omega
    · have := sub_smul_dslope h 0 s
      rw [sub_zero, smul_eq_mul, h2] at this
      simp [this]

variable {ι : Type}

private theorem coordinatewise_polynomial_implies_mvpolynomial [Fintype ι] [DecidableEq ι] {H : (ι →
    ℂ) →
    ℂ} {e : ℕ}
    (h : ∀ x i, ∃ p : Polynomial ℂ, p.natDegree ≤ e ∧ ∀ s, H (Function.update x i s) = p.eval s) :
    ∃ P : MvPolynomial ι ℂ, ∀ x, H x = eval x P := by
  have k : ∀ (T : Finset ι) (x₀ : ι → ℂ), ∃ P : MvPolynomial ι ℂ,
      ∀ x, H (T.piecewise x x₀) = eval x P := fun T => by
    induction T using Finset.induction_on with
    | empty => exact fun x₀ => ⟨C (H x₀), by simp⟩
    | insert i T hi ih =>
      intro x₀
      choose P hP using fun j : ℕ => ih (Function.update x₀ i j)
      refine ⟨∑ j ∈ Finset.range (e + 1), P j *
        (Lagrange.basis (Finset.range (e + 1)) Nat.cast j).toMvPolynomial i, fun x => ?_⟩
      obtain ⟨p, h1, h2⟩ := h (T.piecewise x x₀) i
      rw [Finset.piecewise_insert, h2, Lagrange.eq_interpolate (s := Finset.range (e + 1))
        (v := Nat.cast) (f := p) Nat.cast_injective.injOn (by
          rw [Finset.card_range]
          exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h1)),
        Lagrange.interpolate_apply, Polynomial.eval_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, eval_toMvPolynomial, ← hP, ← h2]
      congr 2
      funext l
      by_cases e : l = i
      · subst e
        simp [hi]
      · simp [Finset.piecewise, e]
  simpa using k Finset.univ 0

section
variable {E : Type} [NormedAddCommGroup E] {f g : E → ℝ}

def has_polynomial_growth_nullstellensatz_parametrization (f : E → ℝ) : Prop :=
  ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ e

theorem has_polynomial_growth_nullstellensatz_parametrization.mono (h : has_polynomial_growth_nullstellensatz_parametrization g) (e : ∀ x, |f x| ≤ |g x|) :
    has_polynomial_growth_nullstellensatz_parametrization f :=
  h.imp fun _ => Exists.imp fun _ h => ⟨h.1, fun x => (e x).trans (h.2 x)⟩

theorem has_polynomial_growth_nullstellensatz_parametrization.const (c : ℝ) : has_polynomial_growth_nullstellensatz_parametrization fun _ : E => c :=
  ⟨|c|, 0, abs_nonneg _, by simp⟩

theorem has_polynomial_growth_nullstellensatz_parametrization.add (h : has_polynomial_growth_nullstellensatz_parametrization f) (h' : has_polynomial_growth_nullstellensatz_parametrization g) :
    has_polynomial_growth_nullstellensatz_parametrization fun x => f x + g x := by
  obtain ⟨C, e, h1, h2⟩ := h
  obtain ⟨C', e', h3, h4⟩ := h'
  refine ⟨C + C', e + e', by positivity, fun x => (abs_add_le _ _).trans ?_⟩
  have : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [add_mul]
  exact add_le_add ((h2 x).trans (by gcongr; omega)) ((h4 x).trans (by gcongr; omega))

theorem has_polynomial_growth_nullstellensatz_parametrization.mul (h : has_polynomial_growth_nullstellensatz_parametrization f) (h' : has_polynomial_growth_nullstellensatz_parametrization g) :
    has_polynomial_growth_nullstellensatz_parametrization fun x => f x * g x := by
  obtain ⟨C, e, h1, h2⟩ := h
  obtain ⟨C', e', h3, h4⟩ := h'
  refine ⟨C * C', e + e', by positivity, fun x => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h2 x) (h4 x) (abs_nonneg _) (by positivity)

theorem has_polynomial_growth_nullstellensatz_parametrization.pow (h : has_polynomial_growth_nullstellensatz_parametrization f) (n : ℕ) :
    has_polynomial_growth_nullstellensatz_parametrization fun x => f x ^ n := by
  induction n with
  | zero => simpa using has_polynomial_growth_nullstellensatz_parametrization.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem has_polynomial_growth_nullstellensatz_parametrization.finsum_x {J : Type} (s : Finset J) {f : J → E → ℝ} (h : ∀ j,
    has_polynomial_growth_nullstellensatz_parametrization (f j)) :
    has_polynomial_growth_nullstellensatz_parametrization fun x => ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using has_polynomial_growth_nullstellensatz_parametrization.const 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

end

variable [Fintype ι]

private theorem mvpolynomial_eval_norm_has_polynomial_growth (p : MvPolynomial ι ℂ) :
    has_polynomial_growth_nullstellensatz_parametrization fun x : ι → ℂ => ‖eval x p‖ := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using has_polynomial_growth_nullstellensatz_parametrization.const ‖a‖
  | add p q hp hq =>
    refine (hp.add hq).mono fun x => ?_
    rw [map_add, abs_norm]
    exact (norm_add_le _ _).trans (le_abs_self _)
  | mul_X p i hp =>
    simpa using hp.mul (g := fun x => ‖x i‖) ⟨1, 1, zero_le_one, fun x => by
      rw [abs_norm]
      linarith [norm_le_pi_norm x i]⟩

private theorem mvpolynomial_eval_contdiff (p : MvPolynomial ι ℂ) :
    ContDiff ℂ 1 fun x : ι → ℂ => eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem bounded_differentiable_rational_is_polynomial {H : (ι → ℂ) → ℂ} {D : MvPolynomial ι ℂ}
    {B : (ι →
    ℂ) → ℝ} (hB : Continuous B)
    (hg : has_polynomial_growth_nullstellensatz_parametrization B) (hd : ∀ x, eval x D ≠ 0 → DifferentiableAt ℂ H x)
    (hb : ∀ x, ‖H x‖ ≤ ‖eval x D‖ * B x) : ∃ P : MvPolynomial ι ℂ, ∀ x, H x = eval x P := by
  classical
  obtain ⟨C, e, h1, h2⟩ := (mvpolynomial_eval_norm_has_polynomial_growth D).mul hg
  refine coordinatewise_polynomial_implies_mvpolynomial (e := e) fun x i =>
    polynomial_growth_implies_polynomial_nullstellensatz_parametrization e (fun s => ?_) ⟨C * ((1 + ‖x‖) * 2) ^ e, fun s hs => ?_⟩
  · have u : Differentiable ℂ fun s : ℂ => Function.update x i s :=
      fun s => (hasFDerivAt_update x s).differentiableAt
    have d : Differentiable ℂ fun s : ℂ => eval (Function.update x i s) D :=
      ((mvpolynomial_eval_contdiff D).differentiable one_ne_zero).comp u
    have z : ∀ y, eval y D = 0 → H y = 0 := fun y e => by simpa [e] using hb y
    by_cases e : eval (Function.update x i s) D = 0
    swap
    · exact (hd _ e).comp s (u s)
    rcases (d.analyticAt s).eventually_eq_zero_or_eventually_ne_zero with k | k
    · exact (differentiableAt_const 0).congr_of_eventuallyEq (k.mono fun t ht => z _ ht)
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (k.mono fun t ht => (hd _ ht).comp t (u t)) ?_).differentiableAt
    rw [ContinuousAt, Function.comp_apply, z _ e]
    refine squeeze_zero_norm (fun t => hb _) ?_
    exact (d.continuous.norm.mul (hB.comp u.continuous)).tendsto' s 0 (by simp [e])
  · refine (hb _).trans ((le_abs_self _).trans ((h2 _).trans ?_))
    have : ‖Function.update x i s‖ ≤ ‖x‖ + ‖s‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
        by_cases e : j = i
        · simp [e]
        · rw [Function.update_of_ne e]
          linarith [norm_le_pi_norm x j, norm_nonneg s]
    rw [mul_assoc, ← mul_pow]
    gcongr
    nlinarith [norm_nonneg x]

variable {Q : Polynomial (MvPolynomial ι ℂ)} {D : MvPolynomial ι ℂ}

theorem implicit_root_local_existence {y : ι → ℂ} (hs : (Q.map (eval y)).Separable) {r : ℂ}
    (hr : (Q.map (eval y)).eval r = 0) : ∃ φ : (ι → ℂ) → ℂ, DifferentiableAt ℂ φ y ∧ φ y = r ∧
      ∀ᶠ z in 𝓝 y, (Q.map (eval z)).eval (φ z) = 0 := by
  have c : ContDiff ℂ 1 fun x : (ι → ℂ) × ℂ => (Q.map (eval x.1)).eval x.2 := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    exact ContDiff.sum fun k _ => ((mvpolynomial_eval_contdiff _).comp contDiff_fst).mul
      (contDiff_snd.pow k)
  have d := (c.contDiffAt (x := (y, r))).hasStrictFDerivAt one_ne_zero
  have i : (fderiv ℂ (fun x : (ι → ℂ) × ℂ => (Q.map (eval x.1)).eval x.2) (y, r) ∘L
      .inr ℂ (ι → ℂ) ℂ).IsInvertible :=
    ⟨_, (((Q.map (eval y)).hasDerivAt r).hasFDerivAt_equiv
      (hs.eval₂_derivative_ne_zero (RingHom.id ℂ) hr)).unique
      (d.hasFDerivAt.comp r (hasFDerivAt_prodMk_right y r))⟩
  exact ⟨_, (d.hasStrictFDerivAt_implicitFunctionOfProdDomain i).differentiableAt,
    (d.eventually_apply_eq_iff_implicitFunctionOfProdDomain i).self_of_nhds.1 rfl,
    (d.eventually_apply_implicitFunctionOfProdDomain i).mono fun z hz => hz.trans hr⟩

open Classical in
noncomputable def restricted_root_product (Q : Polynomial (MvPolynomial ι ℂ)) (p : (ι → ℂ) × ℂ → Prop)
    (x : (ι → ℂ) × ℂ) : ℂ :=
  ∏ r ∈ (Q.map (eval x.1)).roots.toFinset with p (x.1, r), (x.2 - r)

omit [Fintype ι] in
private theorem mem_roots_iff_eval_eq_zero (hm : Q.Monic) {y r} :
    r ∈ (Q.map (eval y)).roots.toFinset ↔ (Q.map (eval y)).eval r = 0 := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hm.map _).ne_zero, Polynomial.IsRoot]

omit [Fintype ι] in
private theorem card_roots_le_nat_degree (hm : Q.Monic) (y) :
    (Q.map (eval y)).roots.toFinset.card ≤ Q.natDegree :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (hm.natDegree_map _))

private theorem differentiableAt_root_selection (hm : Q.Monic) {p : (ι → ℂ) × ℂ →
    Prop} {x : (ι → ℂ) × ℂ}
    (hs : (Q.map (eval x.1)).Separable) (hp : ∀ r, (Q.map (eval x.1)).eval r = 0 →
      ∀ᶠ z in 𝓝 (x.1, r), eval z.1 D ≠ 0 → (Q.map (eval z.1)).eval z.2 = 0 → (p z ↔ p (x.1, r)))
    (hD : eval x.1 D ≠ 0) : DifferentiableAt ℂ (restricted_root_product Q p) x := by
  classical
  set R := (Q.map (eval x.1)).roots.toFinset with hR
  have : ∀ r, ∃ φ : (ι → ℂ) → ℂ, DifferentiableAt ℂ φ x.1 ∧ φ x.1 = r ∧
      (r ∈ R → ∀ᶠ z in 𝓝 x.1, (Q.map (eval z)).eval (φ z) = 0) := fun r => by
    by_cases h : r ∈ R
    · exact (implicit_root_local_existence hs ((mem_roots_iff_eval_eq_zero hm).1 h)).imp
        fun _ k => ⟨k.1, k.2.1, fun _ => k.2.2⟩
    · exact ⟨fun _ => r, differentiableAt_const _, rfl, fun k => absurd k h⟩
  choose φ f1 f2 parametric_hypotheses_imply_cardinality_bound using this
  have nat_matrix_to_real : R.card = Q.natDegree := by
    rw [hR, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      IsAlgClosed.card_roots_eq_natDegree, hm.natDegree_map]
  have e1 : ∀ᶠ z in 𝓝 x.1, ∀ r ∈ R, (Q.map (eval z)).eval (φ r z) = 0 :=
    (eventually_all_finset R).2 parametric_hypotheses_imply_cardinality_bound
  have e2 : ∀ᶠ z in 𝓝 x.1, ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → φ r z ≠ φ r' z :=
    (eventually_all_finset R).2 fun r _ => (eventually_all_finset R).2 fun r' _ => by
      by_cases e : r = r'
      · simp [e]
      · have := ((f1 r).continuousAt.sub (f1 r').continuousAt).eventually_ne (y := 0)
          (by simpa [f2, sub_eq_zero] using e)
        exact this.mono fun z hz _ => sub_ne_zero.1 hz
  have eval_rename_sum_inr_eq_aeval_map : ∀ᶠ z in 𝓝 x.1, ∀ r ∈ R, eval z D ≠ 0 → (Q.map (eval z)).eval (φ r z) = 0 →
      (p (z, φ r z) ↔ p (x.1, r)) := (eventually_all_finset R).2 fun r hr => by
    have t : Tendsto (fun z => (z, φ r z)) (𝓝 x.1) (𝓝 (x.1, r)) := by
      simpa [f2] using (continuousAt_id.prodMk (f1 r).continuousAt).tendsto
    exact t.eventually (hp r ((mem_roots_iff_eval_eq_zero hm).1 hr))
  have bounded_rational_projection_from_linear_map := (mvpolynomial_eval_contdiff D).continuous.continuousAt.eventually_ne hD
  have bounded_height_and_index_main_implication : ∀ᶠ z in 𝓝 x.1, ∀ t, restricted_root_product Q p (z, t) = ∏ r ∈ R with p (x.1, r),
    (t - φ r z) := by
    filter_upwards [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map] with z a1 a2 a3 a_le_t_minus_invR_times_J_with_Q t
    have i : Set.InjOn (φ · z) R := fun r hr r' hr' => not_imp_not.1 (a2 r hr r' hr')
    have k : R.image (φ · z) = (Q.map (eval z)).roots.toFinset :=
      Finset.eq_of_subset_of_card_le (fun w hw => by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw
        exact (mem_roots_iff_eval_eq_zero hm).2 (a1 r hr)) (by
        rw [Finset.card_image_of_injOn i, nat_matrix_to_real]
        exact card_roots_le_nat_degree hm z)
    rw [restricted_root_product]
    dsimp only
    rw [Finset.prod_filter, Finset.prod_filter, ← k, Finset.prod_image i]
    exact Finset.prod_congr rfl fun r hr => by simp only [a3 r hr a_le_t_minus_invR_times_J_with_Q (a1 r hr)]
  refine DifferentiableAt.congr_of_eventuallyEq
    (f := fun z => ∏ r ∈ R with p (x.1, r), (z.2 - φ r z.1)) ?_
    ((continuous_fst.tendsto x).eventually bounded_height_and_index_main_implication |>.mono fun z hz => hz z.2)
  exact (HasFDerivAt.finsetProd fun r _ => (differentiableAt_snd.sub
    ((f1 r).comp x differentiableAt_fst)).hasFDerivAt).differentiableAt

omit [Fintype ι] in
private theorem root_selection_norm_bound (hm : Q.Monic) (p : (ι → ℂ) × ℂ → Prop) (x : (ι → ℂ) × ℂ) :
    ‖restricted_root_product Q p x‖ ≤
    (‖x.2‖ + (∑ k ∈ Finset.range Q.natDegree, ‖eval x.1 (Q.coeff k)‖ + 1)) ^ Q.natDegree := by
  classical
  have b : ∀ r ∈ (Q.map (eval x.1)).roots.toFinset,
      ‖r‖ ≤ ∑ k ∈ Finset.range Q.natDegree, ‖eval x.1 (Q.coeff k)‖ + 1 := fun r hr => by
    have := Polynomial.IsRoot.norm_lt_cauchyBound (hm.map _).ne_zero
      ((mem_roots_iff_eval_eq_zero hm).1 hr)
    rw [Polynomial.cauchyBound, (hm.map _).leadingCoeff, nnnorm_one, div_one, hm.natDegree_map]
      at this
    have k : ((Finset.range Q.natDegree).sup fun k => ‖(Q.map (eval x.1)).coeff k‖₊) ≤
        ∑ k ∈ Finset.range Q.natDegree, ‖eval x.1 (Q.coeff k)‖₊ := Finset.sup_le fun k hk => by
      rw [Polynomial.coeff_map]
      exact Finset.single_le_sum (f := fun k => ‖eval x.1 (Q.coeff k)‖₊) (fun _ _ => bot_le) hk
    have := NNReal.coe_le_coe.2 (this.le.trans (add_le_add_left k 1))
    simpa using this
  rw [restricted_root_product, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r hr => (norm_sub_le _ _).trans
    (add_le_add_right (b r (Finset.mem_filter.1 hr).1) _)).trans ?_
  rw [Finset.prod_const]
  refine pow_le_pow_right₀ ?_ ((Finset.card_filter_le _ _).trans
    (card_roots_le_nat_degree hm _))
  have : 0 ≤ ∑ k ∈ Finset.range Q.natDegree, ‖eval x.1 (Q.coeff k)‖ := by positivity
  linarith [norm_nonneg x.2]

private theorem exists_polynomial_factorization (hm : Q.Monic) (hs : ∀ y, eval y D ≠ 0 →
    (Q.map (eval y)).Separable)
    {p : (ι → ℂ) × ℂ → Prop} (hp : ∀ x : (ι → ℂ) × ℂ, eval x.1 D ≠ 0 →
      (Q.map (eval x.1)).eval x.2 = 0 →
      ∀ᶠ z in 𝓝 x, eval z.1 D ≠ 0 → (Q.map (eval z.1)).eval z.2 = 0 → (p z ↔ p x)) :
    ∃ P : Polynomial (MvPolynomial ι ℂ), ∀ y t,
      (P.map (eval y)).eval t = eval y D * restricted_root_product Q p (y, t) := by
  have e : ∀ (x : Option ι → ℂ) (q : MvPolynomial ι ℂ),
      eval x (rename some q) = eval (x ∘ some) q := fun x q => eval_rename _ _ _
  have c : ∀ q : MvPolynomial (Option ι) ℂ, Continuous fun x => ‖eval x q‖ := fun q =>
    (mvpolynomial_eval_contdiff q).continuous.norm
  obtain ⟨B, hB⟩ : ∃ B : (Option ι → ℂ) → ℝ, B = fun x => (‖eval x (X none)‖ +
      (∑ k ∈ Finset.range Q.natDegree, ‖eval x (rename some (Q.coeff k))‖ + 1)) ^ Q.natDegree :=
    ⟨_, rfl⟩
  have exponential_size_bound : Continuous B := by
    rw [hB]
    exact ((c _).add ((continuous_finsetSum _ fun k _ => c _).add continuous_const)).pow _
  have product_le_exponential : has_polynomial_growth_nullstellensatz_parametrization B := by
    rw [hB]
    exact ((mvpolynomial_eval_norm_has_polynomial_growth _).add ((has_polynomial_growth_nullstellensatz_parametrization.finsum_x _ fun k =>
      mvpolynomial_eval_norm_has_polynomial_growth _).add (has_polynomial_growth_nullstellensatz_parametrization.const 1))).pow _
  have card_le_two_pow_threshold : Differentiable ℂ fun x : Option ι → ℂ => (x ∘ some, x none) :=
    (differentiable_pi.2 fun i => differentiable_apply (some i)).prodMk (differentiable_apply none)
  have complex_expression_le_bound : ∀ x : Option ι → ℂ, eval x (rename some D) ≠ 0 → DifferentiableAt ℂ
      (fun x : Option ι → ℂ => eval x (rename some D) * restricted_root_product Q p (x ∘ some,
        x none)) x :=
    fun x hx => by
      rw [e] at hx
      have := differentiableAt_root_selection (x := (x ∘ some, x none)) hm (hs _ hx) (fun r hr =>
        hp (_, r) hx hr) hx
      have := this.comp x (card_le_two_pow_threshold x)
      exact ((mvpolynomial_eval_contdiff _).differentiable one_ne_zero x).mul this
  obtain ⟨P, hP⟩ := bounded_differentiable_rational_is_polynomial exponential_size_bound product_le_exponential complex_expression_le_bound fun x => by
    rw [norm_mul, hB]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [e, eval_X] using root_selection_norm_bound hm p (x ∘ some, x none)
  refine ⟨optionEquivLeft ℂ ι P, fun y t => ?_⟩
  rw [← optionEquivLeft_elim_eval, ← hP, e]
  rfl

omit [Fintype ι] in
private theorem root_selection_product_identity (hm : Q.Monic) (p : (ι → ℂ) × ℂ →
    Prop) {y} (hs : (Q.map (eval y)).Separable) (t) :
    restricted_root_product Q p (y, t) * restricted_root_product Q (fun x => ¬ p x) (y,
      t) = (Q.map (eval y)).eval t := by
  classical
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hm.map _), restricted_root_product,
    restricted_root_product]
  convert Finset.prod_filter_mul_prod_filter_not _ _ _
  rw [Finset.prod, Multiset.toFinset_val, (Polynomial.nodup_roots hs).dedup]

omit [Fintype ι] in
private theorem root_selection_nonzero_when_not_p {p : (ι → ℂ) × ℂ → Prop} {x} (h : ¬ p x) :
    restricted_root_product Q p x ≠ 0 := by
  classical
  refine Finset.prod_ne_zero_iff.2 fun r hr e => h ?_
  have := (Finset.mem_filter.1 hr).2
  rwa [← sub_eq_zero.1 e] at this

end

theorem preconnected_root_locus {κ : Type} [Fintype κ]
    {Q : Polynomial (MvPolynomial κ ℂ)} (hm : Q.Monic)
    (hi : Irreducible Q) {D : MvPolynomial κ ℂ}
    (hs : ∀ y, eval y D ≠ 0 → (Q.map (eval y)).Separable) :
    IsPreconnected {x : (κ → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} := by
  simp only [← Polynomial.eval_map]
  rintro u v hu boolean_component_weight h ⟨a, ha, property_N⟩ ⟨b, hb, bv⟩
  by_contra hn
  have derivation_compose_embedding : ∀ z : (κ → ℂ) × ℂ, eval z.1 D ≠ 0 → (Q.map (eval z.1)).eval z.2 = 0 → z ∈ v → z ∉ u :=
    fun z h1 h2 h3 h4 => hn ⟨z, ⟨h1, h2⟩, h4, h3⟩
  have hp : ∀ x : (κ → ℂ) × ℂ, eval x.1 D ≠ 0 → (Q.map (eval x.1)).eval x.2 = 0 →
      ∀ᶠ z in 𝓝 x, eval z.1 D ≠ 0 → (Q.map (eval z.1)).eval z.2 = 0 → (z ∈ u ↔ x ∈ u) :=
    fun x h1 h2 => by
      rcases h ⟨h1, h2⟩ with e | e
      · exact (hu.eventually_mem e).mono fun z hz _ _ => iff_of_true hz e
      · exact (boolean_component_weight.eventually_mem e).mono fun z hz derivation_pair_in_closure total_scale =>
          iff_of_false (derivation_compose_embedding z derivation_pair_in_closure total_scale hz) (derivation_compose_embedding x h1 h2 e)
  obtain ⟨P, hP⟩ := exists_polynomial_factorization hm hs (p := (· ∈ u)) hp
  obtain ⟨P', hP'⟩ := exists_polynomial_factorization hm hs (p := (· ∉ u)) fun x h1 h2 =>
    (hp x h1 h2).mono fun z hz derivation_pair_in_closure total_scale => (hz derivation_pair_in_closure total_scale).not
  have e : P * P' = Q * .C (D ^ 2) := Polynomial.ext fun n => MvPolynomial.funext fun y => by
    rw [← Polynomial.coeff_map (eval y), ← Polynomial.coeff_map (eval y)]
    refine congrArg (Polynomial.coeff · n) (Polynomial.funext fun t => ?_)
    rw [Polynomial.map_mul, Polynomial.eval_mul, hP, hP', Polynomial.map_mul, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, map_pow]
    by_cases hy : eval y D = 0
    · simp [hy]
    · rw [← root_selection_product_identity hm (· ∈ u) (hs y hy)]
      ring
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.1 hi).dvd_or_dvd ⟨_, e⟩ with ⟨R,
    rfl⟩ | ⟨R, rfl⟩
  · have := hP b.1 b.2
    rw [Polynomial.map_mul, Polynomial.eval_mul, hb.2, zero_mul] at this
    exact mul_ne_zero hb.1 (root_selection_nonzero_when_not_p (derivation_compose_embedding b hb.1 hb.2 bv)) this.symm
  · have := hP' a.1 a.2
    rw [Polynomial.map_mul, Polynomial.eval_mul, ha.2, zero_mul] at this
    exact mul_ne_zero ha.1 (root_selection_nonzero_when_not_p (not_not.2 property_N)) this.symm

end multivariate_polynomial_homogeneous.nullstellensatz_parametrization
