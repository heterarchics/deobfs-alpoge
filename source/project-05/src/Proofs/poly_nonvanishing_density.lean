import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Proofs.schmidt_subspace_norm_bound

namespace multivariable_power_series_bounds

open MvPolynomial

private theorem exists_B_matching_F {τ : Type} (D : MvPolynomial τ ℂ) (x y : τ → ℂ) :
    ∃ F : Polynomial ℂ, ∀ c, F.eval c = eval (fun i => x i + c * (y i - x i)) D := by
  refine ⟨aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) D, fun c =>
    ?_⟩
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, Polynomial.eval_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.eval_mul, hP, aeval_X, eval_X, Polynomial.eval_C,
      Polynomial.eval_X,
      Polynomial.eval_add]

private theorem zero_set_countable_on_line {τ : Type} {D : MvPolynomial τ ℂ} (x : τ → ℂ) {y : τ →
    ℂ} (hy : eval y D ≠ 0) :
    {c : ℂ | eval (fun i => x i + c * (y i - x i)) D = 0}.Countable := by
  obtain ⟨F, hF⟩ := exists_B_matching_F D x y
  have ne : F ≠ 0 := by
    rintro rfl
    exact hy (by simpa using (hF 1).symm)
  simp only [← hF]
  exact (Polynomial.finite_setOfPred_isRoot ne).countable

private theorem main_approximation_refined {τ : Type} [Fintype τ] {G : MvPolynomial (Option τ) ℂ} {n : ℕ}
    (hG : G.IsHomogeneous n) (u : τ → ℂ) : ∃ F : Polynomial ℂ, F.natDegree ≤ n ∧
      F.coeff n = G.coeff (Finsupp.single none n) ∧ ∀ v, F.eval v = eval (fun o =>
        o.elim v u) G := by
  refine ⟨(optionEquivLeft ℂ τ G).map (eval u), Polynomial.natDegree_map_le.trans ?_, ?_,
    fun v => (optionEquivLeft_elim_eval ℂ τ u v G).symm⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans hG.totalDegree_le
  · have zero : ((optionEquivLeft ℂ τ G).coeff n).IsHomogeneous 0 :=
      IsHomogeneous.coeff_isHomogeneous_of_optionEquivLeft_symm (by simpa using hG) n 0 rfl
    rw [Polynomial.coeff_map, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 zero.totalDegree_le),
      eval_C,
      optionEquivLeft_coeff_coeff]
    exact congrArg G.coeff (by ext (_ | i) <;> simp)

theorem nonvanishing_set_preconnected_multivariable_power_series_bounds_3 {τ : Type} (D : MvPolynomial τ ℂ) :
    IsPreconnected {u : τ → ℂ | eval u D ≠ 0} := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have conn := (zero_set_countable_on_line x hy).isConnected_compl_of_one_lt_rank (by
    simp [Complex.rank_real_complex])
  refine ⟨(fun c i => x i + c * (y i - x i)) '' {c : ℂ | eval (fun i =>
    x i + c * (y i - x i)) D = 0}ᶜ, ?_,
    ⟨0, by simpa using hx, by simp⟩, ⟨1, by simpa using hy, by simp⟩,
    conn.isPreconnected.image _ (Continuous.continuousOn (by fun_prop))⟩
  rintro _ ⟨c, hc, rfl⟩
  exact hc

private theorem nonvanishing_set_dense_multivariable_power_series_bounds_3 {τ : Type} {D : MvPolynomial τ ℂ} (h : D ≠ 0) :
    Dense {u : τ → ℂ | eval u D ≠ 0} := by
  obtain ⟨y, hy⟩ : ∃ y, eval y D ≠ 0 := by
    by_contra! all
    exact h (MvPolynomial.funext fun y => by rw [all y, map_zero])
  intro x
  have := map_mem_closure (f := fun (c : ℂ) i => x i + c * (y i - x i)) (t := {u | eval u D ≠ 0})
    (by fun_prop)
    ((zero_set_countable_on_line x hy).dense_compl ℝ 0) fun c hc => hc
  simpa using this

theorem zero_set_in_closure {τ : Type} [Fintype τ] {Z : Set (Option τ →
    ℂ)} {G : MvPolynomial (Option τ) ℂ} {n : ℕ}
    (hG : G.IsHomogeneous n) (hn : G.coeff (Finsupp.single none n) ≠ 0) (morphism_evaluation_at_points : ∀ z ∈ Z, eval z G = 0)
    {D : MvPolynomial τ ℂ} (hD : D ≠ 0)
    (h : ∀ u, eval u D ≠ 0 → ∃ s : Finset ℂ, s.card = n ∧ ∀ v ∈ s, (fun o => o.elim v u) ∈ Z)
    {z : Option τ → ℂ} (hz : eval z G = 0) : z ∈ closure Z := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have cont : Continuous fun u : τ → ℂ => eval (fun o => o.elim (z none) u) G :=
    (MvPolynomial.continuous_eval G).comp (continuous_pi fun o => by
      cases o <;> simp only [Option.elim] <;> fun_prop)
  have e : (fun o : Option τ => o.elim (z none) fun i => z (some i)) = z :=
    funext fun o => by cases o <;> rfl
  obtain ⟨u, ⟨h₁, h₂⟩, hu⟩ := (nonvanishing_set_dense_multivariable_power_series_bounds_3 hD).inter_open_nonempty
    ({u | dist (fun i => z (some i)) u < ε} ∩
      {u | ‖eval (fun o => o.elim (z none) u) G‖ < ‖G.coeff (Finsupp.single none n)‖ * ε ^ n})
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt cont.norm continuous_const))
    ⟨fun i => z (some i), by simpa using hε, by
      simp only [Set.mem_ofPred_eq, e, hz, norm_zero]
      positivity⟩
  obtain ⟨s, card, hs⟩ := h u hu
  obtain ⟨F, deg, top, value⟩ := main_approximation_refined hG u
  have ne : F.coeff n ≠ 0 := top ▸ hn
  have roots : F.roots = s.val := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    (fun v boolean_component_weight => (value v).trans (morphism_evaluation_at_points _ (hs v boolean_component_weight))) (card ▸ deg) (by rintro rfl; exact ne rfl)
  have prod : F.eval (z none) = G.coeff (Finsupp.single none n) * ∏ v ∈ s, (z none - v) := by
    rw [(IsAlgClosed.splits F).eval_eq_prod_roots, roots, Polynomial.leadingCoeff,
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero deg ne, top]
    rfl
  obtain ⟨v, boolean_component_weight, of_target⟩ : ∃ v ∈ s, ‖z none - v‖ < ε := by
    by_contra! tail_span
    rw [Set.mem_ofPred_eq, ← value, prod, norm_mul, norm_prod] at h₂
    refine h₂.not_ge (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← card, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hε.le) tail_span
  refine ⟨_, hs v boolean_component_weight, (dist_pi_lt_iff hε).2 ?_⟩
  rintro (_ | i)
  · exact (dist_eq_norm _ _).trans_lt of_target
  · exact (dist_pi_lt_iff hε).1 h₁ i

theorem fiber_of_homogeneous_poly_finite {τ : Type} [Fintype τ] {G : MvPolynomial (Option τ) ℂ} {n : ℕ}
    (hG : G.IsHomogeneous n)
    (hn : G.coeff (Finsupp.single none n) ≠ 0) (u : τ → ℂ) :
      {v | eval (fun o => o.elim v u) G = 0}.Finite := by
  obtain ⟨F, -, top, value⟩ := main_approximation_refined hG u
  simp only [← value]
  exact Polynomial.finite_setOfPred_isRoot (by rintro rfl; exact hn top.symm)

end multivariable_power_series_bounds

namespace multivariable_power_series_bounds

open MvPolynomial

private noncomputable def linear_mv_polynomial {κ : Type} [Fintype κ] [DecidableEq κ] (l : (κ → ℂ) →ₗ[ℂ] ℂ) :
    MvPolynomial κ ℂ :=
  ∑ k, C (l (Pi.single k 1)) * X k

private theorem linear_form_is_homogeneous_one_multivariable_power_series_bounds {κ : Type} [Fintype κ] [DecidableEq κ] (l : (κ →
    ℂ) →ₗ[ℂ] ℂ) :
    (linear_mv_polynomial l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X _ k

private theorem linear_form_eval_eq_map {κ : Type} [Fintype κ] [DecidableEq κ] (l : (κ → ℂ) →ₗ[ℂ] ℂ)
    (q : κ → ℂ) :
    eval q (linear_mv_polynomial l) = l q := by
  conv_rhs => rw [← Finset.univ_sum_single q, map_sum]
  simp only [linear_mv_polynomial, map_sum, map_mul, eval_C, eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem closure_membership_via_homogeneous {κ τ : Type} [Fintype κ] [Fintype τ] {T : Set (κ → ℂ)} {r : ℕ}
    {w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)} (h : ∀ l : (κ → ℂ) →ₗ[ℂ] ℂ,
      ∃ (G : MvPolynomial (Option τ) ℂ) (n : ℕ), n ≤ r ∧ G.IsHomogeneous n ∧
        G.coeff (Finsupp.single none n) ≠ 0 ∧
        ∀ z, eval z G = 0 ↔ ∃ q ∈ closure T, z = fun o => o.elim (l q) (w q))
    {p : κ → ℂ} (h₀ : p ≠ 0)
    (hp : ∀ G : MvPolynomial κ ℂ, G.IsHomogeneous r → (∀ q ∈ T, eval q G = 0) → eval p G = 0) :
      p ∈ closure T := by
  classical
  by_contra hpT
  have hfin : {q | q ∈ closure T ∧ w q = w p}.Finite := by
    choose G n _ hG hn hz using h
    refine (Set.Finite.pi' fun i => fiber_of_homogeneous_poly_finite (hG (LinearMap.proj i)) (hn _) (w p)).subset fun q
      hq i => ?_
    exact (hz _ _).2 ⟨q, hq.1, by rw [hq.2]; rfl⟩
  have := hfin.to_subtype
  obtain ⟨l, hl⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun q : {q | q ∈ closure T ∧ w q = w p} => Module.Dual.eval ℂ (κ → ℂ) (p - q)) fun q => by
      have hq : p - q ≠ 0 := sub_ne_zero.2 fun e => hpT (e ▸ q.2.1)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
      exact ⟨LinearMap.proj i, hi⟩
  obtain ⟨G, n, hnr, hG, -, hz⟩ := h l
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h₀
  set a : Option τ → MvPolynomial κ ℂ :=
    fun o => linear_mv_polynomial (o.elim l fun t => (LinearMap.proj t).comp w)
  have he : ∀ q, eval q (aeval a G) = eval (fun o => o.elim (l q) (w q)) G := fun q => by
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    change aeval q (aeval a G) = aeval _ G
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext o
    cases o <;> exact linear_form_eval_eq_map _ q
  have hhom : (aeval a G * X i ^ (r - n)).IsHomogeneous r := by
    have := (hG.aeval a fun o => linear_form_is_homogeneous_one_multivariable_power_series_bounds _).mul (isHomogeneous_X_pow (R := ℂ) i
      (r - n))
    rwa [one_mul, Nat.add_sub_cancel' hnr] at this
  have boolean_component_weight := hp _ hhom fun q hq => by
    rw [map_mul, he, (hz _).2 ⟨q, subset_closure hq, rfl⟩, zero_mul]
  rw [map_mul, he, map_pow, eval_X, mul_eq_zero] at boolean_component_weight
  obtain ⟨q, hq, e⟩ := (hz _).1 (boolean_component_weight.resolve_right (pow_ne_zero _ hi))
  refine hl ⟨q, hq, funext fun t => (congrFun e (some t)).symm⟩ ?_
  have e0 : l p = l q := congrFun e none
  simp [e0]

end multivariable_power_series_bounds

namespace multivariable_power_series_bounds

open MvPolynomial Filter Topology

variable {τ : Type} [Fintype τ] {Z : Set ((τ → ℂ) × ℂ)} {D : MvPolynomial τ ℂ}
    {P : Polynomial (MvPolynomial τ ℂ)}
  {C : ℝ}

omit [Fintype τ] in
private theorem implicit_function_local_uniqueness_multivariable_power_series_bounds {u : τ → ℂ} {b : (τ → ℂ) → ℂ} (hb : ContinuousAt b u)
    (h : P.derivative.eval₂ (eval u) (b u) ≠ 0) : ∀ᶠ z : (τ → ℂ) × ℂ in 𝓝 (u, b u),
      P.eval₂ (eval z.1) z.2 = P.eval₂ (eval z.1) (b z.1) → z.2 = b z.1 := by
  let G (z : (τ → ℂ) × ℂ) : ℂ :=
    ∑ k ∈ P.support, eval z.1 (P.coeff k) * ∑ i ∈ Finset.range k, z.2 ^ i * b z.1 ^ (k - 1 - i)
  have hc : ContinuousAt G (u, b u) := by
    have hb' : ContinuousAt (fun z : (τ → ℂ) × ℂ => b z.1) (u, b u) :=
      ContinuousAt.comp (f := Prod.fst) hb continuousAt_fst
    refine tendsto_finsetSum _ fun k _ => ContinuousAt.mul
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousAt
        (tendsto_finsetSum _ fun i _ => ?_)
    exact (continuousAt_snd.pow i).mul (hb'.pow _)
  have h0 : G (u, b u) ≠ 0 := by
    rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum] at h
    simpa only [G, geom_sum₂_self, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      map_mul,
      map_natCast, Polynomial.eval₂_natCast, mul_assoc] using h
  filter_upwards [hc.eventually_ne h0] with z hz e
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hz)
  rw [← sub_eq_zero, Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    Polynomial.sum_def,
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

private theorem coeff_bound_product_linear_factors_multivariable_power_series_bounds {s : Finset ℂ} {B : ℝ} (h : ∀ v ∈ s, ‖v‖ ≤ B) (j : ℕ) :
    ‖(∏ v ∈ s, (Polynomial.X - Polynomial.C v)).coeff j‖ ≤ (1 + B) ^ s.card := by
  induction s using Finset.cons_induction generalizing j with
  | empty => cases j <;> simp [Polynomial.coeff_one]
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    have hB := (norm_nonneg a).trans h.1
    rw [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Finset.card_cons,
      pow_succ',
      add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans
      (mul_le_mul h.1 (ih h.2 j) (norm_nonneg _) hB)))
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, norm_zero]
      positivity
    | succ j => simpa only [Polynomial.coeff_X_mul] using ih h.2 j

private theorem branch_local_bijection (root : ∀ z ∈ Z, P.eval₂ (eval z.1) z.2 = 0)
    (simple : ∀ z ∈ Z, eval z.1 D ≠ 0 → P.derivative.eval₂ (eval z.1) z.2 ≠ 0)
    (branch : ∀ z ∈ Z, eval z.1 D ≠ 0 → ∃ b : (τ → ℂ) → ℂ, DifferentiableAt ℂ b z.1 ∧ b z.1 = z.2 ∧
      ∀ᶠ u in 𝓝 z.1, (u, b u) ∈ Z)
    (closed : ∀ z ∈ closure Z, eval z.1 D ≠ 0 → z ∈ Z) (bound : ∀ z ∈ Z, ‖z.2‖ ≤ C * ‖z.1‖)
    {V : (τ → ℂ) → Finset ℂ} (hV : ∀ u, eval u D ≠ 0 → ∀ v, v ∈ V u ↔ (u, v) ∈ Z) {u : τ → ℂ}
    (h : eval u D ≠ 0) : ∃ b : ℂ → (τ → ℂ) → ℂ, (∀ v ∈ V u, DifferentiableAt ℂ (b v) u) ∧
      ∀ᶠ w in 𝓝 u, V w = (V u).image (b · w) ∧ Set.InjOn (b · w) (V u) := by
  choose! b exponential_size_bound product_le_exponential card_le_two_pow_threshold using fun v (boolean_component_weight : v ∈ V u) => branch (u, v) ((hV u h v).1 boolean_component_weight) h
  refine ⟨b, exponential_size_bound, ?_⟩
  have inj : ∀ᶠ w in 𝓝 u, ∀ v ∈ V u, ∀ v' ∈ V u, b v w = b v' w → v = v' := by
    simp only [eventually_all_finset]
    intro v boolean_component_weight v' hv'
    rcases eq_or_ne v v' with rfl | kernel_nonzero
    · exact .of_forall fun _ _ => rfl
    · have := ((exponential_size_bound v boolean_component_weight).continuousAt.sub (exponential_size_bound v' hv').continuousAt).eventually_ne (y := 0)
        (by simpa only [Pi.sub_apply, product_le_exponential v boolean_component_weight, product_le_exponential v' hv', sub_ne_zero] using kernel_nonzero)
      exact this.mono fun w hw e => absurd (sub_eq_zero.2 e) hw
  have surj : ∀ᶠ w in 𝓝 u, ∀ y ∈ Metric.closedBall (0 : ℂ) (C * ‖u‖ + 1), (w, y) ∈ Z → ∃ v ∈ V u,
    b v w = y := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    by_cases hy : (u, y) ∈ Z
    · have boolean_component_weight := (hV u h y).2 hy
      have := implicit_function_local_uniqueness_multivariable_power_series_bounds (P := P) (exponential_size_bound y boolean_component_weight).continuousAt (by
        rw [product_le_exponential y boolean_component_weight]; exact simple _ hy h)
      rw [product_le_exponential y boolean_component_weight] at this
      filter_upwards [this, (continuousAt_fst (p := (u, y))).eventually (card_le_two_pow_threshold y boolean_component_weight)] with z h1 h2 h3
      exact ⟨y, boolean_component_weight, (h1 ((root _ h3).trans (root _ h2).symm)).symm⟩
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun c =>
        hy (closed _ c h)] with z h1 h2
      exact absurd (subset_closure h2) h1
  have of_target : ∀ᶠ w in 𝓝 u, C * ‖w‖ < C * ‖u‖ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (lt_add_one _)
  filter_upwards [inj, surj, of_target, (eventually_all_finset _).2 card_le_two_pow_threshold,
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne h] with w h1 h2 h3 h4 h5
  refine ⟨Finset.ext fun y => ?_, fun v boolean_component_weight v' hv' => h1 v boolean_component_weight v' hv'⟩
  rw [hV w h5, Finset.mem_image]
  exact ⟨fun hy => h2 y (mem_closedBall_zero_iff.2 ((bound _ hy).trans h3.le)) hy,
    fun ⟨v, boolean_component_weight, e⟩ => e ▸ h4 v boolean_component_weight⟩

theorem local_monic_polynomial_existence (root : ∀ z ∈ Z, P.eval₂ (eval z.1) z.2 = 0)
    (simple : ∀ z ∈ Z, eval z.1 D ≠ 0 → P.derivative.eval₂ (eval z.1) z.2 ≠ 0)
    (branch : ∀ z ∈ Z, eval z.1 D ≠ 0 → ∃ b : (τ → ℂ) → ℂ, DifferentiableAt ℂ b z.1 ∧ b z.1 = z.2 ∧
      ∀ᶠ u in 𝓝 z.1, (u, b u) ∈ Z)
    (closed : ∀ z ∈ closure Z, eval z.1 D ≠ 0 → z ∈ Z) (bound : ∀ z ∈ Z, ‖z.2‖ ≤ C * ‖z.1‖)
    {u₀ : τ → ℂ} (h₀ : eval u₀ D ≠ 0) :
      ∃ Q : Polynomial (MvPolynomial τ ℂ), Q.Monic ∧ Q.natDegree ≤ P.natDegree ∧
      (∀ᶠ u in 𝓝 u₀, ∀ v, (u, v) ∈ Z → Q.eval₂ (eval u) v = 0) ∧
      ∀ u, eval u D ≠ 0 → ∃ s : Finset ℂ, s.card = Q.natDegree ∧ ∀ v ∈ s, (u, v) ∈ Z := by
  classical
  let V (u : τ → ℂ) : Finset ℂ := (P.map (eval u)).roots.toFinset.filter fun v => (u, v) ∈ Z
  have hV (u) (hu : eval u D ≠ 0) (v) : v ∈ V u ↔ (u, v) ∈ Z := by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h =>
      Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      ((Polynomial.mem_roots fun e => simple (u, v) h hu ?_).2 ?_), h⟩⟩
    · rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e, map_zero, Polynomial.eval_zero]
    · rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact root (u, v) h
  have card (u) : (V u).card ≤ P.natDegree := (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  clear_value V
  let R (u : τ → ℂ) : Polynomial ℂ := ∏ v ∈ V u, (Polynomial.X - Polynomial.C v)
  have poly (j : ℕ) : ∃ q : MvPolynomial τ ℂ, ∀ᶠ u in 𝓝 u₀, (R u).coeff j = eval u q := by
    refine mv_poly_local_identity_from_growth (D := D) (a := fun u =>
      (R u).coeff j) (C := (1 + |C|) ^ P.natDegree)
      (e := P.natDegree) (fun u hu => ?_)
      (fun u hu => ?_) h₀
    · obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := branch_local_bijection root simple branch closed bound hV hu
      refine (differentiability_of_product_coeff exponential_size_bound j).congr_of_eventuallyEq (product_le_exponential.mono fun w hw => ?_)
      simp only [R]
      rw [hw.1, Finset.prod_image hw.2]
    · refine (coeff_bound_product_linear_factors_multivariable_power_series_bounds (B := |C| * ‖u‖) (fun v boolean_component_weight => (bound _ ((hV u hu v).1 boolean_component_weight)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) j).trans ?_
      have h1 : 0 ≤ |C| * ‖u‖ := by positivity
      rw [← mul_pow]
      exact (pow_le_pow_right₀ (by linarith) (card u)).trans
        (pow_le_pow_left₀ (by linarith) (by nlinarith [abs_nonneg C, norm_nonneg u]) _)
  choose q hq using poly
  obtain ⟨b, -, product_le_exponential⟩ := branch_local_bijection root simple branch closed bound hV h₀
  have hd := Polynomial.degree_sum_fin_lt fun j : Fin (V u₀).card => q j
  have deg := Polynomial.natDegree_eq_of_degree_eq_some
    ((Polynomial.degree_add_eq_left_of_degree_lt
      (hd.trans_eq (Polynomial.degree_X_pow _).symm)).trans
      (Polynomial.degree_X_pow _))
  refine ⟨_, Polynomial.monic_X_pow_add hd, deg.trans_le (card u₀), ?_, fun u hu =>
    ⟨V u, Eq.trans ?_ deg.symm,
    fun v boolean_component_weight => (hV u hu v).1 boolean_component_weight⟩⟩
  swap
  · refine (nonvanishing_set_preconnected_multivariable_power_series_bounds_3 D).constant (f := fun u => (V u).card) (fun w hw =>
      ?_) hu h₀
    obtain ⟨b, -, k⟩ := branch_local_bijection root simple branch closed bound hV hw
    exact ((continuousAt_const (y := (V w).card)).congr (k.mono fun x hx => by
      simp only [hx.1, Finset.card_image_of_injOn hx.2])).continuousWithinAt
  filter_upwards [product_le_exponential, eventually_all.2 fun j : Fin (V u₀).card => hq j,
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne h₀] with u h1 h2 h3 v boolean_component_weight
  have m : (R u).Monic := Polynomial.monic_prod_of_monic _ _ fun v _ => Polynomial.monic_X_sub_C v
  have d : (R u).natDegree = (V u₀).card := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, h1.1, Finset.card_image_of_injOn h1.2]
  have e : (R u).eval v = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ((hV u h3 v).2 boolean_component_weight) (by simp)
  rw [m.as_sum, d, Finset.sum_range] at e
  simpa [Polynomial.eval₂_finsetSum, Polynomial.eval_finsetSum, h2] using e

end multivariable_power_series_bounds

namespace multivariable_power_series_bounds

open MvPolynomial Module Filter Topology

theorem linear_map_with_norm_bound_and_independence {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ}
      (kernel_nonzero : T.Nonempty)
    (base_change_index : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ (u : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)) (C : ℝ), (∀ p ∈ T, ‖p ∘ some‖ ≤ C * ‖u (p ∘ some)‖) ∧
      ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (u (p ∘ some)) q = 0) → q = 0 := by
  classical
  let π : (Option κ → ℂ) →ₗ[ℂ] (κ → ℂ) := LinearMap.funLeft ℂ ℂ some
  obtain ⟨p₀, hp₀⟩ := kernel_nonzero
  obtain ⟨φ₀, e₀, teich_nonzero, -, mem₀, term_xxzhgu⟩ := base_change_index p₀ hp₀
  obtain ⟨u, C', inj, prop⟩ :=
    exists_elimination_set (T := π '' T) (A := π ∘ₗ (fderiv ℂ φ₀ e₀).toLinearMap) hτ
    ((injective_iff_map_eq_zero _).2 term_xxzhgu) (r := r) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := dep (L ∘ₗ π)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  let w := u ∘ₗ π
  have free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (w p) q = 0) → q = 0 := fun q hq => by
    obtain ⟨s, h₁, h₂, h₃⟩ := pullback_subscheme_morphism_exists w hτ teich_nonzero ((injective_iff_map_eq_zero _).1 inj)
    have h₄ : ∀ᶠ x in 𝓝 (w (φ₀ e₀)), φ₀ (s x) ∈ T := h₁.continuousAt.eventually (h₂.symm ▸ mem₀)
    refine MvPolynomial.funext fun x => ?_
    refine (AnalyticOnNhd.eval_mvPolynomial q).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (z₀ := w (φ₀ e₀)) trivial ?_ trivial
    filter_upwards [h₃, h₄] with z a b
    simpa [a] using hq _ b
  exact ⟨u, C', fun p hp => prop _ ⟨p, hp, rfl⟩, free⟩

theorem monic_polynomial_with_root_fiber_property {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ}
      {C C' : ℝ}
    (base_change_index : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    {γ : Type} [Fintype γ] [Nonempty γ] {o : γ → Option κ} (hf : ∀ c, ∃ p ∈ T, p (o c) ≠ 0)
    (closed : ∀ p ∈ closure T, (∀ c, p (o c) ≠ 0) → p ∈ T) (bound : ∀ p ∈ T,
      ‖p none‖ ≤ C * ‖p ∘ some‖)
    (identity : ∀ G : MvPolynomial (Option κ) ℂ, ∀ p ∈ T, (∀ᶠ q in 𝓝[T] p, eval q G = 0) → ∀ q ∈ T,
      eval q G = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0)
    {u : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)} (prop : ∀ p ∈ T, ‖p ∘ some‖ ≤ C' * ‖u (p ∘ some)‖)
    (free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (u (p ∘ some)) q = 0) → q = 0) :
    ∃ (Q : Polynomial (MvPolynomial τ ℂ)) (D : MvPolynomial τ ℂ), Q.Monic ∧ Q.natDegree ≤ r ∧
      D ≠ 0 ∧
      (∀ p ∈ T, Q.eval₂ (eval (u (p ∘ some))) (p none) = 0) ∧ ∀ x, eval x D ≠ 0 → ∃ s : Finset ℂ,
        s.card = Q.natDegree ∧ ∀ v ∈ s, ∃ p ∈ T, u (p ∘ some) = x ∧ p none = v := by
  classical
  let w := u ∘ₗ LinearMap.funLeft ℂ ℂ some
  have option_indexed_sequence : Continuous w := w.continuous_of_finiteDimensional
  choose Δ R delta_ne_zero derivative_of_twist_at_zero rR norm_at_infty using fun c => schmidt_subspace_thue w (fun G H h => by
    refine or_iff_not_imp_left.2 fun hG => ?_
    push Not at hG
    obtain ⟨p, hp, hG⟩ := hG
    refine identity H p hp ?_
    filter_upwards [((MvPolynomial.continuous_eval G).continuousAt.eventually_ne hG).filter_mono
      nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with q a b
    simpa [a] using h q b) free dep (hf c)
  obtain ⟨D, P, norm_quotient_bound, deg, root, simple⟩ :
    ∃ (D : MvPolynomial τ ℂ) (P : Option κ → Polynomial (MvPolynomial τ ℂ)),
      D ≠ 0 ∧ (∀ i, (P i).natDegree ≤ r) ∧ (∀ p ∈ T, ∀ i, (P i).eval₂ (eval (w p)) (p i) = 0) ∧
      ∀ p ∈ closure T, eval (w p) D ≠ 0 → (∀ c, p (o c) ≠ 0) ∧ ∀ i,
        (P i).derivative.eval₂ (eval (w p)) (p i) ≠ 0 := by
    refine ⟨∏ c, Δ c, R (Classical.arbitrary γ), Finset.prod_ne_zero_iff.2 fun c _ => delta_ne_zero c, derivative_of_twist_at_zero _,
      rR _,
      fun p hp h => ?_⟩
    rw [map_prod, Finset.prod_ne_zero_iff] at h
    exact ⟨fun c => (norm_at_infty c p hp (h c (Finset.mem_univ _))).1,
      (norm_at_infty _ p hp (h _ (Finset.mem_univ _))).2⟩
  obtain ⟨p₁, hp₁, hD⟩ : ∃ p ∈ T, eval (w p) D ≠ 0 := by
    by_contra h
    push Not at h
    exact norm_quotient_bound (free D h)
  let Ψ : (Option κ → ℂ) → (τ → ℂ) × ℂ := fun p => (w p, p none)
  have h_continuous_on_4 : Continuous Ψ := option_indexed_sequence.prodMk (continuous_apply none)
  have b₁ : ∀ p ∈ T, ‖p ∘ some‖ ≤ |C'| * ‖w p‖ := fun p hp =>
    (prop p hp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨Q, mon, weighted_sum_with_log_term, hQ, all⟩ :=
    local_monic_polynomial_existence (Z := Ψ '' T) (D := D) (P := P none) (C := |C| * |C'|)
    (by rintro _ ⟨p, hp, rfl⟩; exact root p hp none)
    (by rintro _ ⟨p, hp, rfl⟩ h; exact (simple p (subset_closure hp) h).2 none)
    (by
      rintro _ ⟨p, hp, rfl⟩ h
      obtain ⟨φ, e, and_of_pred, rfl, mem, derivative_injectivity⟩ := base_change_index p hp
      obtain ⟨s, h₁, h₂, h₃⟩ := pullback_subscheme_morphism_exists w hτ and_of_pred fun v boolean_component_weight => derivative_injectivity v (funext fun i =>
        simple_root_derivative_kernel w and_of_pred (mem.mono fun x hx => root _ hx (some i))
          ((simple _ (subset_closure hp) h).2 _) boolean_component_weight)
      refine ⟨fun x => φ (s x) none, ?_, by simp only [Ψ, h₂], ?_⟩
      · exact differentiableAt_pi.1 ((h₂.symm ▸ and_of_pred.differentiableAt).comp _ h₁) none
      · filter_upwards [h₃, h₁.continuousAt.eventually (h₂.symm ▸ mem)] with x a b
        exact ⟨_, b, Prod.ext a rfl⟩)
    (fun z hz h => by
      have cp : IsCompact (Ψ '' (closure T ∩ Metric.closedBall 0 ((|C'| + 1) * (‖z‖ + 1)))) :=
        ((isCompact_closedBall _ _).inter_left isClosed_closure).image h_continuous_on_4
      have hz' : z ∈ closure (Metric.ball 0 (‖z‖ + 1) ∩ Ψ '' T) :=
        Metric.isOpen_ball.inter_closure ⟨by simp, hz⟩
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := cp.isClosed.closure_subset_iff.2 (by
        rintro _ ⟨hb, p, hp, rfl⟩
        rw [mem_ball_zero_iff] at hb
        have n₁ : ‖w p‖ ≤ ‖z‖ + 1 := (norm_fst_le (Ψ p)).trans hb.le
        have n₂ : ‖p none‖ ≤ ‖z‖ + 1 := (norm_snd_le (Ψ p)).trans hb.le
        have n₃ := mul_le_mul_of_nonneg_left n₁ (abs_nonneg C')
        have n₄ : 0 ≤ |C'| * (‖z‖ + 1) := by positivity
        refine ⟨p, ⟨subset_closure hp, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by
          positivity)).2 ?_)⟩, rfl⟩
        rintro (_ | i)
        · linarith
        · linarith [norm_le_pi_norm (p ∘ some) i, b₁ p hp, norm_nonneg z,
            show ‖p (some i)‖ = ‖(p ∘ some) i‖ from rfl]) hz'
      exact ⟨p, closed p hp (simple p hp h).1, rfl⟩)
    (by
      rintro _ ⟨p, hp, rfl⟩
      rw [mul_assoc]
      exact (bound p hp).trans (mul_le_mul (le_abs_self _) (b₁ p hp) (norm_nonneg _)
        (abs_nonneg _))) hD
  let l : τ → MvPolynomial (Option κ) ℂ := fun j => ∑ i, MvPolynomial.C (w (Pi.single i 1) j) * X i
  have hl : ∀ p j, eval p (l j) = w p j := fun p j => by
    conv_rhs => rw [pi_eq_sum_univ' p, map_sum]
    simp [l, mul_comm]
  have hG : ∀ p, eval p (Q.eval₂ (aeval l).toRingHom (X none)) = Q.eval₂ (eval (w p)) (p none) :=
    fun p => by
    rw [Polynomial.hom_eval₂, eval_X]
    congr 1
    exact ringHom_ext (fun c => by simp) fun j => by simp [hl]
  refine ⟨Q, D, mon, weighted_sum_with_log_term.trans (deg none), norm_quotient_bound, fun p hp => (hG p).symm.trans ?_, fun x hx =>
    (all x hx).imp
    fun s hs => ⟨hs.1, fun v boolean_component_weight => (hs.2 v boolean_component_weight).imp fun p hp => ⟨hp.1, Prod.ext_iff.1 hp.2⟩⟩⟩
  refine identity _ p₁ hp₁ ?_ p hp
  filter_upwards [(option_indexed_sequence.continuousAt.eventually hQ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q a b
  rw [hG]
  exact a _ ⟨q, b, rfl⟩

end multivariable_power_series_bounds
