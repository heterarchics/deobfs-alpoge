import Proofs.finite_order_roots

namespace multivariable_power_series_bounds

open Complex MvPolynomial

private theorem tower_inequality_step_multivariable_power_series_bounds_3 (b n : ℕ) :
    (n + 1) * (b * (2 * (b * b + b * b) * (n + 1)) ^ 3 ^ n) ≤
      (2 * b * (n + 1 + 1)) ^ 3 ^ (n + 1) := by
  rw [pow_succ' 3, pow_mul, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.le_self_pow (n := 3 ^ n) (by positivity) _)).trans ?_
  rw [← mul_pow]
  refine Nat.pow_le_pow_left ?_ _
  calc (n + 1) * b * (2 * (b * b + b * b) * (n + 1)) = b ^ 3 * (4 * (n + 1) ^ 2) := by ring
    _ ≤ b ^ 3 * (8 * (n + 1 + 1) ^ 3) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (n ^ 3)])
    _ = _ := by ring

theorem bounded_solution_exists_multivariable_power_series_bounds {ρ υ : Type} (s : Finset υ) {b : ℕ} (hb : 0 < b) {A : ρ → υ → ℂ}
    (hA : ∀ r, ∀ u ∈ s, is_sum_of_finite_order_roots b (A r u)) {q : υ → ℂ} (hq : ∀ r, ∑ u ∈ s,
      A r u * q u = 0) {o : υ} (ho : o ∈ s)
    (kernel_nonzero : q o ≠ 0) : ∃ c : υ → ℂ, (∀ r, ∑ u ∈ s, A r u * c u = 0) ∧ c o ≠ 0 ∧
      ∀ u, is_sum_of_finite_order_roots ((2 * b * (s.card + 1)) ^ 3 ^ s.card) (c u) := by
  classical
  induction hn : s.card generalizing s b A with
  | zero => simp [Finset.card_eq_zero.1 hn] at ho
  | succ n ih =>
    by_cases hp : ∀ r, ∀ u ∈ s, u ≠ o → A r u = 0
    · refine ⟨fun u => if u = o then 1 else 0, fun r => ?_, by simp, fun u => ?_⟩
      · have h := hq r
        rw [Finset.sum_eq_single_of_mem o ho fun u hu k => by rw [hp r u hu k, zero_mul]] at h ⊢
        rw [(mul_eq_zero.1 h).resolve_right kernel_nonzero, zero_mul]
      · beta_reduce
        split_ifs
        exacts [(is_sum_of_finite_order_roots.is_of_fin_order_one IsOfFinOrder.one).mono (Nat.one_le_pow _ _ (by
          positivity)), .zero_2]
    push Not at hp
    obtain ⟨r₀, u₀, h_u0_le_u, height_bounded_of_strict, hp⟩ := hp
    have hc : (s.erase u₀).card = n := by rw [Finset.card_erase_of_mem h_u0_le_u, hn, Nat.add_sub_cancel]
    have key (x : υ → ℂ) (r) : ∑ u ∈ s.erase u₀, (A r₀ u₀ * A r u + -(A r u₀ * A r₀ u)) * x u =
        A r₀ u₀ * ∑ u ∈ s.erase u₀, A r u * x u - A r u₀ * ∑ u ∈ s.erase u₀, A r₀ u * x u := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    obtain ⟨c, hc₁, hc₂, hc₃⟩ := ih (s.erase u₀) (b := b * b + b * b) (by positivity)
      (A := fun r u => A r₀ u₀ * A r u + -(A r u₀ * A r₀ u))
      (fun r u hu => ((hA r₀ u₀ h_u0_le_u).mul (hA r u (Finset.mem_of_mem_erase hu))).add
        ((hA r u₀ h_u0_le_u).mul (hA r₀ u (Finset.mem_of_mem_erase hu))).tag_negate)
      (fun r => by
        have h₁ := hq r
        have h₂ := hq r₀
        rw [← Finset.add_sum_erase _ _ h_u0_le_u] at h₁ h₂
        rw [key]
        linear_combination A r₀ u₀ * h₁ - A r u₀ * h₂)
      (Finset.mem_erase.2 ⟨height_bounded_of_strict.symm, ho⟩) hc
    refine ⟨fun u => if u = u₀ then -∑ v ∈ s.erase u₀, A r₀ v * c v else A r₀ u₀ * c u, fun r => ?_,
      by simp [height_bounded_of_strict.symm, hp, hc₂], fun u => ?_⟩
    · have h := hc₁ r
      rw [key, Finset.mul_sum] at h
      rw [← Finset.add_sum_erase _ _ h_u0_le_u, ← h, sub_eq_neg_add]
      refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun u hu => ?_)
      simp only [Finset.ne_of_mem_erase hu, ite_false, mul_left_comm]
    · refine is_sum_of_finite_order_roots.mono ?_ (tower_inequality_step_multivariable_power_series_bounds_3 b n)
      beta_reduce
      split_ifs
      · refine (is_sum_of_finite_order_roots.finsum_x fun v boolean_component_weight =>
          (hA r₀ v (Finset.mem_of_mem_erase boolean_component_weight)).mul (hc₃ v)).tag_negate.mono ?_
        rw [hc]
        exact Nat.mul_le_mul_right _ n.le_succ
      · exact ((hA r₀ u₀ h_u0_le_u).mul (hc₃ u)).mono (Nat.le_mul_of_pos_left _ n.succ_pos)

private theorem homogeneous_poly_support_degree_multivariable_power_series_bounds_3 {τ : Type} {P : MvPolynomial τ ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n)
    {d : τ →₀ ℕ} (hd : d ∈ P.support) : d.degree = n := by
  rw [Finsupp.degree_eq_weight_one]
  exact hP (mem_support_iff.1 hd)

theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {τ : Type} [Fintype τ] {B : ℕ} (hτ : Fintype.card τ ≤ B + 1)
    {P : MvPolynomial τ ℂ}
    (hP : P.IsHomogeneous (complexity_bound_B B)) : P.support.card ≤ iterated_complexity_bound B := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : τ =>
    Finset.range (complexity_bound_B B + 1))
    (fun (d : τ →₀ ℕ) i => d i) (fun d hd => ?_) fun _ _ _ _ k => Finsupp.ext (congrFun k)).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
    exact (homogeneous_poly_support_degree_multivariable_power_series_bounds_3 hP hd).symm ▸ Finsupp.le_degree i d
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) hτ

private theorem aeval_monomial_coeff_linearity {σ τ : Type} (a : τ → MvPowerSeries σ ℂ) (s : Finset (τ →₀ ℕ))
    (c : (τ →₀ ℕ) → ℂ)
    (d : σ →₀ ℕ) : MvPowerSeries.coeff d (aeval a (∑ u ∈ s, monomial u (c u))) =
      ∑ u ∈ s, MvPowerSeries.coeff d (aeval a (monomial u (1 : ℂ))) * c u := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_one (c u), ← smul_eq_mul, ← smul_monomial, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm]

theorem System.system_homogeneous_poly_nonzero_coeff {σ ι S τ : Type} [Fintype σ] [Fintype ι] [Fintype S]
    [Fintype τ] {B : ℕ}
    (X : System σ ι S B) (kernel_nonzero : X.span_set.Nonempty) (y : τ → ι) (hτ : Fintype.card τ ≤ B + 1)
      {P : MvPolynomial τ ℂ}
    (hP : P.IsHomogeneous (complexity_bound_B B)) (h : ∀ p ∈ X.span_set, eval (fun o => p (y o)) P = 0)
      {e : τ →₀ ℕ}
    (he : P.coeff e ≠ 0) : ∃ Q : MvPolynomial τ ℂ, Q.IsHomogeneous (complexity_bound_B B) ∧
      Q.coeff e ≠ 0 ∧
      (∀ d, is_sum_of_finite_order_roots (tower_bound_expression_multivariable_power_series_bounds B) (Q.coeff d)) ∧ ∀ p ∈ X.span_set,
        eval (fun o => p (y o)) Q = 0 := by
  classical
  obtain ⟨c, hc₁, hc₂, hc₃⟩ :=
    bounded_solution_exists_multivariable_power_series_bounds (ρ := S × {d : σ →₀ ℕ // d.degree ≤ B ^ 2 * complexity_bound_B B})
    P.support (b := (B ^ 2 * complexity_bound_B B + 2) ^ (2 * B * complexity_bound_B B)) (by positivity)
    (A := fun r u => MvPowerSeries.coeff r.2.1 (aeval (X.system_power_series r.1 ∘ y) (monomial u (1 : ℂ))))
    (fun r u hu => (mv_power_series_aeval_coeff_bound (fun o => X.system_coefficient_degree_bound r.1 (y o)) u r.2.1).mono (by
      rw [homogeneous_poly_support_degree_multivariable_power_series_bounds_3 hP hu]
      refine (Nat.pow_le_pow_left (Nat.add_le_add_right r.2.2 2) _).trans (Nat.pow_le_pow_right (by
        omega) ?_)
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by have := X.sym2_card_le_succ_sq; omega)))
    (q := P.coeff) (fun r => by
      rw [← aeval_monomial_coeff_linearity, ← P.as_sum, ← aeval_rename,
        X.system_aeval_vanishing kernel_nonzero fun p hp => (eval_rename y p P).trans (h p hp), map_zero])
    (mem_support_iff.2 he) he
  have hQ : (∑ u ∈ P.support, monomial u (c u)).IsHomogeneous (complexity_bound_B B) :=
    .sum _ _ _ fun u hu => isHomogeneous_monomial _ (homogeneous_poly_support_degree_multivariable_power_series_bounds_3 hP hu)
  have co_intertwining (d) :
    (∑ u ∈ P.support, monomial u (c u)).coeff d = if d ∈ P.support then c d else 0 := by
    simp [coeff_monomial]
  refine ⟨_, hQ, by rwa [co_intertwining, ite_eq_left (mem_support_iff.2 he)], fun d => ?_, fun p hp => ?_⟩
  · rw [co_intertwining]
    split_ifs
    · have hl := mv_poly_support_card_bound_height_and_support_cardinality_bounds hτ hP
      refine (hc₃ d).mono
        ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hl)))
    · exact .zero_2
  · refine (eval_rename y p _).symm.trans (X.eval_zero_of_aeval_zero hQ.rename_isHomogeneous (fun s d hd =>
      ?_) p hp)
    rw [aeval_rename, aeval_monomial_coeff_linearity]
    exact hc₁ (s, ⟨d, hd⟩)

end multivariable_power_series_bounds

section

open multivariate_polynomial_homogeneous.algebraic_height_bounds_2
namespace multivariable_power_series_bounds

open MvPolynomial Height Module

private theorem eval_homogeneous_scaling_polynomial_separation_degree {τ : Type} [Fintype τ] {P : MvPolynomial τ ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n) (c : ℂ)
    (x : τ → ℂ) : eval (fun o => c * x o) P = c ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ o, d o = n := by
    by_contra h
    exact mem_support_iff.1 hd (hP.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]))
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem eval_option_homogeneous {K κ : Type} [Field K] [Fintype κ] {P : MvPolynomial (Option κ) K}
    {n : ℕ}
    (hP : P.IsHomogeneous n) (u : K) :
    eval (fun o => o.elim u fun _ => 0) P = P.coeff (Finsupp.single none n) * u ^ n := by
  classical
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single none n)]
  · simp
  · intro d hd kernel_nonzero
    obtain ⟨k, hk⟩ : ∃ k, d (some k) ≠ 0 := by
      by_contra! h
      refine mem_support_iff.1 hd (hP.coeff_eq_zero fun e => kernel_nonzero ?_)
      rw [Finsupp.degree_eq_sum, Fintype.sum_option] at e
      ext o
      cases o <;> simp_all
    rw [Finset.prod_eq_zero (Finset.mem_univ (some k)) (by simp [hk]), mul_zero]
  · intro h
    rw [notMem_support_iff.1 h, zero_mul]

section
variable {L K κ J : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Fintype κ]
    [Fintype J]

private theorem lift_derivation_to_base (i : L →+* ℂ) {S : Set ℂ} (hS : S.Finite)
    (h : ∀ x ∈ S, ∃ R : Polynomial L, R ≠ 0 ∧ R.eval₂ i x = 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : L →+* K) (j : K →+* ℂ),
      (∀ x, j (f x) = i x) ∧
      S ⊆ Set.range j := by
  let _ : Algebra L ℂ := i.toAlgebra
  have := hS.to_subtype
  have : FiniteDimensional L (IntermediateField.adjoin L S) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => IsAlgebraic.isIntegral (h x hx)
  exact ⟨IntermediateField.adjoin L S, inferInstance, NumberField.of_module_finite L _,
    algebraMap L _,
    (IntermediateField.adjoin L S).subtype, fun _ => rfl,
    fun x hx => ⟨⟨x, IntermediateField.subset_adjoin L S hx⟩, rfl⟩⟩

private theorem log_height_transfer_inequality (f : L →+* K) {u : J → L} {w : κ → L} {c : ℝ}
    (h : logHeight (fun j => f (u j)) ≤ logHeight (fun k => f (w k)) + c * finrank ℚ K) :
    logHeight u ≤ logHeight w + c * finrank ℚ L := by
  have h1 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  rw [← div_le_div_iff_of_pos_right h2, add_div, log_height_extension_invariance,
    log_height_extension_invariance, mul_div_cancel_right₀ _ h2.ne'] at h
  rwa [← div_le_div_iff_of_pos_right h1, add_div, mul_div_cancel_right₀ _ h1.ne']

omit [NumberField L] [NumberField K] in
private theorem is_sum_of_finite_order_roots.map (f : L →+* K) {n : ℕ} {z : L} (h : is_sum_of_finite_order_roots n z) :
    is_sum_of_finite_order_roots n (f z) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  refine ⟨l.map f, by simpa using h1, fun ζ hζ => ?_, (map_multiset_sum f l).symm⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hζ
  exact MonoidHom.isOfFinOrder f.toMonoidHom (h2 x hx)

private theorem ring_hom_factorization_derivation_valuation_restriction_tools_dup (i : L →+* ℂ) {α : Type} [Finite α] {z : α → ℂ} {b : ℕ} (hz : ∀ a,
    is_sum_of_finite_order_roots b (z a)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : L →+* K) (j : K →+* ℂ) (x : α → K),
      (∀ y, j (f y) = i y) ∧ ∀ a, j (x a) = z a ∧ is_sum_of_finite_order_roots b (x a) := by
  choose l h1 h2 h3 using hz
  obtain ⟨K, _, _, f, j, hf, hj⟩ := lift_derivation_to_base i (S := ⋃ a, {ζ | ζ ∈ l a})
    (Set.finite_iUnion fun a => (l a).finite_toSet) fun x hx => by
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
      obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (h2 a x ha)
      exact ⟨Polynomial.X ^ m - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hm 1, by simp [e]⟩
  have e : ∀ a, ∀ ζ ∈ l a, j (Function.invFun j ζ) = ζ := fun a ζ hζ =>
    Function.invFun_eq (hj (Set.mem_iUnion.2 ⟨a, hζ⟩))
  refine ⟨K, inferInstance, inferInstance, f, j, fun a => ((l a).map (Function.invFun j)).sum, hf,
    fun a =>
    ⟨?_, _, by simpa using h1 a, fun ζ hζ => ?_, rfl⟩⟩
  · rw [map_multiset_sum, Multiset.map_map, ← h3]
    exact congrArg _ ((Multiset.map_congr rfl (e a)).trans (Multiset.map_id' _))
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hζ
    refine (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 ?_
    exact (e a y hy).symm ▸ h2 a y hy

private theorem height_bound_eval2_homogeneous (i : L →+* ℂ) {P : J → MvPolynomial (Option κ) L}
    {n l b B : ℕ}
    (left_kernel_of_one_minus_eps : Fintype.card J ≤ B) (hP : ∀ j, (P j).IsHomogeneous n)
    (hn : ∀ j, (P j).coeff (Finsupp.single none n) ≠ 0) (hl : ∀ j, (P j).support.card ≤ l)
    (hb : ∀ j d, is_sum_of_finite_order_roots b ((P j).coeff d)) {u : J → L} {w : κ → L} {t : ℂ}
    (h : ∀ j, eval₂ i (fun o => o.elim (i (u j)) fun k => t * i (w k)) (P j) = 0) :
    logHeight u ≤ logHeight w + (l + b * B : ℕ) * finrank ℚ L := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  obtain ⟨j₀, sieve_bound⟩ := Function.ne_iff.1 hu
  let R : Polynomial L := eval₂ Polynomial.C
    (fun o => o.elim (Polynomial.C (u j₀)) fun k => Polynomial.X * Polynomial.C (w k)) (P j₀)
  have hR : ∀ s : ℂ, R.eval₂ i s = eval₂ i (fun o => o.elim (i (u j₀)) fun k =>
    s * i (w k)) (P j₀) := fun s => by
    rw [← Polynomial.coe_eval₂RingHom, eval₂_comp_left]
    congr 1
    · ext x
      simp
    · funext o
      cases o <;> simp only [Function.comp, Option.elim, map_mul, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C,
        Polynomial.eval₂_X]
  have h0 : R.eval₂ i 0 ≠ 0 := by
    rw [hR, ← eval_map]
    simp only [zero_mul]
    rw [eval_option_homogeneous ((hP j₀).map i), coeff_map]
    exact mul_ne_zero ((map_ne_zero i).2 (hn j₀)) (pow_ne_zero _ ((map_ne_zero i).2 sieve_bound))
  have ht : R.eval₂ i t = 0 := (hR t).trans (h j₀)
  obtain ⟨K, _, _, f, e, hf, he⟩ := lift_derivation_to_base i (Set.finite_singleton t) fun x hx =>
    ⟨R, fun h => h0 (by rw [h, Polynomial.eval₂_zero]), hx ▸ ht⟩
  obtain ⟨s, rfl⟩ := he rfl
  have hs : s ≠ 0 := fun h => h0 (by rwa [h, map_zero] at ht)
  refine log_height_transfer_inequality f ?_
  rw [← logHeight_smul_eq_logHeight (fun k => f (w k)) hs]
  refine log_height_bound_multivariable_power_series_bounds (P := fun j => map f (P j)) left_kernel_of_one_minus_eps (fun j => (hP j).map f)
    (fun j => by simpa [coeff_map] using hn j) (fun j =>
      (Finset.card_le_card (support_map_subset f _)).trans (hl j))
    (fun v j d => by simpa [coeff_map] using ((hb j d).map f).divisibility_absolute_value_bound v) fun j => e.injective ?_
  rw [map_zero, ← h j, eval_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext hf
  · funext o
    cases o <;> simp [hf]

end

theorem height_bound_eval_homogeneous {L κ J : Type} [Field L] [NumberField L] [Fintype κ] [Fintype J]
    (i : L →+* ℂ)
    {P : J → MvPolynomial (Option κ) ℂ} {n l b B : ℕ} (left_kernel_of_one_minus_eps : Fintype.card J ≤ B) (hP : ∀ j,
      (P j).IsHomogeneous n)
    (hn : ∀ j, (P j).coeff (Finsupp.single none n) ≠ 0) (hl : ∀ j, (P j).support.card ≤ l)
    (hb : ∀ j d, is_sum_of_finite_order_roots b ((P j).coeff d)) {u : J → L} {w : κ → L} {t : ℂ}
    (h : ∀ j, eval (fun o => o.elim (i (u j)) fun k => t * i (w k)) (P j) = 0) :
    logHeight u ≤ logHeight w + (l + b * B : ℕ) * finrank ℚ L := by
  classical
  obtain ⟨K, _, _, f, e, x, hf, hx⟩ :=
    ring_hom_factorization_derivation_valuation_restriction_tools_dup i (α := Σ j, (P j).support) (z := fun a => (P a.1).coeff a.2)
    fun a => hb a.1 a.2
  have lift : ∀ j, ∃ Q : MvPolynomial (Option κ) K, map e Q = P j := fun j =>
    mem_range_map_iff_coeffs_subset.2 fun c hc => by
      obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨_, (hx ⟨j, d, hd⟩).1⟩
  choose Q hQ using lift
  have hc : ∀ j d, e ((Q j).coeff d) = (P j).coeff d := fun j d => by rw [← hQ, coeff_map]
  refine log_height_transfer_inequality f (height_bound_eval2_homogeneous e (P := Q) (n := n) (t := t) left_kernel_of_one_minus_eps
    (fun j => .of_map e.injective (hQ j ▸ hP j)) (fun j h => hn j (by rw [← hc, h, map_zero]))
    (fun j => by rw [← support_map_of_injective _ e.injective, hQ]; exact hl j) (fun j d =>
      ?_) fun j => ?_)
  · by_cases hd : d ∈ (P j).support
    · rw [e.injective ((hc j d).trans (hx ⟨j, d, hd⟩).1.symm)]
      exact (hx ⟨j, d, hd⟩).2
    · rw [e.injective ((hc j d).trans ((notMem_support_iff.1 hd).trans (map_zero e).symm))]
      exact .zero_2
  · simp only [← eval_map, hQ, hf]
    exact h j

theorem option_homogeneous_implies_log_height_bound (h : option_homogeneous_property_multivariable_power_series_bounds_2) : log_height_bound_property_multivariable_power_series_bounds := by
  intro σ ι S κ J _ _ _ _ _ B X y f hκ left_kernel_of_one_minus_eps hy hf L _ _ i u w p hp α β hα hu hw
  have hτ : Fintype.card (Option κ) ≤ B + 1 := by simpa using hκ
  choose G h1 h2 h3 using fun j => h σ ι S κ B X y (f j) hy (hf j)
  choose Q ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2 using fun j => X.system_homogeneous_poly_nonzero_coeff ⟨p, hp⟩ (fun o : Option κ =>
    o.elim (f j) y) hτ
    (P := G j) (h1 j) (h3 j) (e := Finsupp.single none (complexity_bound_B B)) (h2 j)
  rw [auxiliary_height_coefficient]
  refine height_bound_eval_homogeneous i (t := β / α) left_kernel_of_one_minus_eps ceiling_quotient_formula degree_formula_local_embedding_approximation (fun j =>
    mv_poly_support_card_bound_height_and_support_cardinality_bounds hτ (ceiling_quotient_formula j)) unit_shift_lemma fun j => ?_
  refine mul_left_cancel₀ (pow_ne_zero (complexity_bound_B B) hα) ?_
  rw [← eval_homogeneous_scaling_polynomial_separation_degree (ceiling_quotient_formula j), mul_zero, ← pair_four_eq_neg_2 j p hp]
  refine congrArg (fun x => eval x (Q j)) (funext fun o => ?_)
  cases o with
  | none => exact (congrFun hu j).symm
  | some k =>
    refine Eq.trans ?_ (congrFun hw k).symm
    simp only [Option.elim, Pi.smul_apply, Function.comp, smul_eq_mul]
    field_simp

theorem auxiliary_height_coefficient_computable : Computable auxiliary_height_coefficient := by
  have hD : Computable complexity_bound_B := by
    unfold complexity_bound_B
    fun_prop
  have hL : ∀ D : ℕ → ℕ, Computable D → Computable fun B => (D B + 1) ^ (B + 1) :=
    fun D _ => by fun_prop
  have hS : ∀ D E : ℕ → ℕ, Computable D → Computable E → Computable fun B =>
      E B + (2 * (B ^ 2 * D B + 2) ^ (2 * B * D B) * (E B + 1)) ^ 3 ^ E B * B :=
        fun D E _ _ => by fun_prop
  exact hS _ _ hD (hL _ hD)

end multivariable_power_series_bounds

end
