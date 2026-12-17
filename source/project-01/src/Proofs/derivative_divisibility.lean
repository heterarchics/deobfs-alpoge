module
public import Proofs.bounded_integral_presentation
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.bounded_integral_presentation.finite_place_integrality

open MvPolynomial

section Derivative

variable {σ k : Type*} [Field k]

theorem pderiv_total_degree_bound_pderiv_degree_vanishing {p : MvPolynomial σ k} (i : σ) (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    have hm' : m + Finsupp.single i 1 ∈ p.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [coeff_pderiv] at hm
      exact left_ne_zero_of_mul hm
    have := le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp h)
  have hpos : 0 < p.totalDegree := lt_of_lt_of_le (Nat.succ_pos _) (key m₀ hm₀)
  rw [totalDegree, Finset.sup_lt_iff (by simpa using hpos)]
  exact fun m hm => key m hm

theorem prime_has_nonzero_partial_derivative_derivative_divisibility_integral [CharZero k] {p : MvPolynomial σ k} (hp : Prime p) :
    ∃ i, ¬p ∣ pderiv i p := by
  classical
  by_contra! h
  have hz : ∀ i, pderiv i p = 0 := fun i => by
    by_contra kernel_nonzero
    exact (totalDegree_le_of_dvd_of_isDomain (h i) kernel_nonzero).not_gt (pderiv_total_degree_bound_pderiv_degree_vanishing i kernel_nonzero)
  have hc : ∀ m : σ →₀ ℕ, m ≠ 0 → p.coeff m = 0 := by
    intro m hm
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h'
      exact hm (Finsupp.ext h')
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr hi
    have := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
    rw [hz i, tsub_add_cancel_of_le hle] at this
    have h5 : p.coeff m = 0 ∨ ((m i - 1 : ℕ) : k) + 1 = 0 := by simpa using this.symm
    exact h5.resolve_right (Nat.cast_add_one_ne_zero _)
  have h_map_algebra : p = C (p.coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with h0
    · rw [h0]
    · exact hc m (Ne.symm h0)
  apply hp.not_isUnit
  rw [h_map_algebra]
  refine (isUnit_iff_ne_zero.mpr ?_).map C
  intro h0
  rw [h0, map_zero] at h_map_algebra
  exact hp.ne_zero h_map_algebra

theorem divisibility_with_derivative {a D : MvPolynomial σ k} {n : ℕ} (i : σ) (h : D ∣ a ^ n) :
    D ∣ a * pderiv i D := by
  induction D using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ x hx => exact hx.dvd
  | h₃ D p _ hp ih =>
    obtain ⟨b, rfl⟩ := hp.dvd_of_dvd_pow (dvd_of_mul_right_dvd h)
    obtain ⟨c, hc⟩ := ih (dvd_of_mul_left_dvd h)
    exact ⟨b * pderiv i p + c, by rw [pderiv_mul]; linear_combination p * hc⟩

theorem prime_divisor_cancellation [CharZero k] {a D p : MvPolynomial σ k} (hD : D ≠ 0)
    (h : ∀ i, D ∣ a * pderiv i D) (hp : Prime p) (h_dvd_discr : p ∣ D) : p ∣ a := by
  obtain ⟨e, D', h_max_power, rfl⟩ := WfDvdMonoid.max_power_factor hD hp.irreducible
  obtain ⟨i, hi⟩ := prime_has_nonzero_partial_derivative_derivative_divisibility_integral hp
  cases e with
  | zero =>
    rw [pow_zero, one_mul] at h_dvd_discr
    exact absurd h_dvd_discr h_max_power
  | succ f =>
    have h1 := (dvd_mul_right (p ^ (f + 1)) D').trans (h i)
    have h3 : p ^ (f + 1) ∣ a * (p ^ (f + 1) * pderiv i D') := ⟨a * pderiv i D', by ring⟩
    have h2 : p ^ f * p ∣ p ^ f * (a * ((f + 1 : ℕ) : MvPolynomial σ k) * pderiv i p * D') := by
      rw [← pow_succ]
      convert dvd_sub h1 h3 using 1
      rw [pderiv_mul, pderiv_pow, Nat.add_sub_cancel]
      ring
    have h4 := (mul_dvd_mul_iff_left (pow_ne_zero f hp.ne_zero)).mp h2
    have hu : IsUnit ((f + 1 : ℕ) : MvPolynomial σ k) := by
      rw [← map_natCast (C : k →+* MvPolynomial σ k)]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero f))).map _
    rcases hp.dvd_or_dvd h4 with h5 | h5
    · rcases hp.dvd_or_dvd h5 with reduction_coordinate_height_dichotomy | reduction_coordinate_height_dichotomy
      · rcases hp.dvd_or_dvd reduction_coordinate_height_dichotomy with h7 | h7
        · exact h7
        · exact absurd (isUnit_of_dvd_unit h7 hu) hp.not_isUnit
      · exact absurd reduction_coordinate_height_dichotomy hi
    · exact absurd h5 h_max_power

theorem prime_divisors_imply_power_divisibility {a D : MvPolynomial σ k} (hD : D ≠ 0)
    (h : ∀ p, Prime p → p ∣ D → p ∣ a) : ∃ n, D ∣ a ^ n := by
  induction D using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hD
  | h₂ x hx => exact ⟨0, hx.dvd⟩
  | h₃ D p hD0 hp ih =>
    obtain ⟨n, hn⟩ := ih hD0 fun q hq hq_remaining => h q hq (dvd_mul_of_dvd_right hq_remaining p)
    exact ⟨n + 1, by rw [pow_succ']; exact mul_dvd_mul (h p hp (dvd_mul_right p D)) hn⟩

theorem derivative_divisibility_iff_power_divisibility [CharZero k] {a D : MvPolynomial σ k} (hD : D ≠ 0) :
    (∀ i, D ∣ a * pderiv i D) ↔ ∃ n, D ∣ a ^ n :=
  ⟨fun h => prime_divisors_imply_power_divisibility hD fun _ hp h_dvd_discr =>
      prime_divisor_cancellation hD h hp h_dvd_discr,
    fun ⟨_, hn⟩ i => divisibility_with_derivative i hn⟩

end Derivative

section Embeddings

variable {A K L E : Type*} [CommRing A] [Field K] [Algebra A K] [Field L] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E]

theorem integrally_closed_divisibility [IsIntegrallyClosed A] [IsFractionRing A K] {D a : A}
    (hD : D ≠ 0)
    (h : algebraMap A (integralClosure A E) a ∈ Ideal.span {algebraMap A (integralClosure A E) D}) :
    D ∣ a := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h
  have h_b_le_e : (b : E) * algebraMap A E D = algebraMap A E a := congrArg Subtype.val hb
  have prod_ne_zero_3 : algebraMap A K D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hD
  have hDE : algebraMap A E D ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A K E]
    exact (map_ne_zero _).mpr prod_ne_zero_3
  set q : K := algebraMap A K a / algebraMap A K D with hq
  have h_q_exists_9 : algebraMap K E q = b := by
    rw [hq, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← h_b_le_e,
      mul_div_cancel_right₀ _ hDE]
  have h_inv_ge_one : IsIntegral A q := by
    refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K E) (algebraMap K E).injective).mp ?_
    rw [IsScalarTower.coe_toAlgHom', h_q_exists_9]
    exact b.2
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_inv_ge_one
  refine ⟨c, IsFractionRing.injective A K ?_⟩
  rw [map_mul, hc, hq, mul_div_cancel₀ _ prod_ne_zero_3]

theorem integral_preserved_under_embedding {u : L}
    (hu : IsIntegral A u) (φ : L →ₐ[K] E) : IsIntegral A (φ u) :=
  hu.map (φ.restrictScalars A)

theorem trace_as_sum_of_conjugates [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    {u : L} (hu : IsIntegral A u) {a : A} (ha : algebraMap A K a = Algebra.trace K L u) :
    algebraMap A (integralClosure A E) a =
      ∑ φ : L →ₐ[K] E, (⟨φ u, integral_preserved_under_embedding hu φ⟩ : integralClosure A E) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  change algebraMap A E a = _
  rw [IsScalarTower.algebraMap_apply A K E, ha, trace_eq_sum_embeddings (E := E)]

variable (E) in
theorem trace_power_divisibility [IsIntegrallyClosed A] [IsFractionRing A K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E] {D : A} (hD : D ≠ 0)
    {w y : L} {n : ℕ} (hw : IsIntegral A w) (hy : IsIntegral A y) (h : w ^ n = algebraMap A L D * y)
    {a : A} (ha : algebraMap A K a = Algebra.trace K L w) :
    ∃ N, D ∣ a ^ N := by
  set I := Ideal.span {algebraMap A (integralClosure A E) D}
  have hφ : ∀ φ : L →ₐ[K] E,
      (⟨φ w, integral_preserved_under_embedding hw φ⟩ : integralClosure A E) ∈ I.radical := by
    intro φ
    refine ⟨n, Ideal.mem_span_singleton'.mpr ⟨⟨φ y, integral_preserved_under_embedding hy φ⟩, Subtype.ext ?_⟩⟩
    change φ y * algebraMap A E D = φ w ^ n
    have hcomm : φ (algebraMap A L D) = algebraMap A E D := (φ.restrictScalars A).commutes D
    rw [← map_pow, h, map_mul, hcomm, mul_comm]
  have hsum := I.radical.sum_mem fun φ (_ : φ ∈ Finset.univ) => hφ φ
  rw [← trace_as_sum_of_conjugates hw ha] at hsum
  obtain ⟨N, hN⟩ := hsum
  rw [← map_pow] at hN
  exact ⟨N, integrally_closed_divisibility (K := K) (E := E) hD hN⟩

variable (E) in
theorem integral_trace_divisibility_implies_power_divisibility [IsIntegrallyClosed A] [IsFractionRing A K] [Algebra ℚ A]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E] [Algebra L E]
    [IsScalarTower K L E] [IsScalarTower A L E] {D : A} (hD : D ≠ 0) {x : L} (hx : IsIntegral A x)
    (h : ∀ j, 0 < j → ∀ a : A, algebraMap A K a = Algebra.trace K L (x ^ j) → ∃ N, D ∣ a ^ N) :
    ∃ n, ∃ w : L, IsIntegral A w ∧ x ^ n = algebraMap A L D ^ 2 * w := by
  classical
  set B := integralClosure A E
  set I := Ideal.span {algebraMap A B D}
  let v : (L →ₐ[K] E) → B := fun φ => ⟨φ x, integral_preserved_under_embedding hx φ⟩
  have radical_sum : ∀ j, 0 < j → ∑ φ, v φ ^ j ∈ I.radical := by
    intro j hj
    obtain ⟨a, ha⟩ :=
      IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := K) (hx.pow j))
    obtain ⟨N, c, hc⟩ := h j hj a ha
    have hs : ∑ φ, v φ ^ j = algebraMap A B a := by
      rw [trace_as_sum_of_conjugates (hx.pow j) ha]
      refine Finset.sum_congr rfl fun φ _ => Subtype.ext ?_
      simp [v]
    rw [hs]
    refine ⟨N, Ideal.mem_span_singleton'.mpr ⟨algebraMap A B c, ?_⟩⟩
    rw [← map_pow, hc, map_mul, mul_comm]
  have hesymm : ∀ k, 0 < k → aeval v (esymm (L →ₐ[K] E) B k) ∈ I.radical := by
    intro k hk
    have fiber_product_construction := congrArg (aeval v) (MvPolynomial.mul_esymm_eq_sum (L →ₐ[K] E) B k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at fiber_product_construction
    have hku : IsUnit (k : B) := by
      have h_mul_le_mul_24 : IsUnit (k : A) := by
        rw [← map_natCast (algebraMap ℚ A)]
        exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hk.ne')).map _
      simpa using h_mul_le_mul_24.map (algebraMap A B)
    rw [← Ideal.unit_mul_mem_iff_mem _ hku, fiber_product_construction]
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ ?_)
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have norm_inv_two_rat_le_one : aeval v (psum (L →ₐ[K] E) B q.2) = ∑ φ, v φ ^ q.2 := by simp [psum]
    rw [norm_inv_two_rat_le_one]
    exact radical_sum _ (by omega)
  set σ₀ : L →ₐ[K] E := IsScalarTower.toAlgHom K L E
  set t := v σ₀
  set s := (Finset.univ : Finset (L →ₐ[K] E)).val.map v
  have H_product_rule := congrArg (Polynomial.eval t) (Multiset.prod_X_sub_X_eq_sum_esymm s)
  have house_zero_eq_zero_house_function_and_theta_polynomials : Polynomial.eval t (s.map fun r => Polynomial.X - Polynomial.C r).prod = 0 := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨σ₀, Finset.mem_univ_val _, by simp [t]⟩)
  have he0 : s.esymm 0 = 1 := by simp [Multiset.esymm]
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, Polynomial.eval_finsetSum, Finset.sum_range_succ'] at H_product_rule
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, he0, pow_zero, one_mul, Nat.sub_zero] at H_product_rule
  have htm : t ^ Multiset.card s ∈ I.radical := by
    rw [eq_neg_of_add_eq_zero_right H_product_rule.symm]
    refine I.radical.neg_mem (I.radical.sum_mem fun j _ => I.radical.mul_mem_left _
      (I.radical.mul_mem_right _ ?_))
    rw [show s.esymm (j + 1) = aeval v (esymm (L →ₐ[K] E) B (j + 1)) from
      (aeval_esymm_eq_multiset_esymm _ _ _ _).symm]
    exact hesymm _ j.succ_pos
  have ht : t ∈ I.radical := by
    have ht' : t ∈ I.radical.radical := ⟨_, htm⟩
    rwa [Ideal.radical_idem] at ht'
  obtain ⟨N, hN⟩ := ht
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hN
  have h_b_le_e : (b : E) * algebraMap A E D = algebraMap L E x ^ N := congrArg Subtype.val hb
  have hDL : algebraMap A L D ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A K L]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hD)
  have hDE : algebraMap A E D ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A L E]
    exact (map_ne_zero _).mpr hDL
  refine ⟨2 * N, x ^ (2 * N) / algebraMap A L D ^ 2, ?_, by field_simp⟩
  refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom A L E) (algebraMap L E).injective).mp ?_
  have heq : IsScalarTower.toAlgHom A L E (x ^ (2 * N) / algebraMap A L D ^ 2) =
      ((b ^ 2 : B) : E) := by
    rw [IsScalarTower.coe_toAlgHom', map_div₀, map_pow, map_pow, ← IsScalarTower.algebraMap_apply,
      pow_mul', ← h_b_le_e]
    push_cast
    field_simp
  rw [heq]
  exact (b ^ 2).2

end Embeddings

end bounded_height_framework_2.bounded_integral_presentation.finite_place_integrality

namespace bounded_height_framework_2.bounded_integral_presentation

open MvPolynomial finite_place_integrality

theorem trace_divisibility_criterion_bounded_integral_presentation_2 : trace_divisibility_criterion_bounded_integral_presentation_3 := by
  intro τ L _ _ _ _ _ _ O D hO hD hint x hx
  have : CharZero (FractionRing (MvPolynomial τ ℚ)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial τ ℚ) _)
  have h_comap_bound : ∀ u ∈ O, IsIntegral (MvPolynomial τ ℚ) u := fun u hu =>
    IsIntegral.of_mem_of_fg O hO u hu
  constructor
  · rintro ⟨-, n, y, hy, hxy⟩ z hz i
    have hxz := h_comap_bound _ (O.mul_mem hx hz)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (L := FractionRing (MvPolynomial τ ℚ)) hxz)
    obtain ⟨N, hN⟩ := trace_power_divisibility (AlgebraicClosure L) hD hxz
      (h_comap_bound _ (O.mul_mem hy (O.pow_mem hz n))) (n := n)
      (by rw [mul_pow, hxy, Algebra.smul_def, mul_assoc]) ha
    obtain ⟨c, hc⟩ := divisibility_with_derivative i hN
    exact ⟨c, by rw [← ha, ← map_mul, hc]⟩
  · intro h
    obtain ⟨n, w, hw, hxw⟩ := integral_trace_divisibility_implies_power_divisibility (AlgebraicClosure L) hD (h_comap_bound x hx)
      fun j hj a ha => by
        have hxj : x * x ^ (j - 1) = x ^ j := by
          rw [← pow_succ']
          congr 1
          omega
        refine (derivative_divisibility_iff_power_divisibility hD).mp fun i => ?_
        obtain ⟨c, hc⟩ := h _ (O.pow_mem hx (j - 1)) i
        rw [hxj] at hc
        exact ⟨c, IsFractionRing.injective (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ))
          (by rw [map_mul, ha]; exact hc)⟩
    refine ⟨hx, n, D • w, hint w hw, ?_⟩
    rw [hxw, Algebra.smul_def, Algebra.smul_def]
    ring

end bounded_height_framework_2.bounded_integral_presentation
