import Proofs.fraction_ring_embedding_valuation

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Polynomial

variable {K L Γ R : Type} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ] [CommRing R]

section op
variable (δ : Derivation ℤ L L) {Λ : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {v : Valuation L Γ}

theorem aeval_linear_poly_action (p : ℕ × ℕ) (a : L) : aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (C (p.1 : ℤ) * X - C (p.2 : ℤ)) a = p.1 * δ a - p.2 * a := by simp
theorem empty_set_transcendence_valuation_bounds (a : L) : prod_linear_derivation_polynomial δ ∅ a = a := by simp [prod_linear_derivation_polynomial]
theorem insert_recursion_transcendence_valuation_bounds (hp : p ∉ Λ) (a : L) : prod_linear_derivation_polynomial δ (insert p Λ) a = p.1 * δ (prod_linear_derivation_polynomial δ Λ a) - p.2 * prod_linear_derivation_polynomial δ Λ a := by
  rw [← aeval_linear_poly_action, prod_linear_derivation_polynomial, Finset.prod_insert hp, map_mul]; rfl
theorem insert_commute (hp : p ∉ Λ) (a : L) : prod_linear_derivation_polynomial δ (insert p Λ) a = prod_linear_derivation_polynomial δ Λ (p.1 * δ a - p.2 * a) := by
  rw [← aeval_linear_poly_action, prod_linear_derivation_polynomial, Finset.prod_insert hp, mul_comm, map_mul]; rfl
theorem closed_set_under_delta_combination (S : L → Prop) (h : ∀ a (e m : ℕ), S a → S (e * δ a - m * a)) (Λ : Finset (ℕ × ℕ)) {a : L}
    (ha : S a) : S (prod_linear_derivation_polynomial δ Λ a) := by
  induction Λ using Finset.induction_on with
  | empty => rwa [empty_set_transcendence_valuation_bounds]
  | insert p Λ hp ih => rw [insert_recursion_transcendence_valuation_bounds δ hp]; exact h _ _ _ ih
theorem operator_commutes_with_kernel_multiplication {c : L} (hc : δ c = 0) (Λ : Finset (ℕ × ℕ)) (a : L) : prod_linear_derivation_polynomial δ Λ (c * a) = c * prod_linear_derivation_polynomial δ Λ a := by
  induction Λ using Finset.induction_on with
  | empty => rw [empty_set_transcendence_valuation_bounds, empty_set_transcendence_valuation_bounds]
  | insert p Λ hp ih => rw [insert_recursion_transcendence_valuation_bounds δ hp, insert_recursion_transcendence_valuation_bounds δ hp, ih, δ.leibniz, hc, smul_zero, smul_eq_mul]; ring
theorem operator_equivariance (g : L ≃ₐ[K] L) (hg : ∀ a, δ (g a) = g (δ a)) (Λ : Finset (ℕ × ℕ)) (a : L) :
    prod_linear_derivation_polynomial δ Λ (g a) = g (prod_linear_derivation_polynomial δ Λ a) := by
  induction Λ using Finset.induction_on with
  | empty => rw [empty_set_transcendence_valuation_bounds, empty_set_transcendence_valuation_bounds]
  | insert p Λ hp ih => simp only [insert_recursion_transcendence_valuation_bounds δ hp, ih, hg, map_sub, map_mul, map_natCast]
theorem valuation_natural_scalar_bound (v : Valuation L Γ) (n : ℕ) (a : L) : v (n * a) ≤ v a := by
  rw [v.map_mul]; exact mul_le_of_le_one_left' (valuation_nat_le_one_transcendence_valuation_bounds v n)
theorem valuation_operator_bound (hL : ∀ a, v (δ a) ≤ v a) (Λ : Finset (ℕ × ℕ)) (a : L) : v (prod_linear_derivation_polynomial δ Λ a) ≤ v a :=
  closed_set_under_delta_combination δ (fun x => v x ≤ v a) (fun x e m hx => v.map_sub_le ((valuation_natural_scalar_bound v e _).trans ((hL x).trans hx))
    ((valuation_natural_scalar_bound v m _).trans hx)) Λ le_rfl

def relation_module (N k : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.range (N * k)).filter fun p => p.2 < p.1 * k
theorem index_set_membership {N k e m : ℕ} : (e, m) ∈ relation_module N k ↔ 1 ≤ e ∧ e ≤ N ∧ m < e * k := by
  simp only [relation_module, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.trans_le (Nat.mul_le_mul_right k h.2.1)⟩, h.2.2⟩⟩
theorem index_set_card_bound (N k : ℕ) : (relation_module N k).card ≤ N * (N * k) := by
  refine (Finset.card_filter_le _ _).trans ?_; simp

theorem uniformizer_structure.lift_operator [Algebra.IsAlgebraic K L] {q : K} (h : uniformizer_structure v q) (hz : δ (algebraMap K L q) = algebraMap K L q)
    (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1) (S : L → Prop)
    (hS : ∀ a (e m : ℕ), S a → S (e * δ a - m * a)) {N : ℕ} (hN : ∀ a, S a → (minpoly K a).natDegree ≤ N) (k : ℕ)
    {a : L} (ha : S a) (h1 : v a ≤ 1) : v (prod_linear_derivation_polynomial δ (relation_module N k) a) ≤ v (algebraMap K L q) ^ k := by
  set z := algebraMap K L q
  have norm_nonneg_z : z ≠ 0 := (_root_.map_ne_zero _).2 h.ne
  have key : ∀ (Λ : Finset (ℕ × ℕ)) (a : L), S a → v a ≤ 1 →
      (∀ p ∈ relation_module N k, v z ^ p.2 ≤ v a ^ p.1 → p ∈ Λ) → v (prod_linear_derivation_polynomial δ Λ a) ≤ v z ^ k := by
    intro Λ
    induction Λ using Finset.strongInductionOn with
    | _ Λ ih =>
      intro a ha h1 hΛ
      by_cases hk : v a ≤ v z ^ k
      · exact (valuation_operator_bound δ hL Λ a).trans hk
      have h0 : a ≠ 0 := by rintro rfl; simp at hk
      obtain ⟨e, m, he, coroot_commutes_with_other_e, hm⟩ := h.to_fin_conversion (Algebra.IsIntegral.isIntegral a) h0
      have hm0 : 0 ≤ m := (zpow_le_one_iff_right_of_lt_one₀ h.to_nat_primrec h.lt).1 (hm ▸ pow_le_one₀ zero_le h1)
      have hs := congrArg v (derivation_power_ratio_identity δ h0 norm_nonneg_z e m)
      have hu := valuation_power_ratio_eq_one norm_nonneg_z hm
      lift m to ℕ using hm0
      rw [v.map_mul, v.map_mul _ (_ - _), hu, one_mul, hz, div_self norm_nonneg_z, mul_one, Int.cast_natCast] at hs
      rw [zpow_natCast] at hm
      have hlt : v (e * δ a - m * a) < v a := by
        rw [← hs]; exact mul_lt_of_lt_one_left (zero_lt_iff.2 (v.ne_zero_iff.2 h0)) (hL' _ hu.le)
      have main_conjunction_third_group_holds : m < e * k := by
        have := pow_lt_pow_left₀ (not_le.1 hk) zero_le (show e ≠ 0 by omega)
        rw [hm, ← pow_mul, mul_comm] at this
        exact (pow_lt_pow_iff_right_of_lt_one₀ h.to_nat_primrec h.lt).1 this
      have hp : (e, m) ∈ Λ := hΛ _ (index_set_membership.2 ⟨he, coroot_commutes_with_other_e.trans (hN a ha), main_conjunction_third_group_holds⟩) hm.ge
      rw [← Finset.insert_erase hp, insert_commute δ (Finset.notMem_erase _ _)]
      refine ih _ (Finset.erase_ssubset hp) _ (hS a e m ha) (hlt.le.trans h1) fun p hp' l =>
        Finset.mem_erase.2 ⟨?_, hΛ p hp' (l.trans (pow_le_pow_left' hlt.le _))⟩
      rintro rfl
      exact absurd (pow_lt_pow_left₀ hlt zero_le (show e ≠ 0 by omega)) (not_lt.2 (hm ▸ l))
  exact key _ a ha h1 fun p hp _ => hp

theorem strict_valuation_inequality {z : L} (norm_nonneg_z : z ≠ 0) (hz : δ z = z) (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1)
    (k : ℕ) (Λ : Finset (ℕ × ℕ)) {s : L} (hs : v s ≤ v z ^ k) :
    v (prod_linear_derivation_polynomial δ Λ s - ((∏ p ∈ Λ, ((p.1 : ℤ) * k - p.2) : ℤ) : L) * s) < v z ^ k := by
  have hp0 : 0 < v z ^ k := pow_pos (zero_lt_iff.2 (v.ne_zero_iff.2 norm_nonneg_z)) k
  have null_space_span_bound_bounded_integral_element : δ (z ^ k) = k * z ^ k := by
    induction k with
    | zero => simp
    | succ k _ => rw [δ.leibniz_pow, hz]; simp [pow_succ]
  have step : ∀ x, v x ≤ v z ^ k → v (δ x - k * x) < v z ^ k := fun x hx => by
    obtain ⟨x', rfl⟩ : ∃ x', x = z ^ k * x' := ⟨x / z ^ k, by field_simp⟩
    rw [v.map_mul, v.map_pow] at hx
    have e : δ (z ^ k * x') - k * (z ^ k * x') = z ^ k * δ x' := by
      rw [δ.leibniz, null_space_span_bound_bounded_integral_element, smul_eq_mul, smul_eq_mul]; ring
    rw [e, v.map_mul, v.map_pow]
    exact mul_lt_of_lt_one_right hp0 (hL' _ ((mul_le_iff_le_one_right hp0).1 hx))
  induction Λ using Finset.induction_on with
  | empty => simpa [empty_set_transcendence_valuation_bounds] using hp0
  | insert p Λ hp ih =>
    rw [insert_recursion_transcendence_valuation_bounds δ hp, Finset.prod_insert hp, Int.cast_mul]
    set n : L := ((∏ p ∈ Λ, ((p.1 : ℤ) * k - p.2) : ℤ) : L)
    have e : p.1 * δ (prod_linear_derivation_polynomial δ Λ s) - p.2 * prod_linear_derivation_polynomial δ Λ s - (((p.1 : ℤ) * k - p.2 : ℤ) : L) * n * s =
        p.1 * (δ (prod_linear_derivation_polynomial δ Λ s) - k * prod_linear_derivation_polynomial δ Λ s) + (((p.1 : ℤ) * k - p.2 : ℤ) : L) * (prod_linear_derivation_polynomial δ Λ s - n * s) := by
      push_cast; ring
    rw [e]
    refine v.map_add_lt ((valuation_natural_scalar_bound v _ _).trans_lt (step _ ((valuation_operator_bound δ hL Λ s).trans hs))) ?_
    rw [v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_int_le_one_transcendence_valuation_bounds v _)) ih

theorem uniformizer_structure.cone_finite_set_vanishing {q : K} (h : uniformizer_structure v q) (hz : δ (algebraMap K L q) = algebraMap K L q)
    (hL : ∀ a, v (δ a) ≤ v a) (hL' : ∀ a, v a ≤ 1 → v (δ a) < 1) (N M : ℕ) {s : L} (h1 : v s ≤ 1) {b : K}
    (hb : v (s - algebraMap K L b) ≤ v (algebraMap K L q) ^ M)
    (hD : ∀ k < M, v (prod_linear_derivation_polynomial δ (relation_module N k) s) < v (algebraMap K L q) ^ k) : v s ≤ v (algebraMap K L q) ^ M := by
  set z := algebraMap K L q
  have norm_nonneg_z : z ≠ 0 := (_root_.map_ne_zero _).2 h.ne
  have key : ∀ k ≤ M, v s ≤ v z ^ k := by
    intro k
    induction k with
    | zero => intro _; rwa [pow_zero]
    | succ k ih =>
      intro hk
      have h2 := v.map_sub_lt (hD k hk) (strict_valuation_inequality δ norm_nonneg_z hz hL hL' k (relation_module N k) (ih (by omega)))
      rw [sub_sub_cancel, v.map_mul, valuation_int_le_one_valuation_gauss_sum_transcendence h.nat (Finset.prod_ne_zero_iff.2 fun p hp => by
        have := (index_set_membership (e := p.1) (m := p.2)).1 hp
        have h3 : (p.2 : ℤ) < p.1 * k := by exact_mod_cast this.2.2
        omega), one_mul] at h2
      have h3 : v (s - algebraMap K L b) ≤ v z ^ (k + 1) := hb.trans (pow_le_pow_of_le_one zero_le h.lt.le hk)
      have h4 := v.map_sub_lt h2 (h3.trans_lt (pow_lt_pow_right_of_lt_one₀ h.to_nat_primrec h.lt (Nat.lt_succ_self k)))
      rw [sub_sub_cancel] at h4
      have h5 : v (algebraMap K L b) ≤ v z ^ (k + 1) := by
        by_cases corollary_Q : b = 0
        · simp [corollary_Q]
        obtain ⟨m, hm⟩ := h.zp b corollary_Q
        rw [hm, ← zpow_natCast] at h4 ⊢
        have := (zpow_lt_zpow_iff_right_of_lt_one₀ h.to_nat_primrec h.lt).1 h4
        exact zpow_le_zpow_right_of_le_one₀ h.to_nat_primrec h.lt.le (by push_cast; omega)
      simpa using v.map_add_le h3 h5
  exact key M le_rfl
end op

section clear
variable {j : R →+* L} [IsAlgClosed L] [Algebra.IsAlgebraic K L] [IsDomain R] [UniqueFactorizationMonoid R]

theorem fraction_ring_embedding.clear (hF : fraction_ring_embedding K j) (hQ : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) {a : L} {w : R} (hw : w ≠ 0)
    (h : ∀ π, Prime π → ¬ π ∣ w → ∃ O, Over j π O ∧ ∀ g : L ≃ₐ[K] L, g a ∈ O) :
    ∃ n : ℕ, j.IsIntegralElem (j w ^ n * a) := by
  classical
  have ev : ∀ π ∈ (UniqueFactorizationMonoid.factors w).toFinset, ∀ᶠ n : ℕ in Filter.atTop, ∃ O, Over j π O ∧
      ∀ g : L ≃ₐ[K] L, g a * j π ^ n ∈ O := fun π hπ => by
    have hp := UniqueFactorizationMonoid.prime_of_factor π (Multiset.mem_toFinset.1 hπ)
    obtain ⟨O, hO⟩ := local_open_set_approximation_transcendence_valuation_bounds R L j π hF.inj hp
    obtain ⟨q, hq⟩ := hF.mem π
    have hd := hO.field_sum_sq_bound hF hp (fun n hn d => hp.not_isUnit (isUnit_of_dvd_unit d (hQ n hn))) hq
    refine ((Filter.eventually_all_finite ((minpoly K a).rootSet_finite L)).2 fun ρ _ => hd.galois_sum_norm_bound ρ).mono
      fun n hn => ⟨O, hO, fun g => ?_⟩
    rw [hq, ← O.valuation_le_one_iff]
    refine hn _ (mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩)
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset _).2 ev).exists
  refine ⟨n, hF.mem_doubling_criterion 0 1 (by simpa using j.isIntegralElem_map (x := 0)) fun π hπ _ => ?_⟩
  simp only [map_mul, map_pow, hF.equiv_of_same_kernel]
  by_cases d : π ∣ w
  · obtain ⟨π', h1, h2⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hw hπ.irreducible d
    obtain ⟨O, hO, hg⟩ := hn π' (Multiset.mem_toFinset.2 h1)
    obtain ⟨w', rfl⟩ := h2.symm.dvd.trans d
    refine ⟨O, hO.shift_assoc (UniqueFactorizationMonoid.prime_of_factor π' h1) hπ h2.dvd, fun g => ?_⟩
    have := mul_mem (hg g) (pow_mem (hO w').1 n)
    convert this using 1
    rw [map_mul]; ring
  · obtain ⟨O, hO, hg⟩ := h π hπ d
    exact ⟨O, hO, fun g => mul_mem (pow_mem (hO w).1 n) (hg g)⟩
end clear

theorem subst_scalar_commute {E ι : Type} [Field E] {v : Valuation L Γ} (h : ∀ n : ℕ, n ≠ 0 → v n = 1) [Finite ι] (S : E → Prop)
    (h0 : S 0) (hS : ∀ x y (m : ℕ), S x → S y → S (x - m * y)) (l : ι → E → L)
    (hl : ∀ i x y (m : ℕ), l i (x - m * y) = l i x - m * l i y) (h1 : ∀ i x, S x → v (l i x) ≤ 1) (B : Finset ι)
    (hB : ∀ i ∈ B, ∃ x, S x ∧ v (l i x) = 1) :
    ∃ y, S y ∧ (∀ i ∈ B, v (l i y) = 1) ∧ ∀ x, S x → ∃ m : ℕ, ∀ i ∈ B, v (l i (x - m * y)) = 1 := by
  classical
  have key : ∀ x y, S x → S y → ∃ m : ℕ, ∀ i, v (l i x) = 1 ∨ v (l i y) = 1 → v (l i (x - m * y)) = 1 := by
    intro x y hx hy
    obtain ⟨m, hm⟩ := exists_close_index (fun i m => v (l i y) = 1 ∧ v (l i x - m * l i y) < 1)
      fun i m m' a a' => unique_integer_multiple_mod_unit_valuation h a.1 a.2 a'.2
    refine ⟨m, fun i hi => ?_⟩
    rcases (h1 i y hy).eq_or_lt with e | e
    · exact (h1 i _ (hS x y m hx hy)).eq_or_lt.resolve_right fun a => hm i ⟨e, hl i x y m ▸ a⟩
    · have e' := hi.resolve_right e.ne
      rw [hl, v.map_sub_eq_of_lt_left (e' ▸ (valuation_natural_scalar_bound v m _).trans_lt e), e']
  have : ∃ y, S y ∧ ∀ i ∈ B, v (l i y) = 1 := by
    induction B using Finset.induction_on with
    | empty => exact ⟨0, h0, by simp⟩
    | insert i B _ ih =>
      obtain ⟨y, hy, a⟩ := ih fun k hk => hB k (Finset.mem_insert_of_mem hk)
      obtain ⟨x, hx, b⟩ := hB i (Finset.mem_insert_self _ _)
      obtain ⟨m, hm⟩ := key x y hx hy
      exact ⟨_, hS x y m hx hy, fun k hk => hm k ((Finset.mem_insert.1 hk).imp (fun e : k = i => e ▸ b) (a k))⟩
  obtain ⟨y, hy, a⟩ := this
  exact ⟨y, hy, a, fun x hx => (key x y hx hy).imp fun m hm i hi => hm i (.inr (a i hi))⟩

section section_block_2
variable [CharZero L] {σ : Type} {T : σ → L}

theorem subfield_membership_implies_property {j : R →+* L} (hj : Function.Injective j) (hm : ∀ x, j x ∈ kernel_sub T)
    (hT : ∀ i, T i ∈ Subfield.closure (Set.range j)) : fraction_ring_embedding (kernel_sub T) j := by
  refine ⟨hj, fun x => ⟨⟨_, hm x⟩, rfl⟩, fun b => ?_⟩
  have h1 : (b : L) ∈ Subfield.closure (Set.range j) :=
    (IntermediateField.adjoin_le_iff (T := (Subfield.closure (Set.range j)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q)).2 (Set.range_subset_iff.2 hT) b.2
  rw [Subfield.mem_closure_iff, ← RingHom.coe_range, Subring.closure_eq] at h1
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := h1
  by_cases hy : y = 0
  · refine ⟨0, 1, fun e => one_ne_zero (α := L) (by rw [← map_one j, e, map_zero]), ?_⟩
    change (b : L) * _ = _
    simp [← e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * _ = _
    rw [← e, div_mul_cancel₀ _ fun e' => hy (hj (e'.trans (map_zero j).symm))]

theorem algebraic_independence_implies_property (h : AlgebraicIndependent ℚ T) : fraction_ring_embedding (kernel_sub T) (eval_ring_hom_transcendence_valuation_bounds_3 T) :=
  subfield_membership_implies_property (alg_indep_injective h) (aeval_in_over_ring _ (mem_adjoin_range_T T)) fun i => Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩

theorem valuation_ring_element_in_valuation (h : AlgebraicIndependent ℚ T) {i : σ} {O : ValuationSubring L} (hO : Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X i) O) :
    uniformizer_structure O.valuation (⟨T i, mem_adjoin_range_T T i⟩ : kernel_sub T) :=
  hO.field_sum_sq_bound (algebraic_independence_implies_property h) MvPolynomial.X_prime (fun n hn d => by
    have := map_dvd MvPolynomial.constantCoeff d
    simp at this; exact hn this) (by simp)

theorem analytic_identity_on_manifold_assertion : single_lattice_bound := by
  intro n L _ _ _ T hT O a hO h0
  haveI := hT.isAlgebraic_field
  exact (valuation_ring_element_in_valuation hT.1 hO).to_fin_conversion (Algebra.IsIntegral.isIntegral a) h0

theorem Over.over_element_in_subring {O : ValuationSubring L} {π : MvPolynomial σ ℤ} (hO : Over (eval_ring_hom_transcendence_valuation_bounds_3 T) π O) {a : L} (h : a ∈ over_element_in_subring T) :
    a ∈ O := (int_independent_of_index _).1 (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 h) O fun x => (hO x).1

def real_span_lie (E : IntermediateField K L) (g : L ≃ₐ[K] L) : E →ₐ[K] L := (g : L →ₐ[K] L).comp E.val

theorem alg_closed_stability_under_map [IsAlgClosed L] [Algebra.IsAlgebraic (kernel_sub T) L] {E : IntermediateField (kernel_sub T) L} (ι : E →ₐ[kernel_sub T] L)
    {a : E} (h : (a : L) ∈ over_element_in_subring T) : ι a ∈ over_element_in_subring T := by
  obtain ⟨g, hg⟩ := embedding_extends_to_automorphism E ι
  rw [← hg]; exact ringHom_maps_adjoin (g : L →+* L) (alg_equiv_fixes_T g) h

theorem domination_galois_invariance_assertion : domination_galois_invariance := by
  intro n L _ _ _ T hT O O' sup_intermediate_field _ hO h_comap_bound
  classical
  haveI := hT.isAlgebraic_field
  have d := valuation_ring_element_in_valuation hT.1 hO
  have d' := valuation_ring_element_in_valuation hT.1 h_comap_bound
  by_contra hn
  have : ∀ ι : sup_intermediate_field →ₐ[kernel_sub T] L, ∃ s : sup_intermediate_field, (∀ σ : sup_intermediate_field →ₐ[kernel_sub T] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : sup_intermediate_field, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : sup_intermediate_field, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.reindex_T ι).valuation_equivalence_on_unit_ball (d'.reindex_T sup_intermediate_field.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := exists_integer_separating_valuations (K := kernel_sub T) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact valuation_nat_le_one_transcendence_valuation_bounds _ m)
    have e : (((a - m)⁻¹ : sup_intermediate_field) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (valuation_nat_le_one_transcendence_valuation_bounds _ m))
  choose s s1 s2 main_theorem_chain_2_main_implication_chains using this
  let x : sup_intermediate_field := ∏ i, s i
  set N := (minpoly (kernel_sub T) (x : L)).natDegree
  have h1 : (x : L) ^ N / T 0 ∈ O' := element_in_valuation_subring_if_minpoly_coeffs (K := kernel_sub T) O' fun i =>
    hO.equiv_centers (algebraic_independence_implies_property hT.1) MvPolynomial.X_prime h_comap_bound (taylor_coeff_in_submodule O.toSubring (fun g => by
      have l : O.valuation (real_span_lie sup_intermediate_field g x) < 1 := by
        simp only [x, map_prod]; exact product_strictly_less_than_one (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have sum_type_cardinality_bound := d.two_pow_q_le_C (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, alg_equiv_fixes_T, map_div₀, map_pow]
      exact div_le_one_of_le₀ sum_type_cardinality_bound zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => main_theorem_chain_2_main_implication_chains i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (show 0 < O'.valuation (T 0) from d'.to_nat_primrec)] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem prime_ideal_avoidance_with_integral_multiple_assertion : prime_ideal_avoidance_with_integral_multiple := by
  intro n L _ _ _ T hT O sup_intermediate_field _ 𝔪 f k h_ne_top_2 hO hf h
  classical
  haveI := hT.isAlgebraic_field
  have d := valuation_ring_element_in_valuation hT.1 hO
  have : ∀ ι : sup_intermediate_field →ₐ[kernel_sub T] L, ∃ (α : sup_intermediate_field) (h : (α : L) ∈ over_element_in_subring T), ⟨α, h⟩ ∉ 𝔪 ∧ ι α * ι f ∈ O := fun ι => by
    by_cases hι : ι f ∈ O
    · exact ⟨1, one_mem _, (Ideal.ne_top_iff_one _).1 h_ne_top_2.ne_top, by simpa using hι⟩
    have := mt (h ι) hι
    simp only [not_forall] at this
    obtain ⟨b, hb, l, hm⟩ := this
    set N := (minpoly (kernel_sub T) (ι b)).natDegree
    refine ⟨b ^ (N * k), pow_mem hb _, fun e => hm (h_ne_top_2.mem_of_pow_mem (N * k) e), ?_⟩
    have sum_type_cardinality_bound := d.two_pow_q_le_C (Algebra.IsIntegral.isIntegral _) l le_rfl
    obtain ⟨g, hg⟩ := embedding_extends_to_automorphism sup_intermediate_field ι
    have h3 := (O.valuation_le_one_iff _).2 (hO.over_element_in_subring (ringHom_maps_adjoin (g : L →+* L) (alg_equiv_fixes_T g) hf))
    rw [RingHom.coe_coe, map_mul, map_pow, alg_equiv_fixes_T, hg, map_mul, map_pow] at h3
    rw [← O.valuation_le_one_iff, map_mul, map_pow, map_pow, pow_mul]
    exact (mul_le_mul' (pow_le_pow_left' sum_type_cardinality_bound k) le_rfl).trans h3
  choose α a1 a2 a3 using this
  have hα : ((∏ i, α i : sup_intermediate_field) : L) ∈ over_element_in_subring T := by rw [IntermediateField.coe_prod]; exact prod_mem fun i _ => a1 i
  refine ⟨∏ i, α i, hα, fun e => ?_, mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ((algebraic_independence_implies_property hT.1).mem_doubling_criterion (MvPolynomial.X 0) k ?_ fun π hπ adjugate_times_eval =>
    ⟨O, hO.shift_assoc MvPolynomial.X_prime hπ adjugate_times_eval, fun g => ?_⟩)⟩
  · have e' : (⟨_, hα⟩ : over_element_in_subring T) = ∏ i, ⟨α i, a1 i⟩ := Subtype.ext (by simp)
    rw [e'] at e
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 e
    exact a2 i hi
  · rw [← mem_adjoin_iff_isIntegral_transcendence_valuation_bounds, adjoin_aeval_eq, MvPolynomial.aeval_X, mul_left_comm]; exact mul_mem hα hf
  · change real_span_lie sup_intermediate_field g ((∏ i, α i) * f) ∈ O
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (real_span_lie sup_intermediate_field g)), mul_assoc, map_mul, map_mul, map_prod]
    exact mul_mem (prod_mem fun i _ => hO.over_element_in_subring (alg_closed_stability_under_map _ (a1 i))) (a3 _)
end section_block_2

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
