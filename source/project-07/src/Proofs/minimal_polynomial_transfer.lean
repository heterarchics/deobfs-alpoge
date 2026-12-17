module
public import Proofs.diophantine_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open Polynomial IntermediateField Module valuation_height_bounds_4.heights_valuations_kahler

variable {K : Type} [Field K] [Algebra ℚ K]

attribute [-instance] DivisionRing.toRatAlgebra

private lemma aeval_aeval_eval2_eq {Ω : Type} [Field Ω] [Algebra ℚ Ω] (x y : Ω) (p : ℚ[X][X]) :
    aevalAeval x y p = p.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] Ω).toRingHom y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [aevalAeval]

private lemma minpoly_uniqueness {P : ℚ[X][X]} {x y : K} (hm : entropy_axioms_full P x y)
    {R : ℚ[X][X]} (hR : R.natDegree < P.natDegree) (h : aevalAeval x y R = 0) : R = 0 := by
  by_contra kernel_nonzero
  let φ : ℚ[X] →+* ℚ⟮x⟯ := (aeval (AdjoinSimple.gen ℚ x)).toRingHom
  have h_phi_eval_eq : ∀ a, algebraMap ℚ⟮x⟯ K (φ a) = aeval x a := fun a => by
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    exact hm.transcendental ⟨a, ha0, by rw [← h_phi_eval_eq, ha, map_zero]⟩
  have hR' : R.map φ ≠ 0 := by rwa [Ne, Polynomial.map_eq_zero_iff hφ]
  have bounded_integral_power_and_root : aeval y (R.map φ) = 0 := by
    rw [aeval_def, eval₂_map, aeval_aeval_eval2_eq] at *
    convert h using 2
    exact RingHom.ext fun a => h_phi_eval_eq a
  have htop : ℚ⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := ℚ), adjoin_simple_adjoin_simple]
    exact hm.adjoin_eq
  have hint : IsIntegral ℚ⟮x⟯ y := (isAlgebraic_iff_isIntegral).mp ⟨_, hR', bounded_integral_power_and_root⟩
  have h1 : finrank ℚ⟮x⟯ K = (minpoly ℚ⟮x⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, finrank_top']
  have h2 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ⟮x⟯ y hR' bounded_integral_power_and_root)
  have h3 : (R.map φ).natDegree ≤ R.natDegree := natDegree_map_le
  rw [← hm.natDegree_eq] at h1
  omega

private lemma minpoly_annihilates {P : ℚ[X][X]} {x y : K} (hm : entropy_axioms_full P x y) : aevalAeval x y P = 0 := by
  rw [aeval_aeval_eval2_eq]; exact hm.root

private lemma minpoly_divisibility_transfer {P : ℚ[X][X]} {x y : K} (hm : entropy_axioms_full P x y) (hP : P.Monic) {H : ℚ[X][X]}
    (h : aevalAeval x y H = 0) {Ω : Type} [Field Ω] [Algebra ℚ Ω] {u v : Ω} (hP0 : aevalAeval u v P = 0) :
    aevalAeval u v H = 0 := by
  have hsplit := modByMonic_add_div H P
  have hP1 : P ≠ 1 := fun h1 => by simpa [h1] using hm.natDegree_pos
  have hR : H %ₘ P = 0 := by
    refine minpoly_uniqueness hm (natDegree_modByMonic_lt H hP hP1) ?_
    rw [← hsplit, map_add, map_mul, minpoly_annihilates hm, zero_mul, add_zero] at h
    exact h
  rw [← hsplit, hR, zero_add, map_mul, hP0, zero_mul]

private def weighted_sum_polynomial_diophantine_counting_height_bounds (g A : ℚ[X][X]) (B : ℚ[X]) (D : ℕ) : ℚ[X][X] :=
  ∑ i ∈ Finset.range (D + 1), C (g.coeff i) * A ^ i * C (B ^ (D - i))

private lemma weighted_sum_evaluation_identity {Ω : Type} [Field Ω] [Algebra ℚ Ω] (g A : ℚ[X][X]) (B : ℚ[X]) {D : ℕ}
    (hD : g.natDegree ≤ D) (u v : Ω) (hB : aeval u B ≠ 0) :
    aevalAeval u v (weighted_sum_polynomial_diophantine_counting_height_bounds g A B D) = aeval u B ^ D * aevalAeval u (aevalAeval u v A / aeval u B) g := by
  rw [aeval_aeval_eval2_eq u (aevalAeval u v A / aeval u B), eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD),
    Finset.mul_sum, weighted_sum_polynomial_diophantine_counting_height_bounds, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_mul, map_pow, aevalAeval_C, aevalAeval_C, map_pow, div_pow]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.add_sub_cancel' hi, pow_add, Nat.add_sub_cancel_left]
  field_simp

private lemma transfer {P : ℚ[X][X]} {x y : K} (hm : entropy_axioms_full P x y) (hP : P.Monic) {g G A : ℚ[X][X]} {B : ℚ[X]}
    {D : ℕ} (hD : g.natDegree ≤ D) (hB : aeval x B ≠ 0)
    (h : aevalAeval x (aevalAeval x y A / aeval x B) g = aevalAeval x y G)
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] {u v : Ω} (hP0 : aevalAeval u v P = 0) (h_bounded_3 : aeval u B ≠ 0) :
    aevalAeval u (aevalAeval u v A / aeval u B) g = aevalAeval u v G := by
  have key : ∀ {L : Type} [Field L] [Algebra ℚ L] (u v : L), aeval u B ≠ 0 →
      aevalAeval u v (weighted_sum_polynomial_diophantine_counting_height_bounds g A B D - G * C (B ^ D)) =
        aeval u B ^ D * (aevalAeval u (aevalAeval u v A / aeval u B) g - aevalAeval u v G) := by
    intro L _ _ u v hu
    rw [map_sub, weighted_sum_evaluation_identity g A B hD u v hu, map_mul, aevalAeval_C, map_pow]
    ring
  have h1 := minpoly_divisibility_transfer hm hP (H := weighted_sum_polynomial_diophantine_counting_height_bounds g A B D - G * C (B ^ D))
    (by rw [key x y hB, h, sub_self, mul_zero]) hP0
  rw [key u v h_bounded_3] at h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ h_bounded_3))

private def equiv_ratfunc_of_transcendental (t : K) (ht : Transcendental ℚ t) (htop : ℚ⟮t⟯ = ⊤) : RatFunc ℚ ≃ₐ[ℚ] K :=
  (RatFunc.algEquivOfTranscendental t ht).trans ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)

private lemma equiv_maps_polynomial_to_aeval (t : K) (ht : Transcendental ℚ t) (htop : ℚ⟮t⟯ = ⊤) (q : ℚ[X]) :
    equiv_ratfunc_of_transcendental t ht htop (algebraMap ℚ[X] (RatFunc ℚ) q) = aeval t q := by
  simp [equiv_ratfunc_of_transcendental]

private lemma finrank_adjoin_eq_degree_diophantine_counting_height_bounds (e : RatFunc ℚ ≃ₐ[ℚ] K) (u : RatFunc ℚ) :
    finrank ℚ⟮e u⟯ K = max u.num.natDegree u.denom.natDegree := by
  rw [← RatFunc.finrank_eq_max_natDegree]
  have is_unit_preserved_under_ring_map : ℚ⟮u⟯.map e.toAlgHom = ℚ⟮e u⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let i : ℚ⟮u⟯ ≃+* ℚ⟮e u⟯ :=
    ((IntermediateField.equivMap ℚ⟮u⟯ e.toAlgHom).trans (IntermediateField.equivOfEq is_unit_preserved_under_ring_map)).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (by ext a; rfl)).symm

private lemma algebra_map_laurent_series_eq_single (c : ℚ) : algebraMap ℚ (LaurentSeries ℚ) c = HahnSeries.single 0 c := by
  rw [show algebraMap ℚ (LaurentSeries ℚ) c = HahnSeries.C c by simp, HahnSeries.C_apply]

private lemma order_top_of_algebra_map_nonzero {c : ℚ} (hc : c ≠ 0) : (algebraMap ℚ (LaurentSeries ℚ) c).orderTop = 0 := by
  rw [algebra_map_laurent_series_eq_single]
  exact HahnSeries.orderTop_single hc

private lemma order_top_aeval_neg_degree {σ : LaurentSeries ℚ} (hσ : σ.orderTop = ((-1 : ℤ) : WithTop ℤ)) (q : ℚ[X])
    (hq : q ≠ 0) : (aeval σ q).orderTop = ((-(q.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  induction h : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ m ih =>
  have hlead : (aeval σ (C q.leadingCoeff * X ^ q.natDegree)).orderTop = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_mul, map_pow, aeval_C, aeval_X, ← HahnSeries.addVal_apply, AddValuation.map_mul,
      AddValuation.map_pow, HahnSeries.addVal_apply, HahnSeries.addVal_apply,
      order_top_of_algebra_map_nonzero (leadingCoeff_ne_zero.mpr hq), hσ, h, zero_add, ← WithTop.coe_nsmul]
    simp
  have hsplit : aeval σ q = aeval σ q.eraseLead + aeval σ (C q.leadingCoeff * X ^ q.natDegree) := by
    rw [← map_add, eraseLead_add_C_mul_X_pow]
  rcases eq_or_ne q.eraseLead 0 with he | he
  · rw [hsplit, he, map_zero, zero_add, hlead]
  · have hlt := (eraseLead_natDegree_lt_or_eraseLead_eq_zero q).resolve_right he
    rw [h] at hlt
    rw [hsplit, add_comm, HahnSeries.orderTop_add_eq_left, hlead]
    rw [hlead, ih _ hlt _ he rfl, WithTop.coe_lt_coe]
    omega

private lemma degree_bound_from_laurent_order {ι : K →ₐ[ℚ] LaurentSeries ℚ} {x s : K} (hx : 0 ≤ (ι x).orderTop)
    (hs : (ι s).orderTop = ((-1 : ℤ) : WithTop ℤ)) {p r : ℚ[X]} (hp : p ≠ 0) (hr : r ≠ 0)
    (h : x * aeval s r = aeval s p) : p.natDegree ≤ r.natDegree := by
  have h1 := congrArg (fun u => (ι u).orderTop) h
  simp only [map_mul, ← aeval_algHom_apply] at h1
  rw [← HahnSeries.addVal_apply, AddValuation.map_mul, HahnSeries.addVal_apply, HahnSeries.addVal_apply,
    order_top_aeval_neg_degree hs r hr, order_top_aeval_neg_degree hs p hp] at h1
  induction h2 : (ι x).orderTop using WithTop.recTopCoe with
  | top => rw [h2, WithTop.top_add] at h1; exact absurd h1 WithTop.top_ne_coe
  | coe k =>
    rw [h2] at h1 hx
    rw [← WithTop.coe_add, WithTop.coe_inj] at h1
    rw [WithTop.coe_nonneg] at hx
    omega

private lemma order_nonneg_from_condition {ι : K →ₐ[ℚ] LaurentSeries ℚ} {x y : K} {x₀ y₀ : ℚ}
    (hb : hensel_lift_condition_diophantine_counting_height_bounds ι x y x₀ y₀) : 0 ≤ (ι x).orderTop := by
  have h : ι x = HahnSeries.single 1 1 + HahnSeries.single 0 x₀ := by
    rw [← hb.1, map_sub, AlgHom.commutes, algebra_map_laurent_series_eq_single, sub_add_cancel]
  rw [h, ← HahnSeries.addVal_apply]
  refine le_trans (le_min ?_ ?_) ((HahnSeries.addVal ℤ ℚ).map_add _ _)
  · rw [HahnSeries.addVal_apply]; exact le_trans (by norm_num) HahnSeries.orderTop_single_le
  · rw [HahnSeries.addVal_apply]; exact HahnSeries.orderTop_single_le

private lemma aeval_t_in_adjoin_t {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {s : K} (hs : s ∈ O)
    (q : ℚ[X]) : aeval s q ∈ O := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hO a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact mul_mem (hO a) (pow_mem hs _)

private lemma valuation_subring_divisibility {ι : K →ₐ[ℚ] LaurentSeries ℚ} {x y s : K} {x₀ y₀ : ℚ} (hb : hensel_lift_condition_diophantine_counting_height_bounds ι x y x₀ y₀)
    (hs1 : valuation_ring_order_condition ι 1 s) (pfaffian_as_determinant_of_submatrix : (ι s).order = -1) (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) :
    s * (x - algebraMap ℚ K x₀) ∈ O ∨ (x ∉ O ∧ s * (x - algebraMap ℚ K x₀) / x ^ 3 ∈ O) := by
  rcases hs1.2 O hO with h_remainder_6 | commutator_in_r
  · by_cases hf : s * (x - algebraMap ℚ K x₀) ∈ O
    · exact Or.inl hf
    have hx : x ∉ O := fun hx => hf (mul_mem h_remainder_6 (sub_mem hx (hO x₀)))
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ zero_mem O)
    have hxi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    refine Or.inr ⟨hx, ?_⟩
    have : s * (x - algebraMap ℚ K x₀) / x ^ 3 = s * (x⁻¹ ^ 2 - algebraMap ℚ K x₀ * x⁻¹ ^ 3) := by
      field_simp
    rw [this]
    exact mul_mem h_remainder_6 (sub_mem (pow_mem hxi _) (mul_mem (hO x₀) (pow_mem hxi _)))
  · left
    rw [commutator_in_r, map_mul, hb.1]
    have hs0 : ι s ≠ 0 := fun h0 => by rw [h0, HahnSeries.order_zero] at pfaffian_as_determinant_of_submatrix; exact absurd pfaffian_as_determinant_of_submatrix (by norm_num)
    rw [HahnSeries.order_mul_of_ne_zero, pfaffian_as_determinant_of_submatrix, HahnSeries.order_single one_ne_zero]
    · norm_num
    · refine mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hs0) ?_
      rw [HahnSeries.leadingCoeff_ne_zero]; exact HahnSeries.single_ne_zero one_ne_zero

private lemma inverse_in_valuation_subring_diophantine_counting_height_bounds {x s : K} {a : ℚ} {p : ℚ[X]} {m : ℕ} (hm : 1 ≤ m) (hpa : p.eval a ≠ 0)
    (h : x * (s - algebraMap ℚ K a) ^ m = aeval s p) (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) :
    (s - algebraMap ℚ K a)⁻¹ ∈ O ∨ (x ∉ O ∧ (s - algebraMap ℚ K a)⁻¹ / x ^ 3 ∈ O) := by
  set w := s - algebraMap ℚ K a with hw
  by_cases hwi : w⁻¹ ∈ O
  · exact Or.inl hwi
  right
  set v := O.valuation
  have hw0 : w ≠ 0 := fun h0 => hwi (by rw [h0, inv_zero]; exact zero_mem O)
  have h_w_bound_2 : w ∈ O := (O.mem_or_inv_mem w).resolve_right hwi
  have h_remainder_6 : s ∈ O := by
    have := add_mem h_w_bound_2 (hO a); rwa [hw, sub_add_cancel] at this
  have hvw : v w < 1 := by
    refine lt_of_not_ge fun h1 => hwi ?_
    rw [← O.valuation_le_one_iff, map_inv₀]
    exact (inv_le_one₀ (lt_of_lt_of_le zero_lt_one h1)).mpr h1
  have hvc : v (algebraMap ℚ K (p.eval a)) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).mpr (hO _)) ?_
    have h2 := (O.valuation_le_one_iff _).mpr (hO (p.eval a)⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have hpos : 0 < v (algebraMap ℚ K (p.eval a)) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff, _root_.map_ne_zero]; exact hpa
    exact (inv_le_one₀ hpos).mp h2
  have hps : v (aeval s p) = 1 := by
    have log_height_division_bound := modByMonic_add_div p (X - C a)
    rw [modByMonic_X_sub_C_eq_C_eval] at log_height_division_bound
    have hlt : v (w * aeval s (p /ₘ (X - C a))) < v (algebraMap ℚ K (p.eval a)) := by
      rw [map_mul, hvc]
      exact mul_lt_one_of_lt_of_le hvw ((O.valuation_le_one_iff _).mpr (aeval_t_in_adjoin_t hO h_remainder_6 _))
    rw [← log_height_division_bound, map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, ← hw,
      Valuation.map_add_eq_of_lt_left _ hlt, hvc]
  have hx : v x * v w ^ m = 1 := by rw [← map_pow, ← map_mul, h, hps]
  have v_ne_zero : v w ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hw0
  have hxv : v x = (v w ^ m)⁻¹ := eq_inv_of_mul_eq_one_left hx
  refine ⟨fun h_x_ne_zero => ?_, ?_⟩
  · have h1 : v x ≤ 1 := (O.valuation_le_one_iff _).mpr h_x_ne_zero
    have h2 : v w ^ m < 1 := pow_lt_one₀ zero_le hvw (by omega)
    have := lt_of_le_of_lt (mul_le_of_le_one_left zero_le h1) h2
    rw [hx] at this; exact lt_irrefl _ this
  · rw [← O.valuation_le_one_iff, map_div₀, map_inv₀, map_pow, hxv, inv_pow, div_inv_eq_mul, ← pow_mul]
    obtain ⟨k, hk⟩ : ∃ k, m * 3 = k + 1 := ⟨m * 3 - 1, by omega⟩
    rw [hk, pow_succ]
    show (v w)⁻¹ * (v w ^ k * v w) ≤ 1
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ v_ne_zero, mul_one]
    exact pow_le_one₀ zero_le hvw.le

private lemma degree_bound_from_root {F : ℚ[X][X]} (hF : F.Monic) (hd : 0 < F.natDegree) {D : ℕ}
    (hD : ∀ i, (F.coeff i).natDegree ≤ D) {q : ℚ[X]} (h : F.eval q = 0) : q.natDegree ≤ D := by
  by_contra hlt
  push Not at hlt
  have hsum : F.eval q = ∑ i ∈ Finset.range F.natDegree, F.coeff i * q ^ i + q ^ F.natDegree := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hF.coeff_natDegree, one_mul]
  obtain ⟨M, hM⟩ : ∃ M, F.natDegree * q.natDegree = M := ⟨_, rfl⟩
  have hpos : 0 < M := hM ▸ Nat.mul_pos hd (by omega)
  have ideal_restriction_norm_bound : (∑ i ∈ Finset.range F.natDegree, F.coeff i * q ^ i).natDegree < (q ^ F.natDegree).natDegree := by
    rw [natDegree_pow, hM]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := M - 1) fun i hi => ?_) (by omega)
    have hi : i + 1 ≤ F.natDegree := Finset.mem_range.mp hi
    have h1 := Nat.mul_le_mul_right q.natDegree hi
    rw [add_mul, one_mul, hM] at h1
    refine (natDegree_mul_le).trans ?_
    have h2 := natDegree_pow_le (p := q) (n := i)
    have h3 := hD i
    omega
  rw [hsum] at h
  have h4 := natDegree_add_eq_right_of_natDegree_lt ideal_restriction_norm_bound
  rw [h, natDegree_zero, natDegree_pow, hM] at h4
  omega

private lemma aevalAeval_map_C_eq_aeval {Ω : Type} [Field Ω] [Algebra ℚ Ω] (u w : Ω) (p : ℚ[X]) :
    aevalAeval u w (p.map C) = aeval w p := by
  rw [aeval_aeval_eval2_eq, eval₂_map, aeval_def]
  congr 1
  ext c
  simp

private lemma degree_bound_main {P : ℚ[X][X]} {x y t : K} {n N : ℕ} (hm : entropy_axioms_full P x y) (hP : P.Monic)
    (total_coeff_degree : bounded_bivariate_polynomial P n) (htop : ℚ⟮t⟯ = ⊤) {A : ℚ[X][X]} {B : ℚ[X]} (hB0 : B ≠ 0) (hBN : B.natDegree ≤ N)
    (hA : aeval x B * t = aevalAeval x y A) {p : ℚ[X]} (hx : aeval t p = x) (hpn : p.natDegree ≤ n)
    (hN : n ≤ N) (hnN : n * n ≤ N) : rational_parametrization_of_curve P N := by
  have pred_trace := transcendental_aeval_iff.mp (hx ▸ hm.transcendental)
  set e := equiv_ratfunc_of_transcendental t pred_trace.1 htop
  have he : ∀ q, e (algebraMap ℚ[X] (RatFunc ℚ) q) = aeval t q := equiv_maps_polynomial_to_aeval t pred_trace.1 htop
  let ψ : ℚ[X] →+* ℚ[X] := (aeval p).toRingHom
  have hψ : ((e : RatFunc ℚ →+* K).comp (algebraMap ℚ[X] (RatFunc ℚ))).comp ψ =
      (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
    · simp [ψ, he, hx]
  have bounded_integral_power_and_root : (P.map ψ).eval₂ (algebraMap ℚ[X] (RatFunc ℚ)) (e.symm y) = 0 := by
    apply e.injective
    have := Polynomial.hom_eval₂ (P.map ψ) (algebraMap ℚ[X] (RatFunc ℚ)) (e : RatFunc ℚ →+* K) (e.symm y)
    rw [eval₂_map (g := (e : RatFunc ℚ →+* K).comp (algebraMap ℚ[X] (RatFunc ℚ))), hψ] at this
    rw [map_zero]
    refine this.trans ?_
    rw [show (e : RatFunc ℚ →+* K) (e.symm y) = y from e.apply_symm_apply y]
    exact hm.root
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨_, hP.map ψ, bounded_integral_power_and_root⟩
  have hy : aeval t q = y := by rw [← he, hq, AlgEquiv.apply_symm_apply]
  have chosen_property : (P.map ψ).eval q = 0 := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    rw [← eval₂_at_apply, hq, bounded_integral_power_and_root, map_zero]
  have ext_implies_cohomological_dimension_growth_bound : q.natDegree ≤ n * n := by
    refine degree_bound_from_root (hP.map ψ) (by rw [hP.natDegree_map]; exact hm.natDegree_pos) (fun i => ?_) chosen_property
    rw [coeff_map]
    show ((aeval p) (P.coeff i)).natDegree ≤ n * n
    rw [← comp_eq_aeval]
    exact natDegree_comp_le.trans (Nat.mul_le_mul (total_coeff_degree.2 i) hpn)
  have hb_ne_zero : aeval x B ≠ 0 := fun h => hm.transcendental ⟨B, hB0, h⟩
  have ht : t = aevalAeval x y A / aeval x B := by rw [← hA, mul_div_cancel_left₀ _ hb_ne_zero]
  have hp0 : 0 < p.natDegree := by
    by_contra h0
    push Not at h0
    apply pred_trace.2
    rw [eq_C_of_natDegree_le_zero h0, ← algebraMap_eq]
    exact isAlgebraic_algebraMap _
  refine ⟨A, B, p, q, hB0, hBN, hp0, hpn.trans hN, ext_implies_cohomological_dimension_growth_bound.trans hnN, fun Ω _ _ u v hP0 h_bounded_3 => ⟨?_, ?_⟩⟩
  · let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
    have := transfer hm hP (g := p.map C) (G := C X) natDegree_map_le hb_ne_zero
      (by rw [aevalAeval_map_C_eq_aeval, ← ht, hx, aevalAeval_X]) hP0 h_bounded_3
    rwa [aevalAeval_map_C_eq_aeval, aevalAeval_X] at this
  · let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
    have := transfer hm hP (g := q.map C) (G := X) natDegree_map_le hb_ne_zero
      (by rw [aevalAeval_map_C_eq_aeval, ← ht, hy, aevalAeval_Y]) hP0 h_bounded_3
    rwa [aevalAeval_map_C_eq_aeval, aevalAeval_Y] at this

private lemma irreducible_over_Q_is_linear_power {r : ℚ[X]} (hr : r.Monic) (h1 : 1 ≤ r.natDegree)
    (h : ¬ ∃ α β : AlgebraicClosure ℚ, α ≠ β ∧ (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot α ∧
      (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot β) : ∃ a : ℚ, r = (X - C a) ^ r.natDegree := by
  set φ := algebraMap ℚ (AlgebraicClosure ℚ)
  set R := r.map φ
  set m := r.natDegree
  have hR : R.Monic := hr.map φ
  have total_coeff_degree : R.natDegree = m := hr.natDegree_map φ
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root R (by rw [degree_eq_natDegree hR.ne_zero, total_coeff_degree]; exact_mod_cast (by omega))
  have cubic_diophantine_bound_for_helper_fn : ∀ b ∈ R.roots, b = α := fun b hb => by
    by_contra kernel_nonzero
    exact h ⟨b, α, kernel_nonzero, (mem_roots hR.ne_zero).mp hb, hα⟩
  have hroots : R.roots = Multiset.replicate m α :=
    Multiset.eq_replicate.mpr ⟨IsAlgClosed.card_roots_eq_natDegree.trans total_coeff_degree, cubic_diophantine_bound_for_helper_fn⟩
  have r_expression : R = (X - C α) ^ m := by
    have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hR IsAlgClosed.card_roots_eq_natDegree
    rw [hroots, Multiset.map_replicate, Multiset.prod_replicate] at this
    exact this.symm
  have hcoeff := congrArg (fun F => F.coeff (m - 1)) r_expression
  simp only [R, coeff_map, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow] at hcoeff
  rw [show m - (m - 1) = 1 by omega, pow_one, Nat.choose_symm (by omega), Nat.choose_one_right] at hcoeff
  have hm0 : (m : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα' : α = φ (-(r.coeff (m - 1)) / m) := by
    rw [map_div₀, map_neg, map_natCast, hcoeff]
    field_simp
  refine ⟨-(r.coeff (m - 1)) / m, Polynomial.map_injective φ φ.injective ?_⟩
  change R = _
  rw [r_expression, hα', Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]

private lemma transcendental_coprime_bound {P : ℚ[X][X]} {x y s : K} {N : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (hm : entropy_axioms_full P x y)
    (hP : P.Monic) (hT : bounded_height_rational_points P J T) (hs : Transcendental ℚ s) {A : ℚ[X][X]} {B : ℚ[X]}
    (hA : A.natDegree < P.natDegree) (h_chart_def : ∀ i, (A.coeff i).natDegree ≤ N) (hB0 : B ≠ 0) (hBN : B.natDegree ≤ N)
    (hAB : aeval x B * s = aevalAeval x y A) {p r : ℚ[X]} (hxr : x * aeval s r = aeval s p)
    (hcop : IsCoprime p r) (h_prime_contains : p.natDegree ≤ N) (hrN : r.natDegree ≤ N) {α β : AlgebraicClosure ℚ}
    (hαβ : α ≠ β) (hα : (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot α)
    (hβ : (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot β) :
    quadratic_factorization_of_rational_function (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree N T := by
  set φ := algebraMap ℚ (AlgebraicClosure ℚ)
  set R := r.map φ
  set Q := R /ₘ (X - C α)
  have rational_submodule_ext : R = (X - C α) * Q := (mul_divByMonic_eq_iff_isRoot.mpr hα).symm
  have h_coeff_norm : Q.IsRoot β := by
    have := hβ
    rw [rational_submodule_ext, IsRoot, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hαβ.symm)
  set r₁ := Q /ₘ (X - C β)
  have h_one_le_gr : Q = (X - C β) * r₁ := (mul_divByMonic_eq_iff_isRoot.mpr h_coeff_norm).symm
  have hp_ne : ∀ γ, R.IsRoot γ → (p.map φ).eval γ ≠ 0 := by
    intro γ hγ h0
    obtain ⟨u, v, huv⟩ := hcop
    have := congrArg (fun w => (w.map φ).eval γ) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, Polynomial.map_one, eval_one] at this
    rw [h0, hγ.eq_zero, mul_zero, mul_zero, add_zero] at this
    exact zero_ne_one this
  have hb_ne_zero : aeval x B ≠ 0 := fun h => hm.transcendental ⟨B, hB0, h⟩
  have h_s_eq_ratio : s = aevalAeval x y A / aeval x B := by rw [← hAB, mul_div_cancel_left₀ _ hb_ne_zero]
  have hφ : Function.Injective φ := φ.injective
  refine ⟨A.map (mapRingHom φ), B.map φ, p.map φ, r₁, α, β, B.roots.toFinset.image fun q => ⌊q⌋,
    ⟨(natDegree_map_le).trans_lt hA, fun i => ?_, (Polynomial.map_ne_zero_iff hφ).mpr hB0,
      (natDegree_map_le).trans hBN, fun _ _ => trivial, fun _ => trivial⟩, fun c hc => ?_, hαβ, hp_ne α hα,
    hp_ne β hβ, (natDegree_map_le).trans h_prime_contains, ?_, trivial, trivial, fun _ => ⟨trivial, trivial⟩, ?_, ?_⟩
  · rw [coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (h_chart_def i)
  · have hb : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hB0
    have h1 := congrArg (fun F => (F.coeff 0).coeff B.natDegree) hc
    simp only [coeff_map, coe_mapRingHom, coeff_C_zero, coeff_C_mul] at h1
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (A.coeff 0).coeff B.natDegree / B.coeff B.natDegree := ⟨_, rfl⟩
    have hc' : c = φ c₀ := by
      rw [hc₀, map_div₀, h1, mul_div_cancel_right₀ _ ((map_ne_zero φ).mpr hb)]
    have hA' : A = C (C c₀ * B) := by
      apply Polynomial.map_injective (mapRingHom φ) (Polynomial.map_injective φ hφ)
      rw [hc, hc']
      simp [Polynomial.map_mul]
    apply hs
    refine ⟨X - C c₀, X_sub_C_ne_zero _, ?_⟩
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero]
    apply mul_left_cancel₀ hb_ne_zero
    rw [hAB, hA', aevalAeval_C, map_mul, aeval_C, mul_comm]
  · have h1 : r₁.natDegree ≤ R.natDegree := by
      rw [natDegree_divByMonic _ (monic_X_sub_C β), natDegree_divByMonic _ (monic_X_sub_C α)]; omega
    exact h1.trans (natDegree_map_le.trans hrN)
  · exact (Finset.card_image_le.trans (Multiset.toFinset_card_le _)).trans ((card_roots' B).trans hBN)
  intro z hz h_z_bounded
  have h_fiber_eq : B.eval (z 0 : ℚ) ≠ 0 := by
    intro h0
    apply h_z_bounded
    rw [Finset.mem_image]
    exact ⟨(z 0 : ℚ), Multiset.mem_toFinset.mpr ((mem_roots hB0).mpr h0), Int.floor_intCast _⟩
  have hb_cast_k : (B.map φ).eval (z 0 : AlgebraicClosure ℚ) = φ (B.eval (z 0 : ℚ)) := by
    rw [← map_intCast φ, eval_map, eval₂_at_apply]
  have complex_sign_to_zmod2 : valuation_apply_x (A.map (mapRingHom φ)) (B.map φ) z = φ (A.evalEval (z 0 : ℚ) (z 1 : ℚ) / B.eval (z 0 : ℚ)) := by
    rw [valuation_apply_x, hb_cast_k, map_div₀, ← map_mapRingHom_evalEval, map_intCast, map_intCast]
  refine ⟨by rw [hb_cast_k]; exact (map_ne_zero φ).mpr h_fiber_eq, ?_⟩
  have hP0 : aevalAeval (z 0 : ℚ) (z 1 : ℚ) P = 0 := by
    rw [coe_aevalAeval_eq_evalEval]; exact (hT z hz).2
  have hg : (C X * r.map C - p.map C).natDegree ≤ max p.natDegree r.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (le_max_right _ _))
    · exact natDegree_map_le.trans (le_max_left _ _)
  have key := transfer hm hP (g := C X * r.map C - p.map C) (G := 0) hg hb_ne_zero
    (by rw [← h_s_eq_ratio, map_sub, map_mul, aevalAeval_X, aevalAeval_map_C_eq_aeval, aevalAeval_map_C_eq_aeval, hxr, sub_self, map_zero])
    hP0 (by rw [coe_aeval_eq_eval]; exact h_fiber_eq)
  rw [map_sub, map_mul, aevalAeval_X, aevalAeval_map_C_eq_aeval, aevalAeval_map_C_eq_aeval, map_zero, sub_eq_zero,
    coe_aevalAeval_eq_evalEval] at key
  simp only [coe_aeval_eq_eval] at key
  have graded_eigenvector_fixed := congrArg φ key
  rw [map_mul, ← eval₂_at_apply, ← eval₂_at_apply, ← eval_map, ← eval_map, map_intCast] at graded_eigenvector_fixed
  have hR' : r.map φ = (X - C α) * ((X - C β) * r₁) := by rw [← h_one_le_gr]; exact rational_submodule_ext
  rw [complex_sign_to_zmod2, ← graded_eigenvector_fixed, hR']
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  ring

theorem ramification_case_main_result : ramification_case := by
  intro hfr K _ _ P x y x₀ y₀ ι n J T hP hm hc total_coeff_degree hb hT ⟨s, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation⟩
  have hd : P.natDegree ≤ n := total_coeff_degree.1
  have h3 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h4 : (n + 2) ^ 4 = (n + 2) ^ 3 * (n + 2) := pow_succ _ _
  have hN1 : (n + 2) ^ 3 + 1 ≤ (n + 2) ^ 4 := by rw [h4]; nlinarith
  have hN2 : n * n ≤ (n + 2) ^ 4 := by
    have : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
    rw [h4, this]; nlinarith
  have h_scaled_bound_6 : n ≤ (n + 2) ^ 4 := by nlinarith
  have hs0 : ι s ≠ 0 := fun h0 => by rw [h0, HahnSeries.order_zero] at pfaffian_as_determinant_of_submatrix; exact absurd pfaffian_as_determinant_of_submatrix (by norm_num)
  have h_mul_le_11 : (ι s).orderTop = ((-1 : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs0, pfaffian_as_determinant_of_submatrix]
  have hst : Transcendental ℚ s := by
    intro halg
    apply hm.transcendental
    have h1 := IntermediateField.adjoin.finiteDimensional halg.isIntegral
    rw [h_unit_valuation] at h1
    have : FiniteDimensional ℚ K := (IntermediateField.topEquiv (F := ℚ) (E := K)).toLinearEquiv.finiteDimensional
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hx0 : x ≠ 0 := fun h0 => hm.transcendental (h0 ▸ isAlgebraic_zero)
  set e := equiv_ratfunc_of_transcendental s hst h_unit_valuation
  have hxf : e (e.symm x) = x := e.apply_symm_apply x
  set p := (e.symm x).num
  set r := (e.symm x).denom
  have hr0 : r ≠ 0 := (e.symm x).denom_ne_zero
  have hrs : aeval s r ≠ 0 := fun h => hst ⟨_, hr0, h⟩
  have hxr : x * aeval s r = aeval s p := by
    have := congrArg e (RatFunc.num_div_denom (e.symm x))
    rw [map_div₀, equiv_maps_polynomial_to_aeval, equiv_maps_polynomial_to_aeval, hxf] at this
    rw [← this, div_mul_cancel₀ _ hrs]
  have hmax : max p.natDegree r.natDegree = P.natDegree := by
    rw [← finrank_adjoin_eq_degree_diophantine_counting_height_bounds e (e.symm x), hxf, hm.natDegree_eq]
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hxr
    exact mul_ne_zero hx0 hrs hxr
  have hpr : p.natDegree ≤ r.natDegree :=
    degree_bound_from_laurent_order (order_nonneg_from_condition hb) h_mul_le_11 hp0 hr0 hxr
  obtain ⟨A, B, fraction_surj, hAB⟩ := hfr K P x y (s * (x - algebraMap ℚ K x₀)) n hP hm hc total_coeff_degree (valuation_subring_divisibility hb hs1 pfaffian_as_determinant_of_submatrix)
  by_cases h2 : ∃ α β : AlgebraicClosure ℚ, α ≠ β ∧ (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot α ∧
      (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot β
  · obtain ⟨α, β, hαβ, hα, hβ⟩ := h2
    right; left
    have hBN : (B * (X - C x₀)).natDegree ≤ (n + 2) ^ 4 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C]
      have := fraction_surj.2.2.2.1
      omega
    refine transcendental_coprime_bound hm hP hT hst fraction_surj.1 (fun i => (fraction_surj.2.1 i).trans (by omega))
      (mul_ne_zero fraction_surj.2.2.1 (X_sub_C_ne_zero x₀)) hBN ?_ hxr (RatFunc.isCoprime_num_denom _) (by omega)
      (by omega) hαβ hα hβ
    rw [← hAB, map_mul, map_sub, aeval_X, aeval_C]
    ring
  · left
    have hm1 : 1 ≤ r.natDegree := by have := hm.natDegree_pos; omega
    obtain ⟨a, ha⟩ := irreducible_over_Q_is_linear_power (RatFunc.monic_denom _) hm1 h2
    obtain ⟨m, hm'⟩ : ∃ m, r.natDegree = m := ⟨_, rfl⟩
    rw [hm'] at ha hm1 hpr
    change r = (X - C a) ^ m at ha
    have hra : r.IsRoot a := by
      rw [IsRoot, ha, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega)]
    have hpa : p.eval a ≠ 0 := by
      intro h0
      obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (e.symm x)
      have := congrArg (eval a) huv
      rw [eval_add, eval_mul, eval_mul, eval_one, h0, hra.eq_zero, mul_zero, mul_zero, add_zero] at this
      exact zero_ne_one this
    have hxa : x * (s - algebraMap ℚ K a) ^ m = aeval s p := by
      rw [← hxr, ha, map_pow, map_sub, aeval_X, aeval_C]
    obtain ⟨A₂, B₂, pair_exists, h_b⟩ :=
      hfr K P x y (s - algebraMap ℚ K a)⁻¹ n hP hm hc total_coeff_degree (inverse_in_valuation_subring_diophantine_counting_height_bounds hm1 hpa hxa)
    have htop : ℚ⟮(s - algebraMap ℚ K a)⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← h_unit_valuation, IntermediateField.adjoin_simple_le_iff]
      have h1 : (s - algebraMap ℚ K a)⁻¹ ∈ ℚ⟮(s - algebraMap ℚ K a)⁻¹⟯ := mem_adjoin_simple_self ℚ _
      have h2 := add_mem (inv_mem h1) (IntermediateField.algebraMap_mem ℚ⟮(s - algebraMap ℚ K a)⁻¹⟯ a)
      rwa [inv_inv, sub_add_cancel] at h2
    have hw0 : s - algebraMap ℚ K a ≠ 0 := by
      intro h0
      exact hst (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    let _ : Invertible (s - algebraMap ℚ K a) := invertibleOfNonzero hw0
    have hcomp : (p.comp (X + C a)).natDegree ≤ m := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hpr
    have hx₂ : aeval (s - algebraMap ℚ K a)⁻¹ (reflect m (p.comp (X + C a))) = x := by
      have h1 := eval₂_reflect_mul_pow (algebraMap ℚ K) (s - algebraMap ℚ K a) m (p.comp (X + C a)) hcomp
      rw [invOf_eq_inv, ← aeval_def, ← aeval_def, aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel,
        ← hxa] at h1
      exact mul_right_cancel₀ (pow_ne_zero _ hw0) h1
    have hmn : m ≤ n := by omega
    refine degree_bound_main hm hP total_coeff_degree htop pair_exists.2.2.1 (pair_exists.2.2.2.1.trans (by omega)) h_b hx₂
      (natDegree_reflect_le.trans (max_le hmn (hcomp.trans hmn))) h_scaled_bound_6 hN2

end valuation_height_bounds_4.diophantine_counting_height_bounds
