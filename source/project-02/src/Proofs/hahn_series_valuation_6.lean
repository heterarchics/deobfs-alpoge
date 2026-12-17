import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace hahn_series_order_and_valuation_subring

variable {k : Type} [Field k]

theorem hahn_series_order_from_leading_coeff {s : k⸨X⸩} {m : ℤ} (hm : s.coeff m ≠ 0) (hlt : ∀ n < m, s.coeff n = 0) :
    s.order = m := by
  have hs : s ≠ 0 := by rintro rfl; simp at hm
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  rw [not_le] at h
  exact hs (HahnSeries.coeff_order_eq_zero.1 (hlt _ h))

theorem hahn_series_nonneg_order_or_zero {s : k⸨X⸩} (hs : ∀ n ≤ 0, s.coeff n = 0) : s = 0 ∨ 1 ≤ s.order := by
  by_cases h : s = 0
  · exact Or.inl h
  · right
    by_contra h'
    rw [not_le] at h'
    exact h (HahnSeries.coeff_order_eq_zero.1 (hs _ (by omega)))

theorem aeval_single_coeff_formula (q : k[X]) (n : ℤ) :
    (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff n =
      if n ≤ 0 then q.coeff (-n).toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i r =>
    rw [aeval_monomial, HahnSeries.single_pow, LaurentSeries.algebraMap_apply,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single, coeff_monomial]
    simp only [smul_neg, nsmul_eq_mul, mul_one, one_pow, smul_eq_mul]
    by_cases h1 : n = -(i : ℤ)
    · subst h1
      simp
    · simp only [h1, ↓reduceIte, mul_zero]
      by_cases h2 : n ≤ 0
      · have h3 : i ≠ (-n).toNat := by omega
        simp [h2, h3]
      · simp [h2]

theorem aeval_single_nonzero_order {q : k[X]} (hq : q ≠ 0) :
    aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q ≠ 0 ∧
      (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).order = -(q.natDegree : ℤ) := by
  have hc : (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff (-(q.natDegree : ℤ)) ≠ 0 := by
    have h0 : -(q.natDegree : ℤ) ≤ 0 := by omega
    simp only [aeval_single_coeff_formula, h0, ↓reduceIte]
    simpa using hq
  refine ⟨fun h => by rw [h] at hc; simp at hc, hahn_series_order_from_leading_coeff hc fun n hn => ?_⟩
  rw [aeval_single_coeff_formula]
  split_ifs with h
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

theorem hahn_series_polynomial_approximation (s : k⸨X⸩) (M : ℕ) (hs : ∀ n < -(M : ℤ), s.coeff n = 0) :
    ∃ P : k[X], ∀ n ≤ 0, (s - aeval (HahnSeries.single (-1 : ℤ) (1 : k)) P).coeff n = 0 := by
  refine ⟨∑ i ∈ Finset.range (M + 1), monomial i (s.coeff (-(i : ℤ))), fun n hn => ?_⟩
  rw [HahnSeries.coeff_sub, aeval_single_coeff_formula, finsetSum_coeff]
  simp only [hn, ↓reduceIte, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · have : -(((-n).toNat : ℕ) : ℤ) = n := by omega
    rw [this, sub_self]
  · rw [Finset.mem_range] at h
    rw [hs n (by omega), sub_zero]

theorem hahn_series_add_order_min {a b : k⸨X⸩} (ha : ∀ n < 0, a.coeff n = 0) (hb : b ≠ 0) (hbo : b.order < 0) :
    (a + b).order = b.order := by
  refine hahn_series_order_from_leading_coeff ?_ fun n hn => ?_
  · rw [HahnSeries.coeff_add, ha _ hbo, zero_add]
    exact mt HahnSeries.coeff_order_eq_zero.1 hb
  · rw [HahnSeries.coeff_add, ha _ (by omega), HahnSeries.coeff_eq_zero_of_lt_order hn, add_zero]

def nonneg_order_subring : Subring k⸨X⸩ where
  carrier := {s | 0 ≤ s.order}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    by_cases h : a + b = 0
    · simp [h]
    · exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  mul_mem' := by
    intro a b ha hb
    by_cases h1 : a = 0
    · simp [h1]
    by_cases h2 : b = 0
    · simp [h2]
    show 0 ≤ (a * b).order
    rw [HahnSeries.order_mul h1 h2]
    exact add_nonneg ha hb
  neg_mem' := by
    intro a ha
    show 0 ≤ (-a).order
    rw [HahnSeries.order_neg]
    exact ha

def valuation_subring_instance {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K where
  toSubring := (nonneg_order_subring (k := k)).comap j.toRingHom
  mem_or_inv_mem' := by
    intro f
    by_cases h : 0 ≤ (j f).order
    · exact Or.inl h
    · right
      rw [not_le] at h
      have hf : j f ≠ 0 := by
        intro h0
        rw [h0, HahnSeries.order_zero] at h
        exact lt_irrefl _ h
      show 0 ≤ (j.toRingHom f⁻¹).order
      change 0 ≤ (j f⁻¹).order
      rw [map_inv₀]
      have := HahnSeries.order_mul hf (inv_ne_zero hf)
      rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at this
      omega

theorem mem_valuation_subring_iff_order_nonneg {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) :
    f ∈ valuation_subring_instance j ↔ 0 ≤ (j f).order := Iff.rfl

end hahn_series_order_and_valuation_subring

theorem chain_to_implies_main : chain_to_mordell_heights_and_laurent_derivatives_2 := by
  intro E alg_closed_filtration_parametrization adjoin_element_of_sequence rev k K _ _ _ _ g G x y hG hH
  classical
  obtain ⟨h2, hsep, total_coeff_degree, c, hc⟩ := id hG
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    simp at total_coeff_degree
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, leadingCoeff_eq_zero] at hc
    exact h_min_spec hc
  have finrank_pos_3 : 0 < G.natDegree := by omega
  obtain ⟨rev_exists, degree_bound_7, h_sigma_15⟩ := rev k K g G hG
  have h_apply_27 := h_sigma_15 x y hH
  have homogeneous_form_eval_diophantine_approximation_main_2 : (reflect (2 * g + 2) G).eval 0 = c * c := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (by omega), Nat.sub_zero, ← total_coeff_degree, ← hc]
    rfl
  obtain ⟨jp, jp_property, h_jp, h_obtain_result_2, -⟩ :=
    adjoin_element_of_sequence k K _ _ _ h2 rev_exists degree_bound_7 h_apply_27 0 c hc0 (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; ring)
  obtain ⟨valuation_ratio_of_bases, h_j_lt_s_r, h_valuation_ratio_2, h_valuation_ratio_3, -⟩ :=
    adjoin_element_of_sequence k K _ _ _ h2 rev_exists degree_bound_7 h_apply_27 0 (-c) (neg_ne_zero.mpr hc0) (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; ring)
  set T : k⸨X⸩ := HahnSeries.single (-1 : ℤ) 1 with hT
  have hx0 : x ≠ 0 := fun h => hH.1 (h ▸ isAlgebraic_zero)
  have t_inv_span_singleton : (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) * T = 1 := by
    rw [hT, HahnSeries.single_mul_single]
    simp
  have jx : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 → j x = T := by
    intro j hj
    rw [map_zero, zero_add] at hj
    have h1 : j x * j x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    rw [hj] at h1
    calc j x = j x * (HahnSeries.single 1 1 * T) := by rw [t_inv_span_singleton, mul_one]
      _ = T := by rw [← mul_assoc, h1, one_mul]
  have h_jx_jp := jx jp jp_property
  have valuation_ratio := jx valuation_ratio_of_bases h_j_lt_s_r
  have h_aeval_eq_13 : ∀ j : K →ₐ[k] k⸨X⸩, j x = T → ∀ p : k[X], j (aeval x p) = aeval T p := by
    intro j h p
    rw [← Polynomial.aeval_algHom_apply, h]
  set y' := y / x ^ (g + 1) with hy'
  have h_eval_pair : y = x ^ (g + 1) * y' := by
    rw [hy']
    field_simp
  have hsq : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 →
      j y' ^ 2 = aeval (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) (reflect (2 * g + 2) G) := by
    intro j hj
    rw [← map_pow, h_apply_27.2.1, ← Polynomial.aeval_algHom_apply, hj, map_zero, zero_add]
  have pm_intertwining : jp y' = -valuation_ratio_of_bases y' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq jp jp_property).trans (hsq valuation_ratio_of_bases h_j_lt_s_r).symm) with h | h
    · exfalso
      have h' := congrArg (fun s : k⸨X⸩ => s.coeff 0) h
      simp only [h_obtain_result_2, h_valuation_ratio_3] at h'
      have c_lt_two_pow : (2 : k) * c = 0 := by linear_combination h'
      rcases mul_eq_zero.mp c_lt_two_pow with h3 | h3
      · exact h2 h3
      · exact hc0 h3
    · exact h
  have h_val_ratio_eq : valuation_ratio_of_bases y = T ^ (g + 1) * valuation_ratio_of_bases y' := by rw [h_eval_pair, map_mul, map_pow, valuation_ratio]
  have homogeneous_polynomial_scaling_approximation_scaling_transfer : jp y = -valuation_ratio_of_bases y := by rw [h_val_ratio_eq, h_eval_pair, map_mul, map_pow, h_jx_jp, pm_intertwining, mul_neg]
  have h_ratio_ne_zero : valuation_ratio_of_bases y' ≠ 0 := by
    intro h
    rw [h] at h_valuation_ratio_3
    simp only [HahnSeries.coeff_zero] at h_valuation_ratio_3
    exact hc0 (neg_eq_zero.mp h_valuation_ratio_3.symm)
  have valuation_subring_integral_2 : T ≠ 0 := by simp [hT]
  have h_is_open_t : T.order = -1 := HahnSeries.order_single one_ne_zero
  have h_sigma_exists_2 : valuation_ratio_of_bases y ≠ 0 := by
    rw [h_val_ratio_eq]
    exact mul_ne_zero (pow_ne_zero _ valuation_subring_integral_2) h_ratio_ne_zero
  have h_sigma_result : (valuation_ratio_of_bases y).order = -((g : ℤ) + 1) := by
    rw [h_val_ratio_eq, HahnSeries.order_mul (pow_ne_zero _ valuation_subring_integral_2) h_ratio_ne_zero, HahnSeries.order_pow, h_is_open_t, h_valuation_ratio_2]
    simp
  have h_injective_26 : Function.Injective valuation_ratio_of_bases := valuation_ratio_of_bases.toRingHom.injective
  have h_jp_injective : Function.Injective jp := jp.toRingHom.injective
  obtain ⟨-, -, hrep⟩ := alg_closed_filtration_parametrization k K G x y h2 hsep finrank_pos_3 hH
  let S := Algebra.adjoin k {x}
  let IC := integralClosure S K
  let V := hahn_series_order_and_valuation_subring.valuation_subring_instance valuation_ratio_of_bases
  let affine_variety : Subalgebra k K :=
    { toSubsemiring := V.toSubring.toSubsemiring
      algebraMap_mem' := fun a => by
        show 0 ≤ (valuation_ratio_of_bases (algebraMap k K a)).order
        rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] }
  let R : Subalgebra k K := IC.restrictScalars k ⊓ affine_variety
  have valuation_ring_char : ∀ f, f ∈ R ↔ IsIntegral S f ∧ 0 ≤ (valuation_ratio_of_bases f).order := fun f => Iff.rfl
  have valuation_ratio_add_mul : ∀ p q : k[X], valuation_ratio_of_bases (aeval x p + aeval x q * y) = aeval T p + aeval T q * valuation_ratio_of_bases y := by
    intro p q
    rw [map_add, map_mul, h_aeval_eq_13 valuation_ratio_of_bases valuation_ratio, h_aeval_eq_13 valuation_ratio_of_bases valuation_ratio]
  have h_jp_add_mul : ∀ p q : k[X], jp (aeval x p + aeval x q * y) =
      valuation_ratio_of_bases (aeval x p + aeval x q * y) + HahnSeries.C (-2 : k) * (aeval T q * valuation_ratio_of_bases y) := by
    intro p q
    rw [valuation_ratio_add_mul, map_add, map_mul, h_aeval_eq_13 jp h_jx_jp, h_aeval_eq_13 jp h_jx_jp, homogeneous_polynomial_scaling_approximation_scaling_transfer]
    simp only [map_neg, map_ofNat]
    ring
  have hC : (HahnSeries.C (-2 : k) : k⸨X⸩) ≠ 0 := by
    intro h
    rw [map_eq_zero_iff _ HahnSeries.C_injective, neg_eq_zero] at h
    exact h2 h
  have valuation_ratio_cond : ∀ p q : k[X], q ≠ 0 → 0 ≤ (valuation_ratio_of_bases (aeval x p + aeval x q * y)).order →
      (jp (aeval x p + aeval x q * y)).order = -((q.natDegree : ℤ) + g + 1) := by
    intro p q hq hV
    obtain ⟨h_log_height_nonneg_2, hQ⟩ := hahn_series_order_and_valuation_subring.aeval_single_nonzero_order hq
    have hB0 : HahnSeries.C (-2 : k) * (aeval T q * valuation_ratio_of_bases y) ≠ 0 :=
      mul_ne_zero hC (mul_ne_zero h_log_height_nonneg_2 h_sigma_exists_2)
    have h_ball_open : (HahnSeries.C (-2 : k) * (aeval T q * valuation_ratio_of_bases y)).order =
        -((q.natDegree : ℤ) + g + 1) := by
      rw [HahnSeries.order_mul hC (mul_ne_zero h_log_height_nonneg_2 h_sigma_exists_2), HahnSeries.order_mul h_log_height_nonneg_2 h_sigma_exists_2,
        HahnSeries.order_C, hQ, h_sigma_result]
      ring
    rw [h_jp_add_mul, hahn_series_order_and_valuation_subring.hahn_series_add_order_min (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order
      (by omega)) hB0 (by rw [h_ball_open]; omega), h_ball_open]
  have ball_fun : ∀ f ∈ R, (jp f).order = 0 ∨ (jp f).order ≤ -((g : ℤ) + 1) := by
    intro f hf
    obtain ⟨hI, hV⟩ := (valuation_ring_char f).1 hf
    obtain ⟨p, q, rfl⟩ := ((hrep f).2).1 hI
    by_cases hq : q = 0
    · left
      subst hq
      rw [h_jp_add_mul, valuation_ratio_add_mul] at *
      simp only [map_zero, zero_mul, mul_zero, add_zero] at hV ⊢
      refine le_antisymm ?_ hV
      by_cases hp : p = 0
      · simp [hp]
      · rw [(hahn_series_order_and_valuation_subring.aeval_single_nonzero_order hp).2]
        omega
    · right
      rw [valuation_ratio_cond p q hq hV]
      omega
  have hu : ∀ i : ℕ, ∃ u ∈ R, (jp u).order = -((i : ℤ) + g + 1) ∧ u ≠ 0 ∧
      ∀ n ≤ 0, (valuation_ratio_of_bases u).coeff n = 0 := by
    intro i
    have h_not_in_ideal_3 : (X ^ i : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    obtain ⟨h_log_height_nonneg_2, hQ⟩ := hahn_series_order_and_valuation_subring.aeval_single_nonzero_order h_not_in_ideal_3
    have hs : ∀ n < -((i + g + 1 : ℕ) : ℤ), (aeval T (X ^ i : k[X]) * valuation_ratio_of_bases y).coeff n = 0 := by
      intro n hn
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul h_log_height_nonneg_2 h_sigma_exists_2, hQ, natDegree_X_pow, h_sigma_result]
      push_cast at hn
      omega
    obtain ⟨P, hP⟩ := hahn_series_order_and_valuation_subring.hahn_series_polynomial_approximation _ _ hs
    have h_valuation_ratio : valuation_ratio_of_bases (aeval x (-P) + aeval x (X ^ i : k[X]) * y) =
        aeval T (X ^ i : k[X]) * valuation_ratio_of_bases y - aeval T P := by
      rw [valuation_ratio_add_mul, map_neg]
      ring
    have h_deg : ∀ n ≤ 0, (valuation_ratio_of_bases (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).coeff n = 0 := by
      rw [h_valuation_ratio]
      exact hP
    have hV : 0 ≤ (valuation_ratio_of_bases (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).order := by
      rcases hahn_series_order_and_valuation_subring.hahn_series_nonneg_order_or_zero h_deg with h | h
      · rw [h, HahnSeries.order_zero]
      · omega
    have ho := valuation_ratio_cond (-P) (X ^ i) h_not_in_ideal_3 hV
    rw [natDegree_X_pow] at ho
    refine ⟨_, (valuation_ring_char _).2 ⟨(hrep _).2.2 ⟨-P, X ^ i, rfl⟩, hV⟩, ho, ?_, h_deg⟩
    intro h0
    rw [h0, map_zero, HahnSeries.order_zero] at ho
    omega
  obtain ⟨u, h_u_in_r, -, hu0, hu_last⟩ := hu 0
  have h_ju_ne_zero : valuation_ratio_of_bases u ≠ 0 := fun h => hu0 (h_injective_26 (h.trans (map_zero valuation_ratio_of_bases).symm))
  have hu1 : 1 ≤ (valuation_ratio_of_bases u).order := (hahn_series_order_and_valuation_subring.hahn_series_nonneg_order_or_zero hu_last).resolve_left h_ju_ne_zero
  have h_push_eq : ∀ z : K, IsIntegral S z → ∃ N : ℕ, u ^ N * z ∈ R := by
    intro z hz
    refine ⟨(-(valuation_ratio_of_bases z).order).toNat, (valuation_ring_char _).2 ⟨(((valuation_ring_char u).1 h_u_in_r).1.pow _).mul hz, ?_⟩⟩
    by_cases norm_nonneg_z : z = 0
    · simp [norm_nonneg_z]
    have eval2_eq_upper_half : valuation_ratio_of_bases z ≠ 0 := fun h => norm_nonneg_z (h_injective_26 (h.trans (map_zero valuation_ratio_of_bases).symm))
    rw [map_mul, map_pow, HahnSeries.order_mul (pow_ne_zero _ h_ju_ne_zero) eval2_eq_upper_half, HahnSeries.order_pow,
      nsmul_eq_mul]
    have hN := Int.self_le_toNat (-(valuation_ratio_of_bases z).order)
    nlinarith
  have fraction_surj : ∀ f : K, ∃ c ∈ R, c ≠ 0 ∧ c * f ∈ R := by
    intro f
    obtain ⟨p, q, s, hs0, bilinear_form_sub_left⟩ := (hrep f).1
    have h_sym_in_implies : IsIntegral S (aeval x s) := (hrep _).2.2 ⟨s, 0, by simp⟩
    have hfI : IsIntegral S (f * aeval x s) := (hrep _).2.2 ⟨p, q, bilinear_form_sub_left⟩
    obtain ⟨height_bound_implications, h1⟩ := h_push_eq _ h_sym_in_implies
    obtain ⟨N2, h2'⟩ := h_push_eq _ hfI
    have h_derivation_7 : aeval x s ≠ 0 := fun h => hH.1 ⟨s, hs0, h⟩
    refine ⟨u ^ (height_bound_implications + N2) * aeval x s, ?_, ?_, ?_⟩
    · have : u ^ (height_bound_implications + N2) * aeval x s = u ^ N2 * (u ^ height_bound_implications * aeval x s) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem h_u_in_r _) h1
    · exact mul_ne_zero (pow_ne_zero _ hu0) h_derivation_7
    · have : u ^ (height_bound_implications + N2) * aeval x s * f = u ^ height_bound_implications * (u ^ N2 * (f * aeval x s)) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem h_u_in_r _) h2'
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨c, hc, hc0, hcz⟩ := fraction_surj z
    refine ⟨⟨c * z, hcz⟩, ⟨c, hc⟩, ?_⟩
    change z = c * z / c
    field_simp
  have r_exists_2 : IsIntegrallyClosed R := by
    rw [isIntegrallyClosed_iff K]
    intro z hz
    have hzV : IsIntegral V z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom V
        fun r => ((valuation_ring_char r.1).1 r.2).2) (RingHom.id K) (by ext; rfl) hz
    have hzI : IsIntegral IC z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom IC
        fun r => ((valuation_ring_char r.1).1 r.2).1) (RingHom.id K) (by ext; rfl) hz
    have h_witness_5 : IsIntegral S z := isIntegral_trans (A := IC) z hzI
    obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff K).1 (inferInstance : IsIntegrallyClosed V) hzV
    have h_order_nonneg : 0 ≤ (valuation_ratio_of_bases z).order := by
      rw [← hw]
      exact w.2
    exact ⟨⟨z, (valuation_ring_char z).2 ⟨h_witness_5, h_order_nonneg⟩⟩, rfl⟩
  let A : Subalgebra k k⸨X⸩ := R.map jp
  have hA : ∀ f ∈ A, f.order = 0 ∨ f.order ≤ -((g : ℤ) + 1) := by
    rintro f ⟨r, hr, rfl⟩
    exact ball_fun r hr
  refine (E.degree_plus_one_le_val_plus_bound k K g jp A ⟨fun f hf => ?_, ?_⟩
    (IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective R jp h_jp_injective).toRingEquiv)
    ⟨?_, fun f => ?_⟩).1
  · rcases hA f hf with h | h <;> omega
  · have h_set_eq_singleton : {n : ℕ | ∀ f ∈ A, f.order ≠ -n} = (Finset.Icc 1 g : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
      constructor
      · intro h
        constructor
        · by_contra h0
          have hn : n = 0 := by omega
          apply h 1 A.one_mem
          simp [hn]
        · by_contra hn
          obtain ⟨v, eval_eq_value, hvo, -⟩ := hu (n - (g + 1))
          apply h (jp v) ⟨v, eval_eq_value, rfl⟩
          rw [hvo]
          omega
      · rintro ⟨h1, h2⟩ f hf
        rcases hA f hf with h | h <;> omega
    rw [h_set_eq_singleton, Set.encard_coe_eq_coe_finsetCard]
    simp
  · rintro _ ⟨r, -, rfl⟩
    exact ⟨r, rfl⟩
  · obtain ⟨c, hc, hc0, hcf⟩ := fraction_surj f
    refine ⟨jp c, ⟨c, hc, rfl⟩, fun h => hc0 (h_jp_injective (h.trans (map_zero jp).symm)), ?_⟩
    rw [← map_mul]
    exact ⟨c * f, hcf, rfl⟩

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
