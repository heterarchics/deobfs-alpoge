import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
open HahnSeries (single)

variable {K : Type} [Field K]

private theorem hahn_series_order_eq_eventual_arithmetic_properties {y : K⸨X⸩} {n : ℤ} (hn : y.coeff n ≠ 0) (hlt : ∀ m < n, y.coeff m = 0) :
    y ≠ 0 ∧ y.order = n := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn rfl
  refine ⟨hy, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ?_⟩
  by_contra h
  exact hy (HahnSeries.coeff_order_eq_zero.mp (hlt _ (not_le.mp h)))

private theorem order_k_iff_characterization {k : ℕ} {y : K⸨X⸩} :
    leading_term_at_k k y ↔ y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · intro h
    obtain ⟨hy, ho⟩ := hahn_series_order_eq_eventual_arithmetic_properties (by rw [h.1]; exact one_ne_zero) h.2
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨by rw [← ho, ← HahnSeries.leadingCoeff_eq, hl], fun n hn => ?_⟩
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)

private theorem weierstrass_mul {a b : ℕ} {y z : K⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) :
    leading_term_at_k (a + b) (y * z) := by
  rw [order_k_iff_characterization] at hy hz ⊢
  refine ⟨mul_ne_zero hy.1 hz.1, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy.1 hz.1, hy.2.1, hz.2.1]
    push_cast
    ring
  · rw [HahnSeries.leadingCoeff_mul, hy.2.2, hz.2.2, one_mul]

private theorem power_preserves_order_bound {a : ℕ} {y : K⸨X⸩} (hy : leading_term_at_k a y) (n : ℕ) : leading_term_at_k (n * a) (y ^ n) := by
  induction n with
  | zero =>
    simpa using (order_k_iff_characterization (k := 0) (y := (1 : K⸨X⸩))).2
      ⟨one_ne_zero, HahnSeries.order_one, HahnSeries.leadingCoeff_one⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact weierstrass_mul ih hy

private theorem single_neg_k_is_order_k (k : ℕ) : leading_term_at_k k (single (-(k : ℤ)) (1 : K)) :=
  ⟨by simp, fun n hn => by simp [hn.ne]⟩

private theorem nonneg_coeff_in_C_implies_zero (hB : ring_span_characterization) {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {y : K⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ n : ℤ, n ≤ 0 → y.coeff n = 0) : y = 0 := by
  rw [((hB K g C hC).1 y).1 hy]
  have hl : ∀ l : ℕ, y.coeff (-(l : ℤ)) • C.f l = 0 := fun l => by rw [h _ (by omega), zero_smul]
  simp only [hl, finsum_zero]

private theorem order_one_not_in_C_ring (hE : order_valuation) {g : ℕ} (hg : 0 < g) {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses)
    {T : K⸨X⸩} (hT : leading_term_at_k 1 T) : T ∉ C.ring := by
  intro h_mem_4
  have hcard := ((hE K g C.ring).2 C hC rfl).2.1
  have hempty : {k : ℕ | ∀ f ∈ C.ring, f.order ≠ -(k : ℤ)} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    refine ⟨T ^ k, C.ring.pow_mem h_mem_4 k, ?_⟩
    rw [((order_k_iff_characterization.1 (power_preserves_order_bound hT k))).2.1]
    simp
  rw [hempty, Set.encard_empty] at hcard
  exact absurd hcard.symm (by exact_mod_cast hg.ne')

private theorem not_integrally_closed_C_ring (hE : order_valuation) {g : ℕ} (hg : 0 < g) {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses)
    (ht_result : C.axiomatic_witness_structure) : ¬ IsIntegrallyClosed C.ring := by
  obtain ⟨T, hT, house_pow_le_pow_house⟩ := ht_result
  intro hic
  let a : C.ring := ⟨T ^ (2 * g), house_pow_le_pow_house _ le_rfl⟩
  let b : C.ring := ⟨T ^ (2 * g + 1), house_pow_le_pow_house _ (Nat.le_succ _)⟩
  have hdvd : a ^ (2 * g) ∣ b ^ (2 * g) := by
    refine ⟨a, Subtype.ext ?_⟩
    simp only [a, b, SubmonoidClass.coe_pow, MulMemClass.coe_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by omega : 2 * g ≠ 0)).1 hdvd
  have hc' : T ^ (2 * g) * T = T ^ (2 * g) * c.1 := by
    have := congrArg Subtype.val hc
    simpa [a, b, pow_succ] using this
  have valuation_subring_integral_2 : T ^ (2 * g) ≠ 0 := pow_ne_zero _ (order_k_iff_characterization.1 hT).1
  have h_continuous_4 : T = c.1 := mul_left_cancel₀ valuation_subring_integral_2 hc'
  exact order_one_not_in_C_ring hE hg hC hT (h_continuous_4 ▸ c.2)

private theorem C_f_j_is_single_neg_j (hB : ring_span_characterization) {g : ℕ} (hg : 0 < g) {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses)
    (h2g : ((2 * g : ℕ) : K) ≠ 0) (hN : C.sub_equiv_mapped_inductive) (hdisc : ∀ p ∈ tail_index_range g, C.c p.1 p.2 = 0) {j : ℕ}
    (hj1 : 2 * g ≤ j) (hj2 : j ≤ 4 * g + 1) : C.f j = single (-(j : ℤ)) 1 := by
  set z := C.f j with hz
  set t : K⸨X⸩ := single (-(j : ℤ)) 1 with ht
  have obtain_decomp : leading_term_at_k j z := (hB K g C hC).2.1 j hj1
  set d := z - t with hd
  have hdc : ∀ n : ℤ, n ≤ (4 * g + 2 : ℤ) ^ 2 - j → d.coeff n = 0 := by
    intro n hn
    rw [hd, HahnSeries.coeff_sub]
    rcases lt_trichotomy n (-(j : ℤ)) with hlt | heq | hgt
    · rw [obtain_decomp.2 n hlt, (single_neg_k_is_order_k (K := K) j).2 n hlt, sub_zero]
    · rw [heq, obtain_decomp.1, (single_neg_k_is_order_k (K := K) j).1, sub_self]
    · have hw : (j, n + j) ∈ tail_index_range g := by
        simp only [tail_index_range, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hj1, hj2⟩, by omega, by omega⟩
      have := hdisc _ hw
      simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at this
      rw [← hz] at this
      simp [this, ht, hgt.ne']
  by_contra kernel_nonzero
  have moller_character_formula : d ≠ 0 := sub_ne_zero.mpr kernel_nonzero
  set Q := ∑ k ∈ Finset.range (2 * g), z ^ k * t ^ (2 * g - 1 - k) with hQ
  have log_height_bound : ∀ k ∈ Finset.range (2 * g), leading_term_at_k ((2 * g - 1) * j) (z ^ k * t ^ (2 * g - 1 - k)) := by
    intro k hk
    have := weierstrass_mul (power_preserves_order_bound obtain_decomp k) (power_preserves_order_bound (single_neg_k_is_order_k (K := K) j) (2 * g - 1 - k))
    have he : k * j + (2 * g - 1 - k) * j = (2 * g - 1) * j := by
      rw [← add_mul]
      congr 1
      have := Finset.mem_range.mp hk
      omega
    rwa [he] at this
  have ideal_le_lies_over : Q ≠ 0 ∧ Q.order = -(((2 * g - 1) * j : ℕ) : ℤ) := by
    apply hahn_series_order_eq_eventual_arithmetic_properties
    · rw [hQ, HahnSeries.coeff_sum, Finset.sum_congr rfl (fun k hk => (log_height_bound k hk).1)]
      simpa using h2g
    · intro m hm
      rw [hQ, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero (fun k hk => (log_height_bound k hk).2 m hm)
  have h_shift_le_2 : C.f (2 * g) ^ j = t ^ (2 * g) := by
    rw [hN.1, ht, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow]
    congr 2
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hP : z ^ (2 * g) - C.f (2 * g) ^ j = Q * d := by
    rw [h_shift_le_2, hQ, hd]
    exact (geom_sum₂_mul z t (2 * g)).symm
  have hmem : z ^ (2 * g) - C.f (2 * g) ^ j ∈ C.ring := by
    have hfm : ∀ i, C.f i ∈ C.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
    exact C.ring.sub_mem (C.ring.pow_mem (hfm j) _) (C.ring.pow_mem (hfm _) _)
  have le_mul_of_one : (4 * g + 2 : ℤ) ^ 2 - j < d.order := by
    by_contra h
    exact moller_character_formula (HahnSeries.coeff_order_eq_zero.mp (hdc _ (not_lt.mp h)))
  have h_proj_orth : 0 < (Q * d).order := by
    rw [HahnSeries.order_mul ideal_le_lies_over.1 moller_character_formula, ideal_le_lies_over.2]
    have hj : ((2 * g - 1) * j : ℕ) + j = 2 * g * j := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have hle : 2 * g * j ≤ 2 * g * (4 * g + 1) := Nat.mul_le_mul_left _ hj2
    have hcast : (((2 * g - 1) * j : ℕ) : ℤ) + j ≤ 2 * g * (4 * g + 1) := by exact_mod_cast hj ▸ hle
    nlinarith
  have h0 := nonneg_coeff_in_C_implies_zero hB hC hmem (fun n hn => by
    rw [hP]
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hn h_proj_orth))
  rw [hP] at h0
  exact mul_ne_zero ideal_le_lies_over.1 moller_character_formula h0

private theorem C_construction (hB : ring_span_characterization) {g : ℕ} (hg : 0 < g) {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses)
    (h_j_bound_5 : (small g : K) ≠ 0) (hN : C.sub_equiv_mapped_inductive) (hdisc : ∀ p ∈ tail_index_range g, C.c p.1 p.2 = 0) : C.axiomatic_witness_structure := by
  have h2g : ((2 * g : ℕ) : K) ≠ 0 := by
    intro h
    apply h_j_bound_5
    obtain ⟨m, hm⟩ : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    rw [hm, Nat.cast_mul, h, zero_mul]
  refine ⟨single (-1) 1, by simpa using single_neg_k_is_order_k (K := K) 1, fun j hj => ?_⟩
  rw [HahnSeries.single_pow, one_pow]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj2 : j ≤ 4 * g + 1
    · rw [show j • (-1 : ℤ) = -(j : ℤ) by simp, ← C_f_j_is_single_neg_j hB hg hC h2g hN hdisc hj hj2]
      exact Algebra.subset_adjoin (Set.mem_range_self j)
    · have h1 := ih (j - 2 * g) (by omega) (by omega)
      have h2 : single (-(2 * g : ℕ) : ℤ) (1 : K) ∈ C.ring := by
        rw [← hN.1]
        exact Algebra.subset_adjoin (Set.mem_range_self _)
      have := C.ring.mul_mem h1 h2
      rw [HahnSeries.single_mul_single, one_mul] at this
      convert this using 3
      rw [nsmul_eq_mul, nsmul_eq_mul]
      push_cast [show 2 * g ≤ j by omega]
      ring

private theorem preserved_under_equiv_jacobian_chart_compatibility_lifting {g : ℕ} {C C' : step_function_structure_matrix_step_filtration_foundations K g} {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hI : C.matroid_isomorphism C' μ Φ)
    (ht_result : C.axiomatic_witness_structure) : C'.axiomatic_witness_structure := by
  obtain ⟨T, hT, house_pow_le_pow_house⟩ := ht_result
  obtain ⟨hΦ, mv_poly_bounded⟩ := hI
  have hc := hΦ (-((1 : ℕ) : ℤ)) T hT.2
  refine ⟨algebraMap K K⸨X⸩ (μ : K) * Φ T, ⟨?_, fun n hn => ?_⟩, fun j hj => ?_⟩
  · rw [hahn_algebra_map_single_zero, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.2, hT.1, mul_one,
      smul_eq_mul]
    simp
  · rw [hahn_algebra_map_single_zero, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.1 n hn, smul_zero]
  · rw [mul_pow, ← map_pow, ← map_pow, ← mv_poly_bounded]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ⟨T ^ j, house_pow_le_pow_house j hj, rfl⟩

private theorem map_pow_T {L : Type} [Field L] (ρ : K →+* L) (T : K⸨X⸩) (j : ℕ) :
    (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    ext n
    simp only [pow_zero, HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul (ρ : K →ₙ+* L)

private theorem map_preserves_property_polynomial_map_coefficients_3 (hB : ring_span_characterization) {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {L : Type} [Field L] (ρ : K →+* L)
    (ht_result : C.axiomatic_witness_structure) : (C.map ρ).axiomatic_witness_structure := by
  obtain ⟨T, hT, house_pow_le_pow_house⟩ := ht_result
  refine ⟨T.map ρ, ⟨by simpa using congrArg ρ hT.1, fun n hn => by simp [hT.2 n hn]⟩, fun j hj => ?_⟩
  rw [← map_pow_T]
  exact ((hB K g C hC).2.2.2.2.2.1 L ρ).2.2.2.1 _ (house_pow_le_pow_house j hj)

theorem cond_a_implies_o_main : cond_a_implies_o := by
  intro hS K _ g C hg hC
  exact ⟨not_integrally_closed_C_ring hS.h_order_valuation hg hC,
    fun h_j_bound_5 hN hdisc => C_construction hS.ring_span_char hg hC h_j_bound_5 hN hdisc,
    fun _ _ _ hI ht_result => preserved_under_equiv_jacobian_chart_compatibility_lifting hI ht_result,
    fun _ _ ρ ht_result => map_preserves_property_polynomial_map_coefficients_3 hS.ring_span_char hC ρ ht_result⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
