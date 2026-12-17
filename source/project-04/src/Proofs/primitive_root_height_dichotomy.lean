module
public import Proofs.prime_height_bound
public import Proofs.non_cm_effective_bound
public import Proofs.cyclotomic_12_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma coprime_elements_generate_unit_ideal {R : Type*} [CommRing R] {I : Ideal R} {l l' : ℕ}
    (hc : Nat.Coprime l l') (h : (l : R) ∈ I) (h' : (l' : R) ∈ I) : I = ⊤ := by
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom R)
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma sum_union_subadditive {A B : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)]

private lemma log_bound_linear_in_d {d : ℝ} (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

private lemma prime_quotient_card_preserved_under_comap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal S) {l : ℕ} (hl : l.Prime) (hI : Nat.card (S ⧸ I) = l) (left_kernel_of_one_minus_eps : I.comap f ≠ ⊤) :
    Nat.card (R ⧸ I.comap f) = l := by
  have hg : Function.Injective (Ideal.quotientMap I f le_rfl) := Ideal.quotientMap_injective
  have hd : Nat.card (R ⧸ I.comap f) ∣ l := by
    rw [← hI, Nat.card_congr (AddMonoidHom.ofInjective (f := (Ideal.quotientMap I f le_rfl).toAddMonoidHom) hg).toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  rcases (Nat.dvd_prime hl).1 hd with h1 | h1
  · exact absurd (Ideal.Quotient.subsingleton_iff.1 (Nat.card_eq_one_iff_unique.1 h1).1) left_kernel_of_one_minus_eps
  · exact h1

private lemma card_f_minus_one_divisible_by_twelve {F : Type*} [Field F] [Fintype F] (ω : F)
    (reduction_coordinate_height_dichotomy : 1 + ω ^ 6 = 0) (h4 : 1 + ω ^ 4 + ω ^ 8 = 0) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    12 ∣ Fintype.card F - 1 := by
  have h12 : ω ^ 12 = 1 := by linear_combination (ω ^ 6 - 1) * reduction_coordinate_height_dichotomy
  have h_orthogonal_nilpotent : ω ≠ 0 := by
    rintro rfl
    norm_num at h12
  have hdvd : orderOf ω ∣ 12 := orderOf_dvd_of_pow_eq_one h12
  have h_bound_77 : ¬ orderOf ω ∣ 6 := fun h => h2 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination reduction_coordinate_height_dichotomy - e)
  have h_n_ge_four : ¬ orderOf ω ∣ 4 := fun h => h3 (by
    have e := orderOf_dvd_iff_pow_eq_one.1 h
    linear_combination h4 - (ω ^ 4 + 2) * e)
  have add_order_eq_n : orderOf ω = 12 := by
    have hle : orderOf ω ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases hn : orderOf ω <;> omega
  rw [← add_order_eq_n]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one ω h_orthogonal_nilpotent)

private lemma primitive_root_12_height_bound (all_evals_vanish : prime_splitting_existence) {K K' : Type} [Field K] [NumberField K]
    [Field K'] [NumberField K'] [Algebra K K'] (z : K') (hz : IsPrimitiveRoot z 12)
    (total_coeff_degree : finrank ℚ K' ≤ 4 * finrank ℚ K)
    (hdisc : |(discr K' : ℝ)| ≤ |(discr K : ℝ)| ^ 4 * 144 ^ finrank ℚ K)
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ non_cm_effective_bound (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ non_cm_effective_bound (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, valuation_log_at q (x k) = 0 := by
  classical
  choose S hSp h_span_eq_germ_submodule h_s_exists using fun k => finite_prime_set_height_bound (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have h_cd_positive : ∀ l ∈ T, l.Prime := by
    intro l hl
    simp only [hT, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with (rfl | rfl) | (((hl | hl) | hl) | hl)
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hSp 0 l hl
    · exact hSp 1 l hl
    · exact hSp 2 l hl
    · exact hSp 3 l hl
  have h_ramsey_bound : 2 ∈ T := by simp [hT]
  have h_bound_33 : 3 ∈ T := by simp [hT]
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hdd' : finrank ℚ K ≤ finrank ℚ K' :=
    LinearMap.finrank_le_finrank_of_injective (f := (algebraMap K K').toRatAlgHom.toLinearMap)
      (algebraMap K K').injective
  have h_rank_le : (finrank ℚ K : ℝ) ≤ finrank ℚ K' := by exact_mod_cast hdd'
  have nonvanishing_log_representation : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have log_norm_bound_2 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K' * (h + 9) := by
    have h_log_sum_two_three : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := sum_union_subadditive (A := {2, 3}) (B := S 0 ∪ S 1 ∪ S 2 ∪ S 3) nonvanishing_log_representation
    have hu1 := sum_union_subadditive (A := S 0 ∪ S 1 ∪ S 2) (B := S 3) nonvanishing_log_representation
    have hu2 := sum_union_subadditive (A := S 0 ∪ S 1) (B := S 2) nonvanishing_log_representation
    have hu3 := sum_union_subadditive (A := S 0) (B := S 1) nonvanishing_log_representation
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := log_bound_linear_in_d moller_column_decomposition
    have hK' : 8 * (finrank ℚ K : ℝ) * (h + 9) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
    have h0 := h_s_exists 0
    have h1 := h_s_exists 1
    have h2 := h_s_exists 2
    have h3 := h_s_exists 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K' * (h + 9) := by nlinarith
  obtain ⟨l, hl, h_u_exists, hlb, Q, h_q_maximal, h_l_bound, h_intro_42⟩ :=
    all_evals_vanish K' T (8 * finrank ℚ K' * (h + 9)) h_cd_positive hS0 log_norm_bound_2
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : ∀ (L : Type) [Field L] [NumberField L],
      (((discr L).natAbs : ℕ) : ℝ) = |(discr L : ℝ)| := fun L _ _ => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h_d_mul_d_inv : (((discr K').natAbs : ℕ) : ℝ) ≤ (((discr K).natAbs : ℕ) : ℝ) ^ 4 * 144 ^ finrank ℚ K := by
    rw [hcast K', hcast K]; exact hdisc
  have hB := non_cm_effective_bound_estimate (finrank ℚ K) (discr K).natAbs (finrank ℚ K')
    (discr K').natAbs h Module.finrank_pos hD Module.finrank_pos total_coeff_degree h_d_mul_d_inv hh
  rw [hcast K] at hB
  have valuation_bound_11 : (l : ℝ) ≤ non_cm_effective_bound (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have linear_le_tower : l ≠ 2 := fun e => h_u_exists (e ▸ h_ramsey_bound)
  have h_witness_48 : l ≠ 3 := fun e => h_u_exists (e ▸ h_bound_33)
  have h_norm_bound_12 : 5 ≤ l := by
    by_contra hlt
    have h_pow_ne_zero := hl.two_le
    interval_cases l
    · exact linear_le_tower rfl
    · exact h_witness_48 rfl
    · exact absurd hl (by norm_num)
  by_cases ring_equiv_mul_div_identity : l = p
  · left
    rw [← ring_equiv_mul_div_identity]
    exact valuation_bound_11
  right
  have h_degree_5 : Q ≠ ⊤ := h_q_maximal.ne_top
  have h_roots_card_eq_degree : Nat.card (𝓞 K' ⧸ Q) = l := by
    rw [← h_intro_42, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  let : Field (𝓞 K' ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 K' ⧸ Q) := Nat.finite_of_card_ne_zero (h_roots_card_eq_degree ▸ hl.ne_zero)
  let : Fintype (𝓞 K' ⧸ Q) := Fintype.ofFinite _
  have h_card_le_g_2 : Fintype.card (𝓞 K' ⧸ Q) = l := by rw [← Nat.card_eq_fintype_card, h_roots_card_eq_degree]
  have kernel_nonzero : ∀ n : ℕ, n.Prime → n ≠ l → (n : 𝓞 K' ⧸ Q) ≠ 0 := by
    intro n hn hnl e
    refine h_degree_5 (coprime_elements_generate_unit_ideal ((Nat.coprime_primes hl hn).2 (Ne.symm hnl)) h_l_bound ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_natCast])
  let ζ : 𝓞 K' := ⟨z, hz.isIntegral (by norm_num)⟩
  have hζ : IsPrimitiveRoot ζ 12 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K') K') hz
      RingOfIntegers.coe_injective
  have nonzero_weight_existence_main_implication_chains_2 : (1 : 𝓞 K') + ζ ^ 6 = 0 := by
    have h2 : IsPrimitiveRoot (ζ ^ 6) 2 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)
    simpa [Finset.sum_range_succ, add_comm] using h2.geom_sum_eq_zero (by norm_num)
  have bounded_rational_projection_with_lifting_main_implication_chains : (1 : 𝓞 K') + ζ ^ 4 + ζ ^ 8 = 0 := by
    have h3 : IsPrimitiveRoot (ζ ^ 4) 3 := by
      simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 4 ∣ 12)
    have := h3.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
    linear_combination this
  set ω : 𝓞 K' ⧸ Q := Ideal.Quotient.mk Q ζ with hω
  have G_property_6 : 1 + ω ^ 6 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) nonzero_weight_existence_main_implication_chains_2
    simpa [hω] using this
  have pair_four_eq_and : 1 + ω ^ 4 + ω ^ 8 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) bounded_rational_projection_with_lifting_main_implication_chains
    simpa [hω] using this
  have f2 : (2 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using kernel_nonzero 2 Nat.prime_two (Ne.symm linear_le_tower)
  have parametric_hypotheses_imply_cardinality_bound : (3 : 𝓞 K' ⧸ Q) ≠ 0 := by
    simpa using kernel_nonzero 3 Nat.prime_three (Ne.symm h_witness_48)
  have h12 := card_f_minus_one_divisible_by_twelve ω G_property_6 pair_four_eq_and f2 parametric_hypotheses_imply_cardinality_bound
  rw [h_card_le_g_2] at h12
  have log_12_le_12 : l % 12 = 1 := by omega
  set f : 𝓞 K →+* 𝓞 K' := algebraMap (𝓞 K) (𝓞 K')
  have hlq : ((l : ℕ) : 𝓞 K) ∈ Q.comap f := by
    rw [Ideal.mem_comap, map_natCast]; exact h_l_bound
  have q_ne_bot : Q.comap f ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hlq
    exact hl.ne_zero (by exact_mod_cast hlq)
  let q : HeightOneSpectrum (𝓞 K) := ⟨Q.comap f, Ideal.IsPrime.comap f, q_ne_bot⟩
  have ext_implies_cohomological_dimension_growth_bound : Ideal.absNorm q.asIdeal = l := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact prime_quotient_card_preserved_under_comap f Q hl h_roots_card_eq_degree (Ideal.IsPrime.comap f).ne_top
  refine ⟨l, q, hl, h_norm_bound_12, ring_equiv_mul_div_identity, log_12_le_12, valuation_bound_11, ext_implies_cohomological_dimension_growth_bound, fun k => ?_⟩
  by_contra hk
  obtain ⟨l', h_exists_l, l'_property⟩ := h_span_eq_germ_submodule k q hk
  have h_l_in_t := hsub k h_exists_l
  have h_l_prime_in_q : ((l' : ℕ) : 𝓞 K') ∈ Q := by
    have := Ideal.mem_comap.1 l'_property
    rwa [map_natCast] at this
  exact h_degree_5 (coprime_elements_generate_unit_ideal
    ((Nat.coprime_primes hl (h_cd_positive l' h_l_in_t)).2 (fun e => h_u_exists (e ▸ h_l_in_t))) h_l_bound h_l_prime_in_q)

theorem height_bound_dichotomy_valuation_height_bounds_5 (all_evals_vanish : prime_splitting_existence) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K)
    (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456)
    (p : ℕ) :
    (p : ℝ) ≤ non_cm_effective_bound (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ non_cm_effective_bound (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, valuation_log_at q (x k) = 0 :=
  primitive_root_12_height_bound all_evals_vanish (IsCyclotomicExtension.zeta 12 K (CyclotomicField 12 K))
    (IsCyclotomicExtension.zeta_spec 12 K _) cyclotomic_12_degree_discriminant_bound.1
    cyclotomic_12_degree_discriminant_bound.2 x hx h hh hsum p

end valuation_height_bounds_4
