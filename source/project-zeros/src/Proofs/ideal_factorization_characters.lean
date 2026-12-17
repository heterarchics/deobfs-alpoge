import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.ideal_coprime_factorization
import Proofs.congruence_unit_subgroup

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

section Aux

open scoped Classical

open UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K]

private lemma normalized_factor_is_maximal_and_below (I q : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hq : q ∈ normalizedFactors I) : q.IsMaximal ∧ I ≤ q := by
  have zero_character_bounded_denominator : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
  rw [Ideal.mem_normalizedFactors_iff hI] at hq
  exact ⟨hq.1.isMaximal zero_character_bounded_denominator, hq.2⟩

private lemma count_zero_if_not_contained (I q : Ideal (𝓞 K)) (h : ¬ I ≤ q) :
    Multiset.count q (normalizedFactors I) = 0 := by
  by_cases hI : I = ⊥
  · exact absurd (hI ▸ bot_le) h
  exact Multiset.count_eq_zero.mpr fun hq => h (normalized_factor_is_maximal_and_below I q hI hq).2

private lemma ideal_eq_of_same_maximal_multiplicities (X Y : Ideal (𝓞 K)) (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (h : ∀ q : Ideal (𝓞 K), q.IsMaximal →
      Multiset.count q (normalizedFactors X) = Multiset.count q (normalizedFactors Y)) :
    X = Y := by
  have bounded_integer_matrix_span : normalizedFactors X = normalizedFactors Y := by
    ext q
    by_cases hq : q.IsMaximal
    · exact h q hq
    · rw [Multiset.count_eq_zero.mpr (fun hm => hq (normalized_factor_is_maximal_and_below X q hX hm).1),
        Multiset.count_eq_zero.mpr (fun hm => hq (normalized_factor_is_maximal_and_below Y q hY hm).1)]
  rw [← Ideal.prod_normalizedFactors_eq_self hX, ← Ideal.prod_normalizedFactors_eq_self hY, bounded_integer_matrix_span]

private lemma ideal_factorization_split_by_finset (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ A B : Ideal (𝓞 K), I = A * B ∧ maximal_ideals_covered K S A ∧ ideal_not_contained_in_finset K S B := by
  have key : ∀ N : Multiset (Ideal (𝓞 K)), N ≤ normalizedFactors I → ∀ Q : Ideal (𝓞 K),
      Q.IsMaximal → N.prod ≤ Q → ∃ a ∈ N, a = Q := by
    intro N hN Q hQ hle
    have hIN : I ≤ N.prod := by
      apply Ideal.le_of_dvd
      calc N.prod ∣ (normalizedFactors I).prod := Multiset.prod_dvd_prod_of_le hN
        _ = I := Ideal.prod_normalizedFactors_eq_self hI
    have h_log_height_nonneg_2 : Q ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIN.trans hle))
    have hpr : Prime Q := Ideal.prime_of_isPrime h_log_height_nonneg_2 hQ.isPrime
    obtain ⟨a, ha, hQa⟩ := hpr.exists_mem_multiset_dvd (Ideal.dvd_iff_le.mpr hle)
    refine ⟨a, ha, ?_⟩
    exact (normalized_factor_is_maximal_and_below I a hI (Multiset.mem_of_le hN ha)).1.eq_of_le hQ.ne_top
      (Ideal.le_of_dvd hQa)
  refine ⟨((normalizedFactors I).filter (· ∈ S)).prod,
    ((normalizedFactors I).filter (fun a => ¬ a ∈ S)).prod, ?_, ?_, ?_⟩
  · rw [Multiset.prod_filter_mul_prod_filter_not, Ideal.prod_normalizedFactors_eq_self hI]
  · intro Q hQ hle
    obtain ⟨a, ha, rfl⟩ := key _ (Multiset.filter_le _ _) Q hQ hle
    exact (Multiset.mem_filter.mp ha).2
  · intro p hp hle
    obtain ⟨a, ha, rfl⟩ := key _ (Multiset.filter_le _ _) p (hS p hp) hle
    exact (Multiset.mem_filter.mp ha).2 hp

omit [NumberField K] in
private lemma product_nonzero_implies_factors_nonzero (A B : Ideal (𝓞 K)) (h : A * B ≠ ⊥) : A ≠ ⊥ ∧ B ≠ ⊥ := by
  constructor <;> rintro rfl <;> simp at h

private lemma complement_factor_multiplicity_formula (S : Finset (Ideal (𝓞 K))) (I A B : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (product_eq_i : I = A * B) (hA : maximal_ideals_covered K S A) (hB : ideal_not_contained_in_finset K S B) (q : Ideal (𝓞 K))
    (hq : q.IsMaximal) :
    Multiset.count q (normalizedFactors B) =
      if q ∈ S then 0 else Multiset.count q (normalizedFactors I) := by
  obtain ⟨h_poly_coeff_nonneg, hB0⟩ := product_nonzero_implies_factors_nonzero A B (product_eq_i ▸ hI)
  split_ifs with q_in_set
  · exact count_zero_if_not_contained B q (hB q q_in_set)
  · rw [product_eq_i, normalizedFactors_mul h_poly_coeff_nonneg hB0, Multiset.count_add,
      count_zero_if_not_contained A q (fun h => q_in_set (hA q hq h)), zero_add]

private lemma membership_from_local_conditions (S : Finset (Ideal (𝓞 K))) (k : ℕ) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, artin_l_frobenius.congruence_subgroups_units.summand_weight K m p ≤ k) (z : 𝓞 K) (hz : ∀ p ∈ S, z ∈ p ^ k) :
    z ∈ m := by
  by_cases norm_nonneg_z : z = 0
  · rw [norm_nonneg_z]; exact m.zero_mem
  have hs0 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    dvd_iff_normalizedFactors_le_normalizedFactors hm hs0, Multiset.le_iff_count]
  intro q
  by_cases hq : q ∈ normalizedFactors m
  · obtain ⟨hqm, integrality_iff_real_cast⟩ := normalized_factor_is_maximal_and_below m q hm hq
    have q_in_set := hsupp q hqm integrality_iff_real_cast
    have hirr : Irreducible q := (prime_of_normalized_factor q hq).irreducible
    have zero_character_bounded_denominator : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
    have hdvd : q ^ k ∣ Ideal.span {z} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hz q q_in_set))
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k zero_character_bounded_denominator) hs0).mp hdvd
    have hc := Multiset.count_le_of_le q hle
    rw [normalizedFactors_of_irreducible_pow hirr, normalize_eq, Multiset.count_replicate_self] at hc
    exact (hk q q_in_set).trans hc
  · rw [Multiset.count_eq_zero.mpr hq]; exact Nat.zero_le _

end Aux


variable {K : Type} [Field K] [NumberField K]

theorem existence_of_character_extension_congruence_subgroups_and_frobenius (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : artin_l_frobenius.congruence_subgroups_units.ideal_divisibility_property K (· ∈ S)) (d : HeckeCharacter K) (finrank_eq_2 : d.real_infinite_places = ∅)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, artin_l_frobenius.congruence_subgroups_units.summand_weight K d.modulus p ≤ k)
    (hd : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I d.modulus → d.toFun I ^ n = 1) :
    ∃ θ : Kˣ ⧸ combined_subgroup K n S k →* ℂˣ, ∀ ρ : Ideal (𝓞 K) → Kˣ ⧸ combined_subgroup K n S k,
      consistent_quotient_map K n S k ρ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ideal_not_contained_in_finset K S I → (θ (ρ I) : ℂ) = d.toFun I := by
  classical
  obtain ⟨δ, hδ⟩ := dirichlet_character_ideal_factorization d S hS hsupp
  have hcop : ∀ B : Ideal (𝓞 K), ideal_not_contained_in_finset K S B → IsCoprime B d.modulus := by
    intro B hB
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ h
    exact hB Q (hsupp Q hQ (le_sup_right.trans hle)) (le_sup_left.trans hle)
  have kernel_nonzero_2 : ∀ x : 𝓞 K, x ≠ 0 → (x : K) ≠ 0 := fun x hx => RingOfIntegers.coe_ne_zero_iff.mpr hx
  have h_deformation : ∀ x : 𝓞 K, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have existence_special_eigenvector : ∀ x : 𝓞 K, (∀ p ∈ S, x ∉ p) → ideal_not_contained_in_finset K S (Ideal.span {x}) :=
    fun x hx p hp h => hx p hp ((Ideal.span_singleton_le_iff_mem _).mp h)
  have fraction_surj : ∀ v : Kˣ, ∃ r s : 𝓞 K, ∃ (hr : r ≠ 0) (hs : s ≠ 0),
      v = Units.mk0 (r : K) (kernel_nonzero_2 r hr) * (Units.mk0 (s : K) (kernel_nonzero_2 s hs))⁻¹ ∧
        (v : K) * (s : K) = (r : K) := by
    intro v
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (v : K)
    have hs : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    have hr : r ≠ 0 := by
      rintro rfl
      rw [map_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact v.ne_zero h
      · exact hs (RingOfIntegers.coe_eq_zero_iff.mp h)
    refine ⟨r, s, hr, hs, ?_, h⟩
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [eq_mul_inv_iff_mul_eq₀ (kernel_nonzero_2 _ hs)]
    exact h
  have complex_sign_to_zmod2 : ∀ (x : 𝓞 K) (hx : x ≠ 0), ∃ B : Ideal (𝓞 K), ideal_not_contained_in_finset K S B ∧ B ≠ ⊥ ∧
      (∃ A, Ideal.span {x} = A * B ∧ maximal_ideals_covered K S A) ∧
        (δ (Units.mk0 (x : K) (kernel_nonzero_2 x hx)) : ℂ) = d.toFun B := by
    intro x hx
    obtain ⟨A, B, hAB, hA, hB⟩ := ideal_factorization_split_by_finset S hS _ (h_deformation x hx)
    exact ⟨B, hB, (product_nonzero_implies_factors_nonzero A B (hAB ▸ h_deformation x hx)).2, ⟨A, hAB, hA⟩,
      hδ x _ A B rfl hAB hA hB⟩
  have existence_of_differentiable_determinant_function : combined_subgroup K n S k ≤ δ.ker := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro u ⟨v, rfl⟩
      rw [MonoidHom.mem_ker]
      have house_pow_le_pow_house : ∀ (x : 𝓞 K) (hx : x ≠ 0), δ (Units.mk0 (x : K) (kernel_nonzero_2 x hx)) ^ n = 1 := by
        intro x hx
        obtain ⟨B, hB, hB0, -, boolean_component_weight⟩ := complex_sign_to_zmod2 x hx
        ext
        rw [Units.val_pow_eq_pow_val, boolean_component_weight, Units.val_one]
        exact hd B hB0 (hcop B hB)
      obtain ⟨r, s, hr, hs, boolean_component_weight, -⟩ := fraction_surj v
      rw [powMonoidHom_apply, map_pow, boolean_component_weight, map_mul, map_inv, mul_pow, inv_pow, house_pow_le_pow_house r hr,
        house_pow_le_pow_house s hs, inv_one, mul_one]
    · intro γ hγ
      rw [MonoidHom.mem_ker]
      have h_gamma_one_zero : ∀ p ∈ S, ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (γ : K) * (y : K) = (x : K) ∧
          x - y ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        unfold congruence_subgroup_intersection at hγ
        rw [Subgroup.mem_iInf] at hγ
        exact (artin_l_frobenius.congruence_subgroups_units.unit_membership_in_congruence_subgroup p k γ).mp (Subgroup.mem_iInf.mp (hγ p) hp)
      choose! normalized_sequence height_bound_from_derivations_weight_support_and_adic_conditions hxf hyf h_extra_condition_2 w_choice_2 using h_gamma_one_zero
      obtain ⟨s, hs0, hsS, w, hw⟩ : ∃ s : 𝓞 K, s ≠ 0 ∧ (∀ p ∈ S, s ∉ p) ∧
          ∃ w : 𝓞 K, (s : K) * (γ : K) = (w : K) := by
        by_cases h_house_bound_10 : S = ∅
        · obtain ⟨r, s, hr, hs, -, hrs⟩ := fraction_surj γ
          exact ⟨s, hs, by simp [h_house_bound_10], r, by rw [mul_comm]; exact hrs⟩
        · let D : Ideal (𝓞 K) := Ideal.span {t | ∃ p ∈ S, t = height_bound_from_derivations_weight_support_and_adic_conditions p}
          have hD : ∀ t ∈ D, ∃ w : 𝓞 K, (t : K) * (γ : K) = (w : K) := by
            intro t ht
            induction ht using Submodule.span_induction with
            | mem t ht =>
              obtain ⟨p, hp, rfl⟩ := ht
              exact ⟨normalized_sequence p, by rw [mul_comm]; exact h_extra_condition_2 p hp⟩
            | zero => exact ⟨0, by simp⟩
            | add a b _ _ ha hb =>
              obtain ⟨q_coeff_base, hwa⟩ := ha
              obtain ⟨bound_n_H, hwb⟩ := hb
              refine ⟨q_coeff_base + bound_n_H, ?_⟩
              rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_add,
                map_add, add_mul]
              exact congrArg₂ (· + ·) hwa hwb
            | smul c a _ ha =>
              obtain ⟨q_coeff_base, hwa⟩ := ha
              refine ⟨c * q_coeff_base, ?_⟩
              rw [smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
                map_mul, map_mul, mul_assoc]
              exact congrArg _ hwa
          have h_prime_2 : ∀ p ∈ S, IsCoprime D p := by
            intro p hp
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra h
            have heq := (hS p hp).eq_of_le h le_sup_right
            have hmem : height_bound_from_derivations_weight_support_and_adic_conditions p ∈ D ⊔ p := Ideal.mem_sup_left (Ideal.subset_span ⟨p, hp, rfl⟩)
            rw [← heq] at hmem
            exact hyf p hp hmem
          have hcp : IsCoprime D (∏ p ∈ S, p) := IsCoprime.prod_right h_prime_2
          rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcp
          obtain ⟨s, h_pow_2, t, ht, hst⟩ := hcp
          have hsS : ∀ p ∈ S, s ∉ p := by
            intro p hp homogeneous_submodule_as_span
            have htp : t ∈ p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hp) ht
            exact (hS p hp).ne_top ((Ideal.eq_top_iff_one _).mpr (hst ▸ p.add_mem homogeneous_submodule_as_span htp))
          obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr h_house_bound_10
          exact ⟨s, fun h => hsS p0 hp0 (h ▸ p0.zero_mem), hsS, hD s h_pow_2⟩
      have hr0 : w ≠ 0 := by
        rintro rfl
        have h0 : ((0 : 𝓞 K) : K) = 0 := map_zero _
        rw [h0, mul_eq_zero] at hw
        exact hw.elim (kernel_nonzero_2 s hs0) γ.ne_zero
      have hwy : ∀ p ∈ S, w * height_bound_from_derivations_weight_support_and_adic_conditions p = s * normalized_sequence p := by
        intro p hp
        have h1 := h_extra_condition_2 p hp
        apply RingOfIntegers.coe_injective
        rw [map_mul, map_mul]
        linear_combination (-((height_bound_from_derivations_weight_support_and_adic_conditions p : 𝓞 K) : K)) * hw + (s : K) * h1
      have hrS : ∀ p ∈ S, w ∉ p := by
        intro p hp hwp
        have := (hS p hp).isPrime
        have h2 : s * normalized_sequence p ∈ p := hwy p hp ▸ p.mul_mem_right _ hwp
        rcases Ideal.IsPrime.mem_or_mem ‹_› h2 with h | h
        exacts [hsS p hp h, hxf p hp h]
      have h_diff_in_ideal : ∀ p ∈ S, w - s ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        have h1 : (w - s) * height_bound_from_derivations_weight_support_and_adic_conditions p ∈ p ^ k := by
          have e : (w - s) * height_bound_from_derivations_weight_support_and_adic_conditions p = s * (normalized_sequence p - height_bound_from_derivations_weight_support_and_adic_conditions p) := by
            rw [sub_mul, hwy p hp]; ring
          rw [e]; exact Ideal.mul_mem_left _ _ (w_choice_2 p hp)
        rcases Ideal.IsPrime.mem_pow_mul p h1 with h | h
        exacts [h, absurd h (hyf p hp)]
      have h_wm_formula : w - s ∈ d.modulus :=
        membership_from_local_conditions S k d.modulus d.modulus_ne_bot hsupp hk _ h_diff_in_ideal
      obtain ⟨a, ha0, ha⟩ : ∃ a : 𝓞 K, a ≠ 0 ∧ s * a - 1 ∈ d.modulus := by
        have hc := hcop _ (existence_special_eigenvector s hsS)
        rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hc
        obtain ⟨one_le_y_x, hy1, y2, hy2, hy⟩ := hc
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
        have hsa : s * a - 1 ∈ d.modulus := by
          have e : s * a - 1 = -y2 := by linear_combination hy
          rw [e]; exact d.modulus.neg_mem hy2
        by_cases ha0 : a = 0
        · refine ⟨1, one_ne_zero, ?_⟩
          have h1 : (1 : 𝓞 K) ∈ d.modulus := by simpa [ha0] using d.modulus.neg_mem hsa
          rw [(Ideal.eq_top_iff_one _).mpr h1]; exact Submodule.mem_top
        · exact ⟨a, ha0, hsa⟩
      have H_product_rule : ∀ x : 𝓞 K, x ≠ 0 → x * a - 1 ∈ d.modulus →
          d.toFun (Ideal.span {x}) * d.toFun (Ideal.span {a}) = 1 := by
        intro x hx hxa
        rw [← d.map_mul, Ideal.span_singleton_mul_span_singleton,
          d.map_span _ (mul_ne_zero hx ha0) hxa, finrank_eq_2, Finset.prod_empty]
      have hwa : w * a - 1 ∈ d.modulus := by
        have e : w * a - 1 = (w - s) * a + (s * a - 1) := by ring
        rw [e]; exact d.modulus.add_mem (d.modulus.mul_mem_right _ h_wm_formula) ha
      have h1 := H_product_rule w hr0 hwa
      have h2 := H_product_rule s hs0 ha
      have hda : d.toFun (Ideal.span {a}) ≠ 0 := fun h => by
        rw [h, mul_zero] at h2; exact zero_ne_one h2
      have heq : d.toFun (Ideal.span {w}) = d.toFun (Ideal.span {s}) :=
        mul_right_cancel₀ hda (h1.trans h2.symm)
      have h_delta_orthogonality : ∀ (x : 𝓞 K) (hx : x ≠ 0), (∀ p ∈ S, x ∉ p) →
          (δ (Units.mk0 (x : K) (kernel_nonzero_2 x hx)) : ℂ) = d.toFun (Ideal.span {x}) := by
        intro x hx hxS
        refine hδ x _ ⊤ _ rfl (by rw [Ideal.top_mul]) ?_ (existence_special_eigenvector x hxS)
        intro Q hQ hle
        exact (hQ.ne_top (top_le_iff.mp hle)).elim
      have hγ' : γ = Units.mk0 (w : K) (kernel_nonzero_2 w hr0) * (Units.mk0 (s : K) (kernel_nonzero_2 s hs0))⁻¹ := by
        ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [eq_mul_inv_iff_mul_eq₀ (kernel_nonzero_2 s hs0), mul_comm]
        exact hw
      rw [hγ', map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [h_delta_orthogonality w hr0 hrS, h_delta_orthogonality s hs0 hsS, heq]
    · intro u hu
      rw [MonoidHom.mem_ker]
      obtain ⟨r, s, hr, hs, boolean_component_weight, hrs⟩ := fraction_surj u
      obtain ⟨main_quantity, log_height_bound_7, h_mass, ⟨height_bound_number_field, a_le_b, h_twenty_over_r_lt_a⟩, coord_i_le_k_sq⟩ := complex_sign_to_zmod2 r hr
      obtain ⟨term_index_type, hBs, cartan_nonneg, ⟨As, h_as_exists, hAs⟩, hvs⟩ := complex_sign_to_zmod2 s hs
      have hB : main_quantity = term_index_type := by
        apply ideal_eq_of_same_maximal_multiplicities main_quantity term_index_type h_mass cartan_nonneg
        intro q hq
        rw [complement_factor_multiplicity_formula S _ height_bound_number_field main_quantity (h_deformation r hr) a_le_b h_twenty_over_r_lt_a log_height_bound_7 q hq,
          complement_factor_multiplicity_formula S _ As term_index_type (h_deformation s hs) h_as_exists hAs hBs q hq]
        split_ifs with q_in_set
        · rfl
        · have q_le_u : u ∈ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K q 0 := by
            unfold artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup at hu
            rw [Subgroup.mem_iInf] at hu
            exact Subgroup.mem_iInf.mp (hu q) ⟨hq, q_in_set⟩
          have := hq.isPrime
          obtain ⟨x, y, hx, hy, hxy, -⟩ := (artin_l_frobenius.congruence_subgroups_units.unit_membership_in_congruence_subgroup q 0 u).mp q_le_u
          have hx0 : x ≠ 0 := fun h => hx (h ▸ q.zero_mem)
          have hy0 : y ≠ 0 := fun h => hy (h ▸ q.zero_mem)
          have hint : r * y = s * x := by
            apply RingOfIntegers.coe_injective
            rw [map_mul, map_mul]
            linear_combination (-(y : K)) * hrs + (s : K) * hxy
          have h := congrArg
            (fun z => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})))
            hint
          simp only [← Ideal.span_singleton_mul_span_singleton] at h
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (h_deformation r hr) (h_deformation y hy0),
            UniqueFactorizationMonoid.normalizedFactors_mul (h_deformation s hs) (h_deformation x hx0),
            Multiset.count_add, Multiset.count_add,
            count_zero_if_not_contained (Ideal.span {y}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            count_zero_if_not_contained (Ideal.span {x}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            add_zero, add_zero] at h
          exact h
      rw [boolean_component_weight, map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [coord_i_le_k_sq, hvs, hB]
  refine ⟨QuotientGroup.lift _ δ existence_of_differentiable_determinant_function, ?_⟩
  intro ρ hρ I hI hIS
  obtain ⟨J, a, b, ha, hb, left_kernel_of_one_minus_eps, hab, h_smooth_perturbation⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat I hI
  have hu : ((Units.mk0 (b : K) (kernel_nonzero_2 b hb) * (Units.mk0 (a : K) (kernel_nonzero_2 a ha))⁻¹ : Kˣ) : K) *
      (a : K) = b := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel_right₀ (kernel_nonzero_2 a ha) _
  rw [hρ I J a b _ hI left_kernel_of_one_minus_eps ha h_smooth_perturbation hab hu, QuotientGroup.lift_mk, map_mul, map_inv]
  obtain ⟨galois_orbit_integer_forms, h_sq_eq, h_second_component_7, ⟨holds_for_all_large_primes_def, h_sign_data, hAa⟩, hva⟩ := complex_sign_to_zmod2 a ha
  obtain ⟨q_expansion_image_ball, h_extra_bound_3, h_sign_image_ball, ⟨Ab, h_sign, prod_in_weight_submodule⟩, hvb⟩ := complex_sign_to_zmod2 b hb
  have hBI : galois_orbit_integer_forms * I = q_expansion_image_ball := by
    apply ideal_eq_of_same_maximal_multiplicities _ _ (fun h => (Ideal.mul_eq_bot.mp h).elim h_second_component_7 hI) h_sign_image_ball
    intro q hq
    rw [UniqueFactorizationMonoid.normalizedFactors_mul h_second_component_7 hI, Multiset.count_add,
      complement_factor_multiplicity_formula S _ holds_for_all_large_primes_def galois_orbit_integer_forms (h_deformation a ha) h_sign_data hAa h_sq_eq q hq,
      complement_factor_multiplicity_formula S _ Ab q_expansion_image_ball (h_deformation b hb) h_sign prod_in_weight_submodule h_extra_bound_3 q hq]
    split_ifs with q_in_set
    · rw [count_zero_if_not_contained I q (hIS q q_in_set)]
    · have h := congrArg (fun X => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors X)) hab
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (h_deformation a ha) hI,
        UniqueFactorizationMonoid.normalizedFactors_mul (h_deformation b hb) left_kernel_of_one_minus_eps, Multiset.count_add,
        Multiset.count_add, count_zero_if_not_contained J q (fun h => q_in_set (h_smooth_perturbation q hq h)), add_zero] at h
      exact h
  rw [Units.val_mul, Units.val_inv_eq_inv_val, hvb, hva, ← hBI, d.map_mul]
  have hda : d.toFun galois_orbit_integer_forms ≠ 0 := fun h => ((d.eq_zero_iff galois_orbit_integer_forms h_second_component_7).mp h) (hcop galois_orbit_integer_forms h_sq_eq)
  rw [mul_comm (d.toFun galois_orbit_integer_forms), mul_assoc, mul_inv_cancel₀ hda, mul_one]

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
