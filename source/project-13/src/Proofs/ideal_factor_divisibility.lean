import Proofs.local_height_telescoping

open NumberField UniqueFactorizationMonoid

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private lemma filtered_normalized_factors_prod_dvd (p : Ideal R → Prop) [DecidablePred p] {I : Ideal R} (hI : I ≠ 0) :
    ((normalizedFactors I).filter p).prod ∣ I := by
  have h := prod_normalizedFactors hI
  rw [associated_iff_eq] at h
  conv_rhs => rw [← h]
  exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)

private lemma normalized_factors_filter_prod_idempotent (p : Ideal R → Prop) [DecidablePred p] (I : Ideal R) :
    normalizedFactors ((normalizedFactors I).filter p).prod = (normalizedFactors I).filter p :=
  normalizedFactors_prod_of_prime fun q hq =>
      prime_of_normalized_factor q (Multiset.mem_of_mem_filter hq)

private lemma filtered_normalized_factors_prod_nonzero (p : Ideal R → Prop) [DecidablePred p] {I : Ideal R}
    (hI : I ≠ 0) :
    ((normalizedFactors I).filter p).prod ≠ 0 :=
  ne_zero_of_dvd_ne_zero hI (filtered_normalized_factors_prod_dvd p hI)

private lemma filtered_factor_product_le_maximal_implies_p (p : Ideal R → Prop) [DecidablePred p] {I 𝔪 : Ideal R}
    (h_ne_top_2 : 𝔪.IsMaximal)
    (h : ((normalizedFactors I).filter p).prod ≤ 𝔪) : p 𝔪 := by
  obtain ⟨q, hq, h_prod_le⟩ := (Ideal.IsPrime.multiset_prod_le h_ne_top_2.isPrime).1 h
  have hprime := prime_of_normalized_factor q (Multiset.mem_of_mem_filter hq)
  have hmax : q.IsMaximal := (Ideal.isPrime_of_prime hprime).isMaximal hprime.ne_zero
  rw [← hmax.eq_of_le h_ne_top_2.ne_top h_prod_le]
  exact Multiset.of_mem_filter hq

variable {k : ℕ} [DecidableEq (Ideal R)] (U : Fin k → Ideal R) (hU : ∀ v, U v ≠ 0)
  (w : Ideal R → Fin k)
  (hw : ∀ 𝔭 v, (normalizedFactors (U v)).count 𝔭 ≤ (normalizedFactors (U (w 𝔭))).count 𝔭)
include hU hw

private lemma normalized_factor_dvd_ideal {v v' : Fin k} {G : Ideal R} (hG : G ≤ U v ⊔ U v') :
    ((normalizedFactors (U v)).filter (w · = v')).prod ∣ G := by
  rw [Ideal.dvd_iff_le]
  refine hG.trans (sup_le (Ideal.le_of_dvd (filtered_normalized_factors_prod_dvd _ (hU v))) (Ideal.le_of_dvd ?_))
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (filtered_normalized_factors_prod_nonzero _ (hU v)) (hU v'),
    normalized_factors_filter_prod_idempotent, Multiset.le_iff_count]
  intro 𝔭
  rw [Multiset.count_filter]
  split_ifs with h
  · rw [← h]
    exact hw 𝔭 v
  · exact Nat.zero_le _

private lemma ideal_divisibility_bound_main_estimates_and_descent_3 (G : Fin k → Fin k → Ideal R) (h_min_spec : ∀ v v', G v v' ≠ 0)
    (hG : ∀ v v', v ≠ v' → G v v' ≤ U v ⊔ U v') (v : Fin k) :
    U v ∣ ((normalizedFactors (U v)).filter (w · = v)).prod * ∏ v' ∈ Finset.univ.erase v,
        G v v' := by
  have ha := filtered_normalized_factors_prod_nonzero (w · = v) (hU v)
  have hP : ∏ v' ∈ Finset.univ.erase v, G v v' ≠ 0 := Finset.prod_ne_zero_iff.2 fun v' _ => h_min_spec v v'
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (hU v) (mul_ne_zero ha hP),
      normalizedFactors_mul ha hP,
    normalized_factors_filter_prod_idempotent, Multiset.le_iff_count]
  intro 𝔭
  rw [Multiset.count_add, Multiset.count_filter]
  split_ifs with h
  · exact Nat.le_add_right _ _
  · have hmem : w 𝔭 ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
    have h2 := (normalized_factor_dvd_ideal U hU w hw (hG v (w 𝔭) (Ne.symm h))).trans
      (Finset.dvd_prod_of_mem (G v) hmem)
    have hc := Multiset.count_le_of_le 𝔭
      ((dvd_iff_normalizedFactors_le_normalizedFactors (filtered_normalized_factors_prod_nonzero _ (hU v)) hP).1 h2)
    simp only [normalized_factors_filter_prod_idempotent, Multiset.count_filter, ↓reduceIte] at hc
    exact hc.trans (Nat.le_add_left _ _)

end Dedekind

section Field

variable {F : Type} [Field F] [NumberField F]

private lemma abs_norm_span_int (D : ℤ) :
    Ideal.absNorm (Ideal.span {(D : 𝓞 F)}) = D.natAbs ^ Module.finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 F)) D, Algebra.norm_algebraMap,
    NumberField.RingOfIntegers.rank, Int.natAbs_pow]

private lemma prime_span_ne_top (ℓ : ℕ) [Fact ℓ.Prime] : Ideal.span {(ℓ : 𝓞 F)} ≠ ⊤ := by
  intro h
  have h1 := Ideal.absNorm_eq_one_iff.2 h
  rw [← Int.cast_natCast, abs_norm_span_int, Int.natAbs_natCast, pow_eq_one_iff] at h1
  rcases h1 with h1 | h1
  · exact (Fact.out : ℓ.Prime).one_lt.ne' h1
  · exact (Module.finrank_pos (R := ℚ) (M := F)).ne' h1

private lemma prime_not_divides_abs_norm_coprime (ℓ : ℕ) [Fact ℓ.Prime] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (h : I ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤) : ¬ ℓ ∣ Ideal.absNorm I := by
  intro hd
  have : Finite (𝓞 F ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1
      (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' ℓ hd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : (ℓ : 𝓞 F) * y ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx,
        addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 F) ∈ I ⊔ Ideal.span {(ℓ : 𝓞 F)} := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hj
  have hyI : y ∈ I := by
    have e : y = y * i + c * ((ℓ : 𝓞 F) * y) := by linear_combination (-y) * hij
    rw [e]
    exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ hy)
  rw [(Ideal.Quotient.eq_zero_iff_mem).2 hyI, addOrderOf_zero] at hx
  exact (Fact.out : ℓ.Prime).one_lt.ne hx

private lemma ideal_factor_coprime_to_prime (ℓ : ℕ) [Fact ℓ.Prime] {𝔞 : Ideal (𝓞 F)} (depth_dist_bound : 𝔞 ≠ 0) :
    ∃ (a : 𝓞 F) (𝔟 : Ideal (𝓞 F)), a ≠ 0 ∧ 𝔟 ≠ ⊥ ∧ Ideal.span {a} = 𝔞 * 𝔟 ∧
      𝔟 ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤ := by
  have hL : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq
      (Ideal.mul_le_left : 𝔞 * Ideal.span {(ℓ : 𝓞 F)} ≤ 𝔞)
    (mul_ne_zero depth_dist_bound hL)
  have hmem : a ∈ 𝔞 := by
    rw [← ha]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  obtain ⟨𝔟, h_basis_le⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  have htop : 𝔟 ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤ := by
    have e : 𝔞 * (Ideal.span {(ℓ : 𝓞 F)} ⊔ 𝔟) = 𝔞 * ⊤ := by
      rw [Ideal.mul_sup, ← h_basis_le, ha, Ideal.mul_top]
    rw [sup_comm]
    exact mul_left_cancel₀ depth_dist_bound e
  have hb : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [bot_sup_eq] at htop
    exact prime_span_ne_top ℓ htop
  refine ⟨a, 𝔟, ?_, hb, h_basis_le, htop⟩
  rintro rfl
  refine mul_ne_zero depth_dist_bound (by rwa [Ideal.zero_eq_bot]) ?_
  rw [← h_basis_le, Ideal.span_singleton_eq_bot.2 rfl, Ideal.zero_eq_bot]

private lemma height_log_norm_formula_2 {x : 𝓞 F} (hx : x ≠ 0) :
    bounded_height_framework.algebraic_number_theory_minkowski.normalized_norm x = Real.log (Ideal.absNorm (Ideal.span {x})) / Module.finrank ℚ F := by
  have h0 : Algebra.norm ℤ x ≠ 0 := by
    rw [← Int.natAbs_ne_zero, ← Ideal.absNorm_span_singleton, Ne, Ideal.absNorm_eq_zero_iff,
      Ideal.span_singleton_eq_bot]
    exact hx
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs h0
  rw [bounded_height_framework.algebraic_number_theory_minkowski.normalized_norm, bounded_height_framework.negation_vector, max_eq_right h1, Ideal.absNorm_span_singleton,
      Nat.cast_natAbs,
    Int.cast_abs]

end Field

private def primes_to_nat_embedding_main_estimates_and_descent : Nat.Primes ↪ ℕ := ⟨fun ℓ => (ℓ : ℕ), fun _ _ h => Subtype.ext h⟩

private lemma sum_log_weighted_monotone (𝔓 : Finset Nat.Primes) (m : ℕ) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) ≤ Real.log m := by
  have e : ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) =
      ∑ p ∈ 𝔓.map primes_to_nat_embedding_main_estimates_and_descent, Real.log p * (m.factorization p : ℝ) := by
    rw [Finset.sum_map]
    rfl
  have hnn : ∀ p : ℕ, 0 ≤ Real.log p * (m.factorization p : ℝ) := fun p =>
    mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  rw [e, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  calc _ ≤ ∑ p ∈ 𝔓.map primes_to_nat_embedding_main_estimates_and_descent ∪ m.primeFactors, Real.log p * (m.factorization p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ => hnn p
    _ = ∑ p ∈ m.primeFactors, Real.log p * (m.factorization p : ℝ) := by
        refine (Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
        simp [hp]
    _ = _ := Finset.sum_congr rfl fun p _ => mul_comm _ _

private lemma sum_log_primes_eq_log_m (𝔓 : Finset Nat.Primes) {m : ℕ}
    (h : ∀ p ∈ m.primeFactors, ∃ ℓ ∈ 𝔓, (ℓ : ℕ) = p) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) = Real.log m := by
  have e : ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) =
      ∑ p ∈ 𝔓.map primes_to_nat_embedding_main_estimates_and_descent, Real.log p * (m.factorization p : ℝ) := by
    rw [Finset.sum_map]
    rfl
  rw [e, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hsub : m.primeFactors ⊆ 𝔓.map primes_to_nat_embedding_main_estimates_and_descent := fun p hp => by
    obtain ⟨ℓ, hℓ, rfl⟩ := h p hp
    exact Finset.mem_map_of_mem _ hℓ
  rw [← Finset.sum_subset hsub fun p _ hp => ?_]
  · exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    simp [hp]

private lemma log_factorization_subadditive (𝔓 : Finset Nat.Primes) {a b c : ℕ} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a ∣ b * c) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (a.factorization ℓ : ℝ) ≤
      ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (b.factorization ℓ : ℝ) + ∑ ℓ ∈ 𝔓,
          Real.log (ℓ : ℕ) * (c.factorization ℓ : ℝ) := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero hb hc) h
  have hle := (Nat.factorization_le_iff_dvd ha (mul_ne_zero hb hc)).2 h
  rw [Nat.factorization_mul hb hc] at hle
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  exact_mod_cast hle ℓ

theorem approximation_with_prime_factors_main_estimates_and_descent_3 : approximation_with_prime_factors_main_estimates_and_descent_2 := by
  intro F _ _ k u X hu hX hD
  classical
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · exact ⟨∅, fun _ v => isEmptyElim v, fun ℓ hℓ => absurd hℓ (Finset.notMem_empty ℓ),
      fun _ v => isEmptyElim v, fun _ v => isEmptyElim v, fun v => isEmptyElim v⟩
  have hnpos : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set U : Fin k → Ideal (𝓞 F) := fun v => Ideal.span {u v} with submatrix_def
  have hU : ∀ v, U v ≠ 0 := fun v => by
    rw [submatrix_def, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hu v
  have hmax : ∀ 𝔭 : Ideal (𝓞 F), ∃ w, ∀ v,
      (normalizedFactors (U v)).count 𝔭 ≤ (normalizedFactors (U w)).count 𝔭 := fun 𝔭 => by
    obtain ⟨w, -, hw⟩ := Finset.exists_max_image Finset.univ
        (fun v => (normalizedFactors (U v)).count 𝔭)
      Finset.univ_nonempty
    exact ⟨w, fun v => hw v (Finset.mem_univ v)⟩
  choose w hw using hmax
  have hD' : ∀ v v', ∃ D : ℤ, v ≠ v' → D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u v'} :=
    fun v v' => by
      by_cases h : v = v'
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨D, hD⟩ := hD h
        exact ⟨D, fun _ => hD⟩
  choose D h_prime_2 using hD'
  set G : Fin k → Fin k → Ideal (𝓞 F) :=
      fun v v' => if v = v' then 1 else Ideal.span {(D v v' : 𝓞 F)} with h_zero
  have h_min_spec : ∀ v v', G v v' ≠ 0 := fun v v' => by
    by_cases h : v = v'
    · simp [h_zero, h]
    · simp only [h_zero, h, ↓reduceIte, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot,
          Int.cast_eq_zero]
      exact (h_prime_2 v v' h).1
  have hG : ∀ v v', v ≠ v' → G v v' ≤ U v ⊔ U v' := fun v v' h => by
    simp only [h_zero, submatrix_def, h, ↓reduceIte]
    rw [Ideal.span_singleton_le_iff_mem, ← Ideal.span_insert]
    exact (h_prime_2 v v' h).2.2
  set A : Fin k → Ideal (𝓞 F) := fun v => ((normalizedFactors (U v)).filter (w · = v)).prod
  have h_poly_coeff_nonneg : ∀ v, A v ≠ 0 := fun v => filtered_normalized_factors_prod_nonzero _ (hU v)
  have h_a_dvd_u : ∀ v, A v ∣ U v := fun v => filtered_normalized_factors_prod_dvd _ (hU v)
  have h_u_divides_x : ∀ v, U v ∣ A v * ∏ v' ∈ Finset.univ.erase v, G v v' :=
    ideal_divisibility_bound_main_estimates_and_descent_3 U hU w hw G h_min_spec hG
  have hgen : ∀ (ℓ : Nat.Primes) v, ∃ (a : 𝓞 F) (𝔟 : Ideal (𝓞 F)), a ≠ 0 ∧ 𝔟 ≠ ⊥ ∧
      Ideal.span {a} = A v * 𝔟 ∧ 𝔟 ⊔ Ideal.span {((ℓ : ℕ) : 𝓞 F)} = ⊤ := fun ℓ v => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    exact ideal_factor_coprime_to_prime (ℓ : ℕ) (h_poly_coeff_nonneg v)
  choose a 𝔟 ha0 hprop ha h_basis_le using hgen
  set T : Finset ℕ := Finset.univ.biUnion fun v => (Algebra.norm ℤ (u v)).natAbs.primeFactors
  refine ⟨T.subtype Nat.Prime, a, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨v, -, boolean_component_weight⟩ := Finset.mem_biUnion.1 (Finset.mem_subtype.1 hℓ)
    exact ⟨v, Int.ofNat_dvd_left.2 (Nat.dvd_of_mem_primeFactors boolean_component_weight)⟩
  · intro ℓ v
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    refine ⟨ha0 ℓ v, Ideal.absNorm (𝔟 ℓ v), prime_not_divides_abs_norm_coprime (ℓ : ℕ) (hprop ℓ v) (h_basis_le ℓ v), ?_⟩
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd,
        ← Ideal.span_singleton_mul_span_singleton, ha,
      mul_comm (Ideal.span _)]
    exact mul_dvd_mul (h_a_dvd_u v) (Ideal.dvd_iff_le.2
        ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.absNorm_mem _)))
  · intro ℓ v v' hvv'
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    set J := Ideal.span {a ℓ v} ⊔ Ideal.span {a ℓ v'} with def_j_eq
    have j_squared_eq_neg_one : J ≠ ⊥ := fun h => ha0 ℓ v (by
      rw [← Ideal.span_singleton_eq_bot]
      exact le_bot_iff.1 (h ▸ le_sup_left))
    have left_kernel_of_one_minus_eps : J ⊔ Ideal.span {((ℓ : ℕ) : 𝓞 F)} = ⊤ := by
      by_contra kernel_nonzero
      obtain ⟨𝔪, h_ne_top_2, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
      have key : ∀ v₀, Ideal.span {a ℓ v₀} ≤ 𝔪 → w 𝔪 = v₀ := fun v₀ h => by
        rw [ha] at h
        rcases h_ne_top_2.isPrime.mul_le.1 h with h | h
        · exact filtered_factor_product_le_maximal_implies_p (w · = v₀) h_ne_top_2 h
        · refine absurd (top_le_iff.1 ?_) h_ne_top_2.ne_top
          rw [← h_basis_le ℓ v₀]
          exact sup_le h (le_sup_right.trans hle)
      exact hvv' ((key v (le_sup_left.trans (le_sup_left.trans hle))).symm.trans
        (key v' (le_sup_right.trans (le_sup_left.trans hle))))
    obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.1 (Ideal.absNorm_mem J)
    obtain ⟨x₁, rfl⟩ := Ideal.mem_span_singleton'.1 hy₁
    obtain ⟨x₂, rfl⟩ := Ideal.mem_span_singleton'.1 hy₂
    exact ⟨x₁, x₂, Ideal.absNorm J, prime_not_divides_abs_norm_coprime (ℓ : ℕ) j_squared_eq_neg_one left_kernel_of_one_minus_eps, hy⟩
  · intro v
    dsimp only
    have abs_norm_eq_nat_abs : Ideal.absNorm (U v) = (Algebra.norm ℤ (u v)).natAbs :=
        Ideal.absNorm_span_singleton _
    have hAn : Ideal.absNorm (A v) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact h_poly_coeff_nonneg v
    have h_find_spec : Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v') ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact Finset.prod_ne_zero_iff.2 fun v' _ => h_min_spec v v'
    have h_r_a_bound : ∀ ℓ : Nat.Primes,
        padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) = (Ideal.absNorm (A v)).factorization ℓ :=
            fun ℓ => by
      have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
      have hb : Ideal.absNorm (𝔟 ℓ v) ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact hprop ℓ v
      rw [padicValInt, ← Ideal.absNorm_span_singleton, ha, map_mul, ← Nat.factorization_def _ ℓ.2,
        Nat.factorization_mul hAn hb, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (prime_not_divides_abs_norm_coprime (ℓ : ℕ) (hprop ℓ v) (h_basis_le ℓ v)), add_zero]
    have hx : ∑ ℓ ∈ T.subtype Nat.Prime, Real.log ((ℓ : ℕ) : ℝ) *
          ((padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) : ℝ) / (Module.finrank ℚ F : ℝ)) =
        (∑ ℓ ∈ T.subtype Nat.Prime, Real.log (ℓ : ℕ) *
            ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) /
          (Module.finrank ℚ F : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ℓ _ => by rw [h_r_a_bound ℓ, mul_div_assoc]
    have nonvanishing_log_representation : bounded_height_framework.algebraic_number_theory_minkowski.normalized_norm (u v) =
        Real.log (Ideal.absNorm (U v)) / (Module.finrank ℚ F : ℝ) :=
      height_log_norm_formula_2 (hu v)
    have scalar_point_eq_zero : Real.log (Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v')) ≤
        k * ((Module.finrank ℚ F : ℝ) * X) := by
      rw [map_prod, Nat.cast_prod, Real.log_prod fun v' _ => by
        have h : Ideal.absNorm (G v v') ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact h_min_spec v v'
        exact_mod_cast h]
      calc ∑ v' ∈ Finset.univ.erase v, Real.log (Ideal.absNorm (G v v'))
          ≤ ∑ v' ∈ Finset.univ.erase v, (Module.finrank ℚ F : ℝ) * X :=
              Finset.sum_le_sum fun v' hv' => by
            have h := Ne.symm (Finset.ne_of_mem_erase hv')
            simp only [h_zero, h, ↓reduceIte]
            rw [abs_norm_span_int, Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
            exact mul_le_mul_of_nonneg_left (h_prime_2 v v' h).2.1 (Nat.cast_nonneg _)
        _ ≤ ∑ sum_finrank : Fin k, (Module.finrank ℚ F : ℝ) * X :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
              mul_nonneg (Nat.cast_nonneg _) hX
        _ = k * ((Module.finrank ℚ F : ℝ) * X) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS : Real.log (Ideal.absNorm (U v)) ≤
        (∑ ℓ ∈ T.subtype Nat.Prime, Real.log (ℓ : ℕ) *
            ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) +
          Real.log (Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v')) := by
      rw [← sum_log_primes_eq_log_m (T.subtype Nat.Prime) (m := Ideal.absNorm (U v)) fun p hp => ?_]
      · refine (log_factorization_subadditive _ hAn h_find_spec ?_).trans (add_le_add le_rfl (sum_log_weighted_monotone _ _))
        rw [← map_mul]
        exact map_dvd _ (h_u_divides_x v)
      · rw [abs_norm_eq_nat_abs] at hp
        have hp' : p ∈ T := Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hp⟩
        exact ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, Finset.mem_subtype.2 hp', rfl⟩
    have bound_monotone_exponent : (∑ ℓ ∈ T.subtype Nat.Prime,
        Real.log (ℓ : ℕ) * ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) ≤
        Real.log (Ideal.absNorm (U v)) := by
      refine (sum_log_weighted_monotone _ _).trans (Real.log_le_log ?_ ?_)
      · exact_mod_cast Nat.pos_of_ne_zero hAn
      · have h_u_nonempty : Ideal.absNorm (U v) ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact hU v
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h_u_nonempty) (map_dvd _ (h_a_dvd_u v))
    rw [nonvanishing_log_representation]
    refine ⟨le_of_le_of_eq ?_ hx.symm, le_of_eq_of_le hx ?_⟩
    · rw [sub_le_iff_le_add, div_add' _ _ _ hnpos.ne', div_le_div_iff_of_pos_right hnpos]
      nlinarith
    · exact (div_le_div_iff_of_pos_right hnpos).2 bound_monotone_exponent

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
