import Proofs.integral_trace_approximation
import Proofs.division_approximation_transfer

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.integral_element_house_bound
open NumberField Module

def div_nat_map {R : Type} [CommRing R] {D : ℕ} (u : Fin D → R) (g : Finset (Fin D)) : R :=
  (∏ i ∈ g, u i) * ∏ i ∈ gᶜ, (1 - u i)

private def integral_element_mod_ideal {F : Type} [Field F] (θ : 𝓞 F) (I : Ideal (𝓞 F)) : Prop :=
  ∀ x : 𝓞 F, ∃ Q : Polynomial ℤ, x - Polynomial.aeval θ Q ∈ I

section Generation
variable {F : Type} [Field F] [NumberField F]

theorem rank_power_of_two_bound : finrank ℚ F ≤ 2 ^ scaled_convolution_partition_identity F := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (finrank ℚ F)
  calc finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h
    _ ≤ 2 ^ scaled_convolution_partition_identity F := Nat.pow_le_pow_right (by norm_num) (by unfold scaled_convolution_partition_identity; omega)

private lemma polynomial_reduction_mod_theta (θ : 𝓞 F) (Q : Polynomial ℤ) :
    ∃ P : ℕ → ℤ, Polynomial.aeval θ Q = ∑ k ∈ Finset.range (finrank ℚ F), (P k : 𝓞 F) * θ ^ k := by
  classical
  set p := LinearMap.charpoly (Algebra.lmul ℤ (𝓞 F) θ) with hp
  have h_nat_degree_bound_3 : p.Monic := LinearMap.charpoly_monic _
  have total_coeff_degree : p.natDegree = finrank ℚ F := by
    rw [hp, LinearMap.charpoly_natDegree, RingOfIntegers.rank]
  have h0 : Polynomial.aeval θ p = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (Algebra.lmul ℤ (𝓞 F) θ)
    rw [← hp, Polynomial.aeval_algHom_apply] at h1
    have h3 := congrArg (fun g : Module.End ℤ (𝓞 F) => g 1) h1
    simpa using h3
  have hpos : 0 < finrank ℚ F := Module.finrank_pos
  have kernel_nonzero : p ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at total_coeff_degree
    omega
  refine ⟨fun k => (Q %ₘ p).coeff k, ?_⟩
  have infimum_related_value : Polynomial.aeval θ Q = Polynomial.aeval θ (Q %ₘ p) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div Q p]
    simp [h0]
  rw [infimum_related_value, Polynomial.aeval_eq_sum_range' (total_coeff_degree ▸ Polynomial.natDegree_modByMonic_lt Q h_nat_degree_bound_3 kernel_nonzero)]
  simp [zsmul_eq_mul]

omit [NumberField F] in
private lemma integral_element_mod_ideal.congr {θ θ' : 𝓞 F} {I : Ideal (𝓞 F)} (h : θ - θ' ∈ I)
    (hθ : integral_element_mod_ideal θ I) : integral_element_mod_ideal θ' I := by
  intro x
  obtain ⟨Q, hQ⟩ := hθ x
  refine ⟨Q, ?_⟩
  have e : Ideal.Quotient.mk I θ = Ideal.Quotient.mk I θ' := Ideal.Quotient.eq.mpr h
  have h1 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ I) θ Q
  have h2 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ I) θ' Q
  simp only [Ideal.Quotient.mkₐ_eq_mk] at h1 h2
  have h3 : Polynomial.aeval θ Q - Polynomial.aeval θ' Q ∈ I := by
    rw [← Ideal.Quotient.eq, ← h1, ← h2, e]
  have := I.add_mem hQ h3
  simpa using this

omit [NumberField F] in
private lemma integral_element_mod_ideal.good_map_inter {θ : 𝓞 F} {I J : Ideal (𝓞 F)} (hI : integral_element_mod_ideal θ I)
    (left_kernel_of_one_minus_eps : integral_element_mod_ideal θ J) (m : ℤ) (hm : (m : 𝓞 F) ∈ I) (hm' : (1 - m : 𝓞 F) ∈ J) :
    integral_element_mod_ideal θ (I ⊓ J) := by
  intro x
  obtain ⟨P, hP⟩ := hI x
  obtain ⟨Q, hQ⟩ := left_kernel_of_one_minus_eps x
  refine ⟨(1 - Polynomial.C m) * P + Polynomial.C m * Q, ?_⟩
  have e : x - Polynomial.aeval θ ((1 - Polynomial.C m) * P + Polynomial.C m * Q) =
      (1 - m) * (x - Polynomial.aeval θ P) + m * (x - Polynomial.aeval θ Q) := by
    simp only [map_add, map_mul, map_sub, map_one, eq_intCast, map_intCast]
    ring
  rw [e, Ideal.mem_inf]
  exact ⟨I.add_mem (I.mul_mem_left _ hP) (I.mul_mem_right _ hm),
    J.add_mem (J.mul_mem_right _ hm') (J.mul_mem_left _ hQ)⟩

private lemma residue_char_prime_and_in_maximal (P : Ideal (𝓞 F)) (hP : P.IsMaximal ∧ P ≠ ⊥) :
    (ringChar (𝓞 F ⧸ P)).Prime ∧ ((ringChar (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
  have := hP.1
  have kernel_nonzero : ringChar (𝓞 F ⧸ P) ≠ 0 := CharP.char_ne_zero_of_finite (𝓞 F ⧸ P) _
  refine ⟨CharP.char_prime_of_ne_zero (𝓞 F ⧸ P) kernel_nonzero, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar

private lemma integral_element_mod_ideal.finset_inf_mem (T : Finset (Ideal (𝓞 F))) (n : Ideal (𝓞 F) → ℕ)
    (θ : 𝓞 F) (hT : ∀ P ∈ T, P.IsMaximal ∧ P ≠ ⊥)
    (hchar : Set.InjOn (fun P : Ideal (𝓞 F) => ringChar (𝓞 F ⧸ P)) T)
    (hgen : ∀ P ∈ T, integral_element_mod_ideal θ (P ^ n P)) :
    integral_element_mod_ideal θ (T.inf fun P => P ^ n P) := by
  classical
  induction T using Finset.induction_on with
  | empty => intro x; exact ⟨0, by simp⟩
  | insert P T wronskian_vanishing_membership ih =>
    rw [Finset.inf_insert]
    have hT' : ∀ Q ∈ T, Q.IsMaximal ∧ Q ≠ ⊥ := fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    have h_inj_on_ring_char : Set.InjOn (fun P : Ideal (𝓞 F) => ringChar (𝓞 F ⧸ P)) T :=
      hchar.mono (by simp [Finset.coe_insert])
    have h_prod_bound := ih hT' h_inj_on_ring_char (fun Q hQ => hgen Q (Finset.mem_insert_of_mem hQ))
    obtain ⟨hp, hpP⟩ := residue_char_prime_and_in_maximal P (hT P (Finset.mem_insert_self P T))
    set N : ℕ := ∏ Q ∈ T, ringChar (𝓞 F ⧸ Q) ^ n Q with hN
    have hcop : Nat.Coprime (ringChar (𝓞 F ⧸ P) ^ n P) N := by
      refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun Q hQ => Nat.Coprime.pow_right _ ?_)
      have hq := (residue_char_prime_and_in_maximal Q (hT' Q hQ)).1
      refine (Nat.coprime_primes hp hq).mpr fun h => wronskian_vanishing_membership ?_
      have := hchar (by simp) (by simp [hQ]) h
      exact this ▸ hQ
    obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    refine integral_element_mod_ideal.good_map_inter (hgen P (Finset.mem_insert_self P T)) h_prod_bound
      (α * ((ringChar (𝓞 F ⧸ P) ^ n P : ℕ) : ℤ)) ?_ ?_
    · push_cast
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hpP _)
    · have e : (1 - ((α * ((ringChar (𝓞 F ⧸ P) ^ n P : ℕ) : ℤ) : ℤ) : 𝓞 F)) =
          ((β : ℤ) : 𝓞 F) * ((N : ℕ) : 𝓞 F) := by
        have := congrArg (fun z : ℤ => (z : 𝓞 F)) hαβ
        push_cast at this ⊢
        linear_combination -this
      rw [e]
      refine Ideal.mul_mem_left _ _ (Submodule.mem_finsetInf.mpr fun Q hQ => ?_)
      rw [hN, Nat.cast_prod, ← Finset.mul_prod_erase T _ hQ]
      refine Ideal.mul_mem_right _ _ ?_
      push_cast
      exact Ideal.pow_mem_pow (residue_char_prime_and_in_maximal Q (hT' Q hQ)).2 _

private lemma uniformizer_power_not_in_next {A : Type} [CommRing A] [IsDedekindDomain A] {P : Ideal A}
    [P.IsPrime] (hP : P ≠ ⊥) {π : A} (hπ : π ∈ P) (h_sum_eq_8 : π ∉ P ^ 2) (j : ℕ) :
    π ^ j ∉ P ^ (j + 1) := by
  intro h
  have hprime : Prime P := Ideal.prime_of_isPrime hP inferInstance
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : P ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  have hJP : ¬ P ∣ J := by
    rintro ⟨K, rfl⟩
    apply h_sum_eq_8
    rw [← Ideal.span_singleton_le_iff_mem, left_kernel_of_one_minus_eps, pow_two, ← mul_assoc]
    exact Ideal.mul_le_left
  apply hJP
  have h1 : P ^ (j + 1) ∣ Ideal.span {π} ^ j := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact h
  rw [left_kernel_of_one_minus_eps, mul_pow, pow_succ] at h1
  exact hprime.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero j hP)).mp h1)

private lemma ideal_power_le_span_plus_next {A : Type} [CommRing A] [IsDedekindDomain A] {P : Ideal A}
    [P.IsPrime] (hP : P ≠ ⊥) {π : A} (hπ : π ∈ P) (h_sum_eq_8 : π ∉ P ^ 2) (j : ℕ) :
    P ^ j ≤ Ideal.span {π ^ j} ⊔ P ^ (j + 1) := by
  have hle : Ideal.span {π ^ j} ⊔ P ^ (j + 1) ≤ P ^ j :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hπ j))
      (Ideal.pow_le_pow_right (Nat.le_succ j))
  have hlt : P ^ (j + 1) < Ideal.span {π ^ j} ⊔ P ^ (j + 1) :=
    lt_of_le_of_ne le_sup_right fun h => uniformizer_power_not_in_next hP hπ h_sum_eq_8 j (by
      rw [h]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  exact (Ideal.eq_prime_pow_of_succ_lt_of_le hP hlt hle).ge

private lemma exists_pred_on_ideal_power (P : Ideal (𝓞 F)) [P.IsMaximal] (hP : P ≠ ⊥) (n : ℕ) :
    ∃ θ, integral_element_mod_ideal θ (P ^ n) := by
  classical
  let _ := Ideal.Quotient.field P
  let _ := Fintype.ofFinite (𝓞 F ⧸ P)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓞 F ⧸ P)ˣ)
  obtain ⟨ζ, hζ⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 F ⧸ P)
  have house_pow_le_pow_house : ∀ y : 𝓞 F, y ^ Fintype.card (𝓞 F ⧸ P) - y ∈ P := fun y => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hq : (Fintype.card (𝓞 F ⧸ P) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  obtain ⟨pi_ne_zero_3, pi_ne_zero_2, h_not_in_sq⟩ : ∃ x ∈ P, x ∉ P ^ 2 := by
    by_contra h
    have hle : P ≤ P ^ 2 := fun x hx => by_contra fun h' => h ⟨x, hx, h'⟩
    have h2 : P * P = P * 1 := by
      rw [mul_one, ← pow_two]
      exact le_antisymm (Ideal.pow_le_self two_ne_zero) hle
    have h1 : P = 1 := mul_left_cancel₀ hP h2
    exact (‹P.IsMaximal›).ne_top (by rw [h1, Ideal.one_eq_top])
  set q := Fintype.card (𝓞 F ⧸ P) with hq_def
  obtain ⟨θ, h_theta_minus_zeta, h_theta_bound_2⟩ : ∃ θ : 𝓞 F, θ - ζ ∈ P ∧ θ ^ q - θ ∉ P ^ 2 := by
    by_cases h : ζ ^ q - ζ ∈ P ^ 2
    · refine ⟨ζ + pi_ne_zero_3, by simpa using pi_ne_zero_2, fun h' => h_not_in_sq ?_⟩
      obtain ⟨k, hk⟩ := Polynomial.binomExpansion
        (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F)) ζ pi_ne_zero_3
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_one] at hk
      have e : pi_ne_zero_3 = (ζ ^ q - ζ) + (q : 𝓞 F) * ζ ^ (q - 1) * pi_ne_zero_3 + k * pi_ne_zero_3 ^ 2 -
          ((ζ + pi_ne_zero_3) ^ q - (ζ + pi_ne_zero_3)) := by
        rw [hk]; ring
      rw [e]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ h ?_) ?_) h'
      · rw [pow_two]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ P hq) pi_ne_zero_2
      · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow pi_ne_zero_2 2)
    · exact ⟨ζ, by simp, h⟩
  have hres : ∀ z : 𝓞 F, ∃ Q : Polynomial ℤ, z - Polynomial.aeval θ Q ∈ P := by
    intro z
    by_cases hz : Ideal.Quotient.mk P z = 0
    · exact ⟨0, by simpa [Ideal.Quotient.eq_zero_iff_mem] using hz⟩
    · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ hz))
      refine ⟨Polynomial.X ^ k, ?_⟩
      have hθ : Ideal.Quotient.mk P θ = Ideal.Quotient.mk P ζ := Ideal.Quotient.eq.mpr h_theta_minus_zeta
      have hk' := congrArg Units.val hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hk'
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Polynomial.aeval_X, map_pow, hθ, hζ,
        hk', sub_self]
  refine ⟨θ, fun x => ?_⟩
  have h_log_norm_eq : θ ^ q - θ ∈ P := house_pow_le_pow_house θ
  have key : ∀ j, ∃ Q : Polynomial ℤ, x - Polynomial.aeval θ Q ∈ P ^ j := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨Q, hQ⟩ := ih
      obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp (ideal_power_le_span_plus_next hP h_log_norm_eq h_theta_bound_2 j hQ)
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨R, hR⟩ := hres r
      refine ⟨Q + R * (Polynomial.X ^ q - Polynomial.X) ^ j, ?_⟩
      have e : x - Polynomial.aeval θ (Q + R * (Polynomial.X ^ q - Polynomial.X) ^ j) =
          (θ ^ q - θ) ^ j * (r - Polynomial.aeval θ R) + w := by
        simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X]
        linear_combination (-1 : 𝓞 F) * hzw
      rw [e, pow_succ]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow h_log_norm_eq j) hR) hw
  exact key n

private lemma same_char_maximal_ideals_bounded (p : ℕ) (T : Finset (Ideal (𝓞 F)))
    (hT : ∀ P ∈ T, P.IsMaximal ∧ P ≠ ⊥ ∧ ringChar (𝓞 F ⧸ P) = p) :
    T.card ≤ finrank ℚ F := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp
  have hfin : ∀ P ∈ T, Finite (𝓞 F ⧸ P) := by
    intro P hP
    apply Nat.finite_of_card_ne_zero
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => (hT P hP).2.1 (Ideal.absNorm_eq_zero_iff.mp h)
  have hchar : ∀ P ∈ T, CharP (𝓞 F ⧸ P) p := fun P hP => (hT P hP).2.2 ▸ ringChar.charP _
  have hmem : ∀ P ∈ T, ((p : ℕ) : 𝓞 F) ∈ P := by
    intro P hP
    have := hchar P hP
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ p
  have hcard : ∀ P ∈ T, p ≤ Ideal.absNorm P := by
    intro P hP
    have := hchar P hP
    have := hfin P hP
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have h := Nat.card_le_card_of_injective _ (ZMod.castHom_injective (R := 𝓞 F ⧸ P) (n := p))
    simpa [Nat.card_zmod] using h
  have hp2 : 1 < p := by
    have := hchar P₀ hP₀
    have := hfin P₀ hP₀
    have : P₀.IsMaximal := (hT P₀ hP₀).1
    have h0 := CharP.char_ne_zero_of_finite (𝓞 F ⧸ P₀) p
    have h1 := CharP.char_ne_one (𝓞 F ⧸ P₀) p
    omega
  have hle : Ideal.span {((p : ℕ) : 𝓞 F)} ≤ ∏ P ∈ T, P := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp only [le_iInf_iff]
      intro P hP
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hmem P hP
    · intro P hP Q hQ hPQ
      have := (hT P hP).1
      have := (hT Q hQ).1
      exact Ideal.isCoprime_of_isMaximal hPQ
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_prod, Ideal.absNorm_span_singleton] at hdvd
  have hnorm : (Algebra.norm ℤ ((p : ℕ) : 𝓞 F)).natAbs = p ^ finrank ℚ F := by
    have : ((p : ℕ) : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hnorm] at hdvd
  have hpos : 0 < p ^ finrank ℚ F := pow_pos (by omega) _
  have h1 : p ^ T.card ≤ ∏ P ∈ T, Ideal.absNorm P := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun P hP => hcard P hP
  exact (Nat.pow_le_pow_iff_right hp2).mp (h1.trans (Nat.le_of_dvd hpos hdvd))

private lemma additive_combination_bound (S : Finset (Ideal (𝓞 F))) (hS : ∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥) :
    ∃ ℓ : Ideal (𝓞 F) → Finset (Fin (scaled_convolution_partition_identity F)), ∀ P ∈ S, ∀ Q ∈ S, ℓ P = ℓ Q →
      ringChar (𝓞 F ⧸ P) = ringChar (𝓞 F ⧸ Q) → P = Q := by
  classical
  have last_component_5 : ∀ p : ℕ, ∃ φ : Ideal (𝓞 F) → Finset (Fin (scaled_convolution_partition_identity F)),
      Set.InjOn φ (S.filter fun P => ringChar (𝓞 F ⧸ P) = p) := by
    intro p
    set T := S.filter fun P => ringChar (𝓞 F ⧸ P) = p
    have hT : T.card ≤ finrank ℚ F := same_char_maximal_ideals_bounded p T fun P hP => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hP
      exact ⟨(hS P h1).1, (hS P h1).2, h2⟩
    have hc : Fintype.card T ≤ Fintype.card (Finset (Fin (scaled_convolution_partition_identity F))) := by
      rw [Fintype.card_coe, Fintype.card_finset, Fintype.card_fin]
      exact hT.trans rank_power_of_two_bound
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨fun P => if h : P ∈ T then e ⟨P, h⟩ else ∅, ?_⟩
    intro P hP Q hQ hPQ
    have hP' : P ∈ T := Finset.mem_coe.mp hP
    have hQ' : Q ∈ T := Finset.mem_coe.mp hQ
    simp only [hP', hQ', ↓reduceDIte] at hPQ
    exact congrArg Subtype.val (e.injective hPQ)
  choose φ hφ using last_component_5
  refine ⟨fun P => φ (ringChar (𝓞 F ⧸ P)) P, ?_⟩
  intro P hP Q hQ hPQ hc
  simp only at hPQ
  rw [← hc] at hPQ
  exact hφ _ (Finset.mem_filter.mpr ⟨hP, rfl⟩) (Finset.mem_filter.mpr ⟨hQ, hc.symm⟩) hPQ

private lemma embedding_abs_le_house {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F) :
    ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  exact_mod_cast Finset.le_sup' (fun φ : F →+* ℂ ↦ ‖φ x‖₊) (Finset.mem_univ φ)

private lemma house_bounded_by_places {F : Type} [Field F] [NumberField F] (x : F) (B : ℝ)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ]
  exact h φ

private lemma infinitePlace_le_house {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (x : F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact embedding_abs_le_house _ x

private lemma exists_prime_power_dividing_element (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ (S : Finset (Ideal (𝓞 F))) (n : Ideal (𝓞 F) → ℕ), (∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥) ∧
      (S.inf fun P => P ^ n P) ≤ Ideal.span {a} := by
  classical
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  set N := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})
  have hprime : ∀ P ∈ N.toFinset, Prime P := fun P hP =>
    UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  refine ⟨N.toFinset, fun P => N.count P, fun P hP => ?_, ?_⟩
  · have hP0 : P ≠ ⊥ := (hprime P hP).ne_zero
    exact ⟨Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime (hprime P hP)) hP0, hP0⟩
  · have h := IsDedekindDomain.inf_pow_eq_prod_of_prime N.toFinset (fun P => P)
      (fun P => N.count P) hprime (fun P _ Q _ h => h)
    rw [h, ← Finset.prod_multiset_count,
      Ideal.prod_normalizedFactors_eq_self hI]

theorem approx_mod_principal_house_bound (a y : 𝓞 F) (ha : a ≠ 0) :
    ∃ z : 𝓞 F, a ∣ y - z ∧ house (z : F) ≤ approximation_constant F * house (a : F) := by
  obtain ⟨c, hc⟩ := division_approximation_from_opaque F y a ha
  refine ⟨y - c * a, ⟨c, by ring⟩, house_bounded_by_places _ _ fun φ => ?_⟩
  have h := hc (InfinitePlace.mk φ)
  rw [InfinitePlace.apply, InfinitePlace.apply] at h
  refine h.trans (mul_le_mul_of_nonneg_left (embedding_abs_le_house φ _) ?_)
  unfold approximation_constant
  positivity

theorem exists_rational_multiple_bounded_by_house (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ a ∣ (M : 𝓞 F) ∧ (M : ℝ) ≤ house (a : F) ^ finrank ℚ F := by
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine ⟨Ideal.absNorm (Ideal.span {a}),
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]),
    Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _), ?_⟩
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : ((Algebra.norm ℤ a : ℤ) : ℝ) = ((Algebra.norm ℚ (a : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; norm_cast
  rw [h1, ← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity)
    (fun w _ => pow_le_pow_left₀ (by positivity) (infinitePlace_le_house w _) _)

private lemma monomial_commutes_with_ring_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {D : ℕ}
    (u : Fin D → R) (g : Finset (Fin D)) : f (div_nat_map u g) = div_nat_map (fun i => f (u i)) g := by
  simp [div_nat_map, map_mul, map_prod, map_sub, map_one]

private lemma monomial_orthogonality {R : Type} [CommRing R] {D : ℕ} (g h : Finset (Fin D)) :
    div_nat_map (fun i => if i ∈ h then (1 : R) else 0) g = if g = h then 1 else 0 := by
  classical
  unfold div_nat_map
  by_cases hgh : g = h
  · subst hgh
    have h1 : ∏ i ∈ g, (fun i => if i ∈ g then (1 : R) else 0) i = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hi]
    have h2 : ∏ i ∈ gᶜ, (1 - (fun i => if i ∈ g then (1 : R) else 0) i) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [Finset.mem_compl.mp hi]
    rw [h1, h2]
    simp
  · simp only [hgh, ↓reduceIte]
    by_cases hsub : g ⊆ h
    · obtain ⟨i, ih_result_5, hig⟩ : ∃ i ∈ h, i ∉ g := by
        by_contra kernel_nonzero
        exact hgh (Finset.Subset.antisymm hsub fun i hi => by
          by_contra hig
          exact kernel_nonzero ⟨i, hi, hig⟩)
      rw [Finset.prod_eq_zero (i := i) (Finset.mem_compl.mpr hig) (by simp [ih_result_5]),
        mul_zero]
    · obtain ⟨i, hig, ih_result_5⟩ := Finset.not_subset.mp hsub
      rw [Finset.prod_eq_zero (i := i) hig (by simp [ih_result_5]), zero_mul]

theorem exists_theta_power_basis_mod_principal (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ (u : Fin (scaled_convolution_partition_identity F) → 𝓞 F) (θ : 𝓞 F), ∀ x : 𝓞 F,
      ∃ P : Finset (Fin (scaled_convolution_partition_identity F)) → ℕ → ℤ,
        x - ∑ g, div_nat_map u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k ∈
          Ideal.span {a} := by
  classical
  obtain ⟨S, n, hS, hle⟩ := exists_prime_power_dividing_element a ha
  obtain ⟨ℓ, hℓ⟩ := additive_combination_bound S hS
  have hprime : ∀ P ∈ S, Prime (id P : Ideal (𝓞 F)) := fun P hP =>
    Ideal.prime_of_isPrime (hS P hP).2 (hS P hP).1.isPrime
  have hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → (id P : Ideal (𝓞 F)) ≠ id Q := fun _ _ _ _ h => h
  have hu : ∀ i : Fin (scaled_convolution_partition_identity F), ∃ y : 𝓞 F, ∀ (P) (hP : P ∈ S),
      y - (fun Q : S => if i ∈ ℓ Q.1 then (1 : 𝓞 F) else 0) ⟨P, hP⟩ ∈ id P ^ n P :=
    fun i => IsDedekindDomain.exists_forall_sub_mem_ideal id n hprime hcop
      (fun Q : S => if i ∈ ℓ Q.1 then (1 : 𝓞 F) else 0)
  choose u hu using hu
  have h_ae_choice : ∀ P ∈ S, ∃ θ : 𝓞 F, integral_element_mod_ideal θ (P ^ n P) := fun P hP => by
    have := (hS P hP).1
    exact exists_pred_on_ideal_power P (hS P hP).2 (n P)
  choose witness_pair_2 h_ae_choice using h_ae_choice
  obtain ⟨θ, hθ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal id n hprime hcop
    (fun Q : S => witness_pair_2 Q.1 Q.2)
  have h_integral_mod_ideal : ∀ P (hP : P ∈ S), integral_element_mod_ideal θ (P ^ n P) := fun P hP =>
    (h_ae_choice P hP).congr (by rw [← neg_sub]; exact neg_mem (hθ P hP))
  have hgen : ∀ g : Finset (Fin (scaled_convolution_partition_identity F)),
      integral_element_mod_ideal θ ((S.filter fun P => ℓ P = g).inf fun P => P ^ n P) := fun g =>
    integral_element_mod_ideal.finset_inf_mem _ n θ (fun P hP => hS P (Finset.mem_filter.mp hP).1)
      (fun P hP Q hQ hPQ => hℓ P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1
        ((Finset.mem_filter.mp hP).2.trans (Finset.mem_filter.mp hQ).2.symm) hPQ)
      (fun P hP => h_integral_mod_ideal P (Finset.mem_filter.mp hP).1)
  refine ⟨u, θ, fun x => ?_⟩
  choose Q hQ using fun g => hgen g x
  choose P hP using fun g => polynomial_reduction_mod_theta θ (Q g)
  refine ⟨P, ?_⟩
  have hsum : (∑ g, div_nat_map u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k) =
      ∑ g, div_nat_map u g * Polynomial.aeval θ (Q g) :=
    Finset.sum_congr rfl fun g _ => by rw [hP g]
  rw [hsum]
  refine hle (Submodule.mem_finsetInf.mpr fun R hR => ?_)
  have hcell : ∀ g, Ideal.Quotient.mk (R ^ n R) (div_nat_map u g) = if g = ℓ R then 1 else 0 := by
    intro g
    rw [monomial_commutes_with_ring_hom]
    have h_sum_elim_eq : (fun i => Ideal.Quotient.mk (R ^ n R) (u i)) =
        fun i => if i ∈ ℓ R then 1 else 0 := by
      funext i
      have h := hu i R hR
      simp only [id] at h
      rw [Ideal.Quotient.eq.mpr h]
      split_ifs <;> simp
    rw [h_sum_elim_eq, monomial_orthogonality]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
  simp only [map_mul, hcell, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  have hR' : ((S.filter fun P => ℓ P = ℓ R).inf fun P => P ^ n P) ≤ R ^ n R :=
    Finset.inf_le (f := fun P => P ^ n P) (Finset.mem_filter.mpr ⟨hR, rfl⟩)
  exact hR' (hQ (ℓ R))

end Generation

end bounded_height_framework.algebraic_number_theory_minkowski.integral_element_house_bound
