import Proofs.valuation_geometric_conditions

noncomputable section

namespace bounded_height_framework.valuation_geometric_conditions

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main
open Equiv

namespace valuation_approximation_and_transfer

open Polynomial IntermediateField

theorem valuation_trivial_on_polynomial_eval {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {y : L}
    (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) : ∀ P : k[X], P ≠ 0 → P.natDegree = n → v (aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [aeval_C]; exact hk _ (C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [natDegree_mul (X_sub_C_ne_zero c) q0, natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem approximation_by_base_field_valuation_approximation_and_transfer {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {t : L} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) : ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => valuation_trivial_on_polynomial_eval v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ permuted_u_nonzero
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => permuted_u_nonzero (Subtype.ext (by simp [e]))
  have reduction_coordinate_height_dichotomy : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := reduction_coordinate_height_dichotomy
  obtain ⟨Q, hQ, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C] at e
  have h7 : v (aeval t Q.divX) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have z_sub_x_ne_zero := h5 (Q.coeff 0) fun z => hd (X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at z_sub_x_ne_zero
  exact (mul_lt_one_of_lt_of_le h1 h7).ne z_sub_x_ne_zero

theorem nonempty_valuation_set {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : transcendental_degree_one_with_rational_algebraic k L) :
    (upper_range_set k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (aeval t : k[X] →ₐ[k] L).range.toSubring := ⟨t, X, aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨X * P - 1, fun z => by simpa using congrArg (eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨C c, aeval_C t c⟩
  refine ⟨B, h3, fun y hy => approximation_by_base_field_valuation_approximation_and_transfer B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem complex_padic_ring_equiv : Nonempty (ℂ ≃+* PadicAlgCl 2) := by
  have h1 : Cardinal.mk ℚ_[2] ≤ Cardinal.continuum :=
    Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] (PadicAlgCl 2)).trans (max_le h1 Cardinal.aleph0_le_continuum)

theorem transcendental_generation_preservation {L : Type} [Field L] [Algebra ℂ L] (t x : L) (ht : ℂ⟮t⟯ = ⊤)
    (hx : Transcendental ℂ x) : Transcendental ℂ t := by
  intro h
  apply hx
  have : FiniteDimensional ℂ ℂ⟮t⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := ht ▸ IntermediateField.mem_top
  exact (IsAlgebraic.of_finite ℂ (⟨x, hxm⟩ : ℂ⟮t⟯)).algHom (IntermediateField.val _)

def multiplicative_int_to_lexed_real_int : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    show toLex ((0 : ℝ), a.toAdd + b.toAdd) = toLex ((0 : ℝ), a.toAdd) + toLex ((0 : ℝ), b.toAdd)
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem multiplicative_int_to_lexed_real_monotone : Monotone multiplicative_int_to_lexed_real_int := by
  intro a b h
  show toLex ((0 : ℝ), a.toAdd) ≤ toLex ((0 : ℝ), b.toAdd)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem valuation_map_zero_on_top (γ : WithZero (Multiplicative ℤ)) :
    log_cubed_bound (WithZero.map' multiplicative_int_to_lexed_real_int γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [log_cubed_bound]
  · rw [← WithZero.coe_unzero h, WithZero.map'_coe, log_cubed_bound, dif_neg WithZero.coe_ne_zero,
      WithZero.unzero_coe]
    rfl

theorem valuation_map_exp_neg (n : ℤ) :
    valuation_int_part (WithZero.map' multiplicative_int_to_lexed_real_int (WithZero.exp n)) = -n := by
  show valuation_int_part (WithZero.map' multiplicative_int_to_lexed_real_int ((Multiplicative.ofAdd n : Multiplicative ℤ) :
    WithZero (Multiplicative ℤ))) = -n
  rw [WithZero.map'_coe, valuation_int_part, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem height_one_valuation_root_multiplicity (c : ℂ) (Q : ℂ[X]) (hQ : Q ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum ℂ[X]) (boolean_component_weight : v.asIdeal = Ideal.span {X - C c}) :
    v.intValuation Q = WithZero.exp (-(Q.rootMultiplicity c : ℤ)) := by
  have key : ∀ n : ℕ, n ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {Q})).factors ↔
      n ≤ Q.rootMultiplicity c := by
    intro n
    rw [le_rootMultiplicity_iff hQ, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← boolean_component_weight,
      ← v.intValuation_le_pow_iff_mem, v.intValuation_if_neg hQ, WithZero.exp_le_exp,
      neg_le_neg_iff, Nat.cast_le]
  rw [v.intValuation_if_neg hQ, Nat.le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)]

theorem exists_valuation_root_multiplicity {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) (c : ℂ) : ∃ v : Valuation L Γ, theory_with_continuous_lub ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → valuation_int_part (v (aeval t Q)) = Q.rootMultiplicity c := by
  have kernel_nonzero_3 : ∀ Q : ℂ[X], Q ≠ 0 → aeval t Q ≠ 0 := fun Q hQ h =>
    hQ (transcendental_iff.1 tt Q h)
  let e := RatFunc.liftAlgHom (aeval t : ℂ[X] →ₐ[ℂ] L)
    (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (kernel_nonzero_3 Q (nonZeroDivisors.ne_zero hQ)))
  have he : ∀ Q : ℂ[X], e (algebraMap ℂ[X] (RatFunc ℂ) Q) = aeval t Q := fun Q => by
    simpa using RatFunc.liftAlgHom_apply_div (aeval t : ℂ[X] →ₐ[ℂ] L)
      (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (kernel_nonzero_3 Q (nonZeroDivisors.ne_zero hQ))) Q 1
  have hsurj : Function.Surjective e := fun x => by
    have h1 : ℂ⟮t⟯ ≤ e.fieldRange := IntermediateField.adjoin_simple_le_iff.2
      (AlgHom.mem_fieldRange.2 ⟨algebraMap ℂ[X] (RatFunc ℂ) X, by rw [he, aeval_X]⟩)
    rw [ht] at h1
    exact AlgHom.mem_fieldRange.1 (h1 IntermediateField.mem_top)
  let E : RatFunc ℂ ≃+* L := RingEquiv.ofBijective e ⟨e.toRingHom.injective, hsurj⟩
  let P : IsDedekindDomain.HeightOneSpectrum ℂ[X] :=
    ⟨Ideal.span {X - C c}, (Ideal.span_singleton_prime (X_sub_C_ne_zero c)).2 (prime_X_sub_C c),
      by simp [X_sub_C_ne_zero]⟩
  let w : Valuation L Γ := ((P.valuation (RatFunc ℂ)).map (WithZero.map' multiplicative_int_to_lexed_real_int)
    (WithZero.map'_mono multiplicative_int_to_lexed_real_monotone)).comap (E.symm : L →+* RatFunc ℂ)
  have hw : ∀ Q : ℂ[X], Q ≠ 0 → valuation_int_part (w (aeval t Q)) = Q.rootMultiplicity c := by
    intro Q hQ
    have h1 : E.symm (aeval t Q) = algebraMap ℂ[X] (RatFunc ℂ) Q := E.symm_apply_eq.2 (he Q).symm
    show valuation_int_part (WithZero.map' multiplicative_int_to_lexed_real_int (P.valuation (RatFunc ℂ) (E.symm (aeval t Q)))) = _
    rw [h1, P.valuation_of_algebraMap, height_one_valuation_root_multiplicity c Q hQ P rfl, valuation_map_exp_neg,
      neg_neg]
  refine ⟨w, ⟨fun g => valuation_map_zero_on_top _, fun a => ?_⟩, hw⟩
  rcases eq_or_ne a 0 with rfl | h
  · simp [valuation_int_part]
  · rw [← aeval_C t a, hw _ (C_ne_zero.2 h), rootMultiplicity_C, Nat.cast_zero]

theorem valuation_mul_additive_valuation_approximation_and_transfer {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem valuation_int_part_of_one_is_zero : valuation_int_part (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_one, ofLex_zero, Prod.snd_zero, neg_zero]

theorem exists_valuation_degree {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) : ∃ v : Valuation L Γ, theory_with_continuous_lub ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → valuation_int_part (v (aeval t Q)) = -(Q.natDegree : ℤ) := by
  have t0 : t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  have hs : ℂ⟮t⁻¹⟯ = ⊤ := by
    refine top_le_iff.1 (ht ▸ (IntermediateField.adjoin_simple_le_iff.2 ?_))
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have s_component : Transcendental ℂ t⁻¹ := fun h => tt (IsAlgebraic.inv_iff.1 h)
  obtain ⟨v, boolean_component_weight, hQ⟩ := exists_valuation_root_multiplicity t⁻¹ hs s_component 0
  refine ⟨v, boolean_component_weight, fun Q h_log_height_nonneg_2 => ?_⟩
  let _ : Invertible t := invertibleOfNonzero t0
  have e : aeval t Q = aeval t⁻¹ Q.reverse * t ^ Q.natDegree := by
    rw [aeval_def, aeval_def, ← invOf_eq_inv, eval₂_reverse_mul_pow]
  have sum_three_permuted_u_equals_one : Q.reverse ≠ 0 := fun z => h_log_height_nonneg_2 (reverse_eq_zero.1 z)
  have h1 : valuation_int_part (v (aeval t⁻¹ Q.reverse)) = 0 := by
    rw [hQ _ sum_three_permuted_u_equals_one, Nat.cast_eq_zero]
    refine rootMultiplicity_eq_zero fun h => ?_
    rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_zero_reverse] at h
    exact h_log_height_nonneg_2 (leadingCoeff_eq_zero.1 h)
  have h2 : valuation_int_part (v t⁻¹) = 1 := by
    have tower_hom_on_variables : rootMultiplicity (0 : ℂ) X = 1 := by
      simpa using rootMultiplicity_X_sub_C_self (x := (0 : ℂ))
    rw [← aeval_X (R := ℂ) t⁻¹, hQ X X_ne_zero, tower_hom_on_variables, Nat.cast_one]
  have witt_vector_iterated_verschiebung : v t ≠ 0 := (v.ne_zero_iff).2 t0
  have inv_ne_zero_2 : v t⁻¹ ≠ 0 := (v.ne_zero_iff).2 (inv_ne_zero t0)
  have h3 : valuation_int_part (v t) = -1 := by
    have := valuation_mul_additive_valuation_approximation_and_transfer witt_vector_iterated_verschiebung inv_ne_zero_2
    rw [← map_mul, mul_inv_cancel₀ t0, map_one, h2] at this
    have one_le_I1 := valuation_int_part_of_one_is_zero
    omega
  have h4 : ∀ n : ℕ, valuation_int_part (v (t ^ n)) = -(n : ℤ) := by
    intro n
    induction n with
    | zero => simp [valuation_int_part_of_one_is_zero]
    | succ n ih =>
      rw [pow_succ, map_mul, valuation_mul_additive_valuation_approximation_and_transfer ((v.ne_zero_iff).2 (pow_ne_zero _ t0)) witt_vector_iterated_verschiebung, ih,
        h3]
      push_cast; ring
  have a0 : aeval t⁻¹ Q.reverse ≠ 0 := by
    intro z
    have := e
    rw [z, zero_mul] at this
    exact h_log_height_nonneg_2 (by
      by_contra q0
      exact tt ⟨Q, q0, this⟩)
  rw [e, map_mul, valuation_mul_additive_valuation_approximation_and_transfer ((v.ne_zero_iff).2 a0)
    ((v.ne_zero_iff).2 (pow_ne_zero _ t0)), h1, h4, zero_add]

theorem common_factorization_four_elements {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) (u : Fin 4 → L) (hu : ∀ i, u i ≠ 0) :
    ∃ (g : L) (P : Fin 4 → ℂ[X]), g ≠ 0 ∧ (∀ i, P i ≠ 0) ∧
      (∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) ∧ ∀ i, u i = g * aeval t (P i) := by
  have hmem : ∀ i, ∃ r s : ℂ[X], u i = aeval t r / aeval t s := fun i => by
    have h : u i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (u i)).1 h
  choose r s hrs using hmem
  have hs : ∀ i, aeval t (s i) ≠ 0 := fun i e => hu i (by rw [hrs i, e, div_zero])
  obtain ⟨R, hR⟩ : ∃ R : Fin 4 → ℂ[X], ∀ i, R i = r i * ∏ k ∈ Finset.univ.erase i, s k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hq_exists⟩ : ∃ Q : ℂ[X], Q = ∏ k, s k := ⟨_, rfl⟩
  have hQ : aeval t Q ≠ 0 := by
    rw [hq_exists, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hs k
  have h_u_in_r : ∀ i, u i = aeval t (R i) / aeval t Q := fun i => by
    have hp : aeval t Q = aeval t (s i) * ∏ k ∈ Finset.univ.erase i, aeval t (s k) := by
      rw [hq_exists, map_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have kernel_nonzero_3 : ∏ k ∈ Finset.univ.erase i, aeval t (s k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hs k
    rw [hp, hrs i, hR i, map_mul, map_prod, mul_div_mul_right _ _ kernel_nonzero_3]
  obtain ⟨S, hRS, hS1⟩ := Finset.extract_gcd R (Finset.univ_nonempty (α := Fin 4))
  have r_nonneg : R 0 ≠ 0 := fun e => hu 0 (by rw [h_u_in_r 0, e, map_zero, zero_div])
  have hG : Finset.univ.gcd R ≠ 0 := fun e => r_nonneg (by rw [hRS 0 (Finset.mem_univ _), e, zero_mul])
  have h_aeval_ne_zero : aeval t (Finset.univ.gcd R) ≠ 0 := fun e => tt ⟨_, hG, e⟩
  have hu' : ∀ i, u i = aeval t (Finset.univ.gcd R) / aeval t Q * aeval t (S i) := fun i => by
    rw [h_u_in_r i, hRS i (Finset.mem_univ _), map_mul, mul_div_right_comm]
  refine ⟨aeval t (Finset.univ.gcd R) / aeval t Q, S, div_ne_zero h_aeval_ne_zero hQ, fun i e => hu i ?_,
    fun π hπ => ?_, hu'⟩
  · rw [hu' i, e, map_zero, mul_zero]
  · by_contra h
    simp only [not_exists, not_not] at h
    exact hπ.not_isUnit (isUnit_of_dvd_one (hS1 ▸ Finset.dvd_gcd fun b _ => h b))

theorem valuation_mul_additive_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem valuation_anti_mono_same_level {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : log_cubed_bound a = log_cubed_bound b) (h : a ≤ b) :
    valuation_int_part b ≤ valuation_int_part a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · linarith

theorem valuation_normalized_shift {L : Type} [Field L] [Algebra ℂ L] (t : L) (u : Fin 4 → L) (g : L)
    (P : Fin 4 → ℂ[X]) (hg : g ≠ 0) (hP : ∀ i, aeval t (P i) ≠ 0)
    (integer_primitive : ∀ i, u i = g * aeval t (P i)) (v : Valuation L Γ) (boolean_component_weight : theory_with_continuous_lub ℂ v) (m : Fin 4 → ℤ)
    (hm : ∀ i, valuation_int_part (v (aeval t (P i))) = m i) :
    ∃ k, (∀ j, m k ≤ m j) ∧ ∀ i, to_fin_conversion v u i = m i - m k := by
  have kernel_nonzero_3 : ∀ i, v (aeval t (P i)) ≠ 0 := fun i => v.ne_zero_iff.2 (hP i)
  have injective_power_product_identity : v g ≠ 0 := v.ne_zero_iff.2 hg
  have hu : ∀ i, valuation_int_part (v (u i)) = valuation_int_part (v g) + m i := fun i => by
    rw [integer_primitive, map_mul, valuation_mul_additive_2 injective_power_product_identity (kernel_nonzero_3 i), hm]
  have hu0 : ∀ i, v (u i) ≠ 0 := fun i => by rw [integer_primitive, map_mul]; exact mul_ne_zero injective_power_product_identity (kernel_nonzero_3 i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => v (u i)
  have hA : norm_sup v u = v (u k) := hk
  refine ⟨k, fun j => ?_, fun i => ?_⟩
  · have hle : v (u j) ≤ v (u k) := hk ▸ Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j)
    have := valuation_anti_mono_same_level (hu0 j) (hu0 k) (by rw [boolean_component_weight.1, boolean_component_weight.1]) hle
    rw [hu, hu] at this; linarith
  · simp only [to_fin_conversion, hA, hu]; ring

theorem transfer_polynomial_properties {L : Type} [Field L] [Algebra ℂ L] (t : L) (tt : Transcendental ℂ t)
    (u : Fin 4 → L) (hsum : ∑ i, u i = 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (pred_trace : ∃ i j, Transcendental ℂ (u i / u j)) (hat : valuation_divisibility_property_valuation_dichotomy_main ℂ u fun _ e => e = 0 ∨ 7 ≤ e)
    (g : L) (P : Fin 4 → ℂ[X]) (hg : g ≠ 0) (h0 : ∀ i, P i ≠ 0)
    (hcop : ∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) (integer_primitive : ∀ i, u i = g * aeval t (P i))
    (hA : ∀ c : ℂ, ∃ v : Valuation L Γ, theory_with_continuous_lub ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → valuation_int_part (v (aeval t Q)) = Q.rootMultiplicity c)
    (hB : ∃ v : Valuation L Γ, theory_with_continuous_lub ℂ v ∧ ∀ Q : ℂ[X], Q ≠ 0 → valuation_int_part (v (aeval t Q)) = -(Q.natDegree : ℤ)) :
    ∑ i, P i = 0 ∧ (∀ i j, i ≠ j → P i + P j ≠ 0) ∧ (∃ i, 0 < (P i).natDegree) ∧
      (∀ i (c : ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c) ∧
      ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
        (P i).natDegree + 7 ≤ Finset.univ.sup fun k => (P k).natDegree := by
  have hP : ∀ i, aeval t (P i) ≠ 0 := fun i e => tt ⟨P i, h0 i, e⟩
  have height_of_finite_family_nonneg : t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hs
    refine tt ⟨_, hs, ?_⟩
    have : g * aeval t (∑ i, P i) = 0 := by
      rw [map_sum, Finset.mul_sum]; simp only [← integer_primitive]; exact hsum
    exact (mul_eq_zero.1 this).resolve_left hg
  · intro i j hij hs
    apply hoff i j hij
    rw [integer_primitive, integer_primitive, ← mul_add, ← map_add, hs, map_zero, mul_zero]
  · by_contra hn
    push Not at hn
    obtain ⟨i, j, hij⟩ := pred_trace
    have hc : ∀ k, P k = C ((P k).coeff 0) := fun k =>
      eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (hn k))
    have hu' : ∀ k, u k = g * algebraMap ℂ L ((P k).coeff 0) := fun k => by
      rw [integer_primitive k, ← aeval_C t, ← hc k]
    apply hij
    rw [hu' i, hu' j, mul_div_mul_left _ _ hg, ← map_div₀]
    exact isAlgebraic_algebraMap _
  · intro i c
    obtain ⟨v, boolean_component_weight, h_zmod2⟩ := hA c
    obtain ⟨k, hk, ho⟩ := valuation_normalized_shift t u g P hg hP integer_primitive v boolean_component_weight
      (fun i => ((P i).rootMultiplicity c : ℤ)) (fun i => h_zmod2 _ (h0 i))
    obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := hcop _ (irreducible_X_sub_C c)
    have m0 : (P drop_first_var_aeval).rootMultiplicity c = 0 :=
      rootMultiplicity_eq_zero fun r => transition_matrix_existence (dvd_iff_isRoot.2 r)
    have degree_le_x := hk drop_first_var_aeval
    simp only [m0] at degree_le_x
    have h1 : valuation_int_part (v (aeval t (X - C c))) = 1 := by
      rw [h_zmod2 _ (X_sub_C_ne_zero c), rootMultiplicity_X_sub_C_self]; rfl
    have := hat v boolean_component_weight ⟨_, h1⟩ i
    beta_reduce at this
    rw [ho] at this
    omega
  · intro i
    obtain ⟨v, boolean_component_weight, h_zmod2⟩ := hB
    obtain ⟨k, hk, ho⟩ := valuation_normalized_shift t u g P hg hP integer_primitive v boolean_component_weight
      (fun i => -((P i).natDegree : ℤ)) (fun i => h_zmod2 _ (h0 i))
    have hd : (P k).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
      refine le_antisymm (Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ k))
        (Finset.sup_le fun j _ => ?_)
      have := hk j
      omega
    have hx : v t ≠ 0 := v.ne_zero_iff.2 height_of_finite_family_nonneg
    have htv : valuation_int_part (v t) = -1 := by
      have := h_zmod2 X X_ne_zero
      rw [aeval_X, natDegree_X] at this
      exact this
    have one_le_I1 : valuation_int_part (1 : Γ) = 0 := by simp [valuation_int_part]; rfl
    have height_eq_one_when_in_ring : valuation_int_part (v t⁻¹) = 1 := by
      have e := valuation_mul_additive_2 hx (inv_ne_zero hx)
      rw [mul_inv_cancel₀ hx, one_le_I1, htv] at e
      rw [map_inv₀]; omega
    have := hat v boolean_component_weight ⟨_, height_eq_one_when_in_ring⟩ i
    beta_reduce at this
    rw [ho] at this
    rw [← hd]
    omega

theorem contradiction_from_polynomial_conditions (hD : polynomial_bound_char_zero) (P : Fin 4 → ℂ[X]) (h0 : ∀ i, P i ≠ 0) (hs : ∑ i, P i = 0)
    (hoff : ∀ i j, i ≠ j → P i + P j ≠ 0) (hcop : ∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i)
    (hnc : ∃ i, 0 < (P i).natDegree)
    (hm : ∀ i (c : ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c)
    (hd : ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      (P i).natDegree + 7 ≤ Finset.univ.sup fun k => (P k).natDegree) : False := by
  have hsup : ∀ i, (P i).natDegree ≤ Finset.univ.sup fun k => (P k).natDegree :=
    fun i => Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ i)
  have hpos : 0 < Finset.univ.sup fun k => (P k).natDegree := by
    obtain ⟨i, hi⟩ := hnc
    exact lt_of_lt_of_le hi (hsup i)
  have hex : ∃ i, (P i).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (P k).natDegree
    exact ⟨i, hi.symm⟩
  have total_coeff_degree : ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      ((P i).natDegree < (Finset.univ.sup fun k => (P k).natDegree) ∧
        (P i).natDegree + 7 ≤ (Finset.univ.sup fun k => (P k).natDegree) + 0) := by
    intro i
    rcases hd i with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  have h_nonzero_conductor : ∀ i π, Irreducible π → π ∣ P i → π ^ 7 ∣ P i * 1 := by
    intro i π hπ hdvd
    rw [mul_one]
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root π (degree_pos_of_irreducible hπ).ne'
    have h1 : X - C c ∣ π := dvd_iff_isRoot.2 hc
    have h2 := (irreducible_X_sub_C c).associated_of_dvd hπ h1
    have h3 : IsRoot (P i) c := dvd_iff_isRoot.1 (h1.trans hdvd)
    have h4 : 0 < rootMultiplicity c (P i) := (rootMultiplicity_pos (h0 i)).2 h3
    have h5 : 7 ≤ rootMultiplicity c (P i) := (hm i c).resolve_left h4.ne'
    exact (h2.pow_pow (n := 7)).dvd_iff_dvd_left.1 ((le_rootMultiplicity_iff (h0 i)).1 h5)
  have := hD ℂ P 1 _ 0 hs h0 hoff hcop hpos hex total_coeff_degree one_ne_zero h_nonzero_conductor
  rw [natDegree_one] at this
  omega

def embed_integer_into_gamma (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem valuation_embedded_integer (n : ℤ) : valuation_int_part (embed_integer_into_gamma n) = -n := by
  simp [valuation_int_part, embed_integer_into_gamma]

theorem exp_of_val_zero (n : ℤ) : log_cubed_bound (embed_integer_into_gamma n) = 0 := by
  simp [log_cubed_bound, embed_integer_into_gamma]

theorem exp_of_val_ne_zero (n : ℤ) : embed_integer_into_gamma n ≠ 0 := WithZero.coe_ne_zero

theorem exp_of_val_mul (a b : ℤ) :
    embed_integer_into_gamma (a + b) = embed_integer_into_gamma a * embed_integer_into_gamma b := by
  simp only [embed_integer_into_gamma, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add, Prod.mk_add_mk,
    add_zero]

theorem exp_of_val_le_iff (a b : ℤ) : embed_integer_into_gamma a ≤ embed_integer_into_gamma b ↔ a ≤ b := by
  simp [embed_integer_into_gamma, Prod.Lex.toLex_le_toLex]

theorem gamma_eq_exp_neg_log {γ : Γ} (h : γ ≠ 0) (hl : log_cubed_bound γ = 0) :
    γ = embed_integer_into_gamma (-valuation_int_part γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h
  obtain ⟨⟨r, n⟩, rfl⟩ : ∃ y : ℝ × ℤ, Multiplicative.ofAdd (toLex y) = x :=
    ⟨ofLex (Multiplicative.toAdd x), rfl⟩
  simp [log_cubed_bound] at hl
  simp [valuation_int_part, embed_integer_into_gamma, hl]

theorem exp_valuation_zero_eq_one : embed_integer_into_gamma 0 = 1 := rfl

theorem valuation_integer_part_one_eq_zero : valuation_int_part (1 : Γ) = 0 := by
  rw [← exp_valuation_zero_eq_one, valuation_embedded_integer, neg_zero]

theorem log_le_log_iff_2 {γ δ : Γ} (h1 : γ ≠ 0) (h2 : δ ≠ 0) (l1 : log_cubed_bound γ = 0) (height_2_decomposition : log_cubed_bound δ = 0) :
    γ ≤ δ ↔ valuation_int_part δ ≤ valuation_int_part γ := by
  rw [gamma_eq_exp_neg_log h1 l1, gamma_eq_exp_neg_log h2 height_2_decomposition, exp_of_val_le_iff,
    valuation_embedded_integer, valuation_embedded_integer, neg_neg, neg_neg, neg_le_neg_iff]

theorem log_mul_eq_add_valuation_approximation_and_transfer {γ δ : Γ} (h1 : γ ≠ 0) (h2 : δ ≠ 0) (l1 : log_cubed_bound γ = 0) (height_2_decomposition : log_cubed_bound δ = 0) :
    valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ := by
  rw [gamma_eq_exp_neg_log h1 l1, gamma_eq_exp_neg_log h2 height_2_decomposition, ← exp_of_val_mul,
    valuation_embedded_integer, valuation_embedded_integer, valuation_embedded_integer]
  ring

def scaled_valuation_valuation_approximation_and_transfer {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, log_cubed_bound (w g) = 0) (h_forall_k_j : ∀ g, g ≠ 0 → (N : ℤ) ∣ valuation_int_part (w g)) : Valuation L Γ where
  toFun g := if g = 0 then 0 else embed_integer_into_gamma (-(valuation_int_part (w g) / N))
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ↓reduceIte, map_one, valuation_integer_part_one_eq_zero, Int.zero_ediv, neg_zero,
      exp_valuation_zero_eq_one]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [ha, hb, hab, ↓reduceIte]
    rw [map_mul,
      log_mul_eq_add_valuation_approximation_and_transfer ((w.ne_zero_iff).2 ha) ((w.ne_zero_iff).2 hb) (hlg a) (hlg b),
      Int.add_ediv_of_dvd_left (h_forall_k_j a ha), neg_add, exp_of_val_mul]
  map_add_le_max' a b := by
    by_cases hab : a + b = 0
    · simp [hab]
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [ha, hb, hab, ↓reduceIte, le_max_iff, exp_of_val_le_iff, neg_le_neg_iff]
    have hN' : (0 : ℤ) ≤ N := by positivity
    have e := w.map_add a b
    rw [le_max_iff,
      log_le_log_iff_2 ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 ha) (hlg _) (hlg _),
      log_le_log_iff_2 ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 hb) (hlg _) (hlg _)] at e
    rcases e with e | e
    · exact Or.inl (Int.ediv_le_ediv (by omega) e)
    · exact Or.inr (Int.ediv_le_ediv (by omega) e)

theorem scaled_valuation_apply {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, log_cubed_bound (w g) = 0) (h_forall_k_j : ∀ g, g ≠ 0 → (N : ℤ) ∣ valuation_int_part (w g)) {g : L} (hg : g ≠ 0) :
    scaled_valuation_valuation_approximation_and_transfer w N hN hlg h_forall_k_j g = embed_integer_into_gamma (-(valuation_int_part (w g) / N)) := by
  show (if g = 0 then _ else _) = _
  simp only [hg, ↓reduceIte]

theorem log_scaled_valuation_eq_div {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, log_cubed_bound (w g) = 0) (h_forall_k_j : ∀ g, g ≠ 0 → (N : ℤ) ∣ valuation_int_part (w g)) (g : L) :
    valuation_int_part (scaled_valuation_valuation_approximation_and_transfer w N hN hlg h_forall_k_j g) = valuation_int_part (w g) / N := by
  by_cases hg : g = 0
  · subst hg
    have : (scaled_valuation_valuation_approximation_and_transfer w N hN hlg h_forall_k_j) 0 = 0 := map_zero _
    rw [this, map_zero]; simp [valuation_int_part]
  rw [scaled_valuation_apply w N hN hlg h_forall_k_j hg, valuation_embedded_integer, neg_neg]

theorem scaled_valuation_val_zero {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, log_cubed_bound (w g) = 0) (h_forall_k_j : ∀ g, g ≠ 0 → (N : ℤ) ∣ valuation_int_part (w g)) (g : L) :
    log_cubed_bound (scaled_valuation_valuation_approximation_and_transfer w N hN hlg h_forall_k_j g) = 0 := by
  by_cases hg : g = 0
  · subst hg
    have : (scaled_valuation_valuation_approximation_and_transfer w N hN hlg h_forall_k_j) 0 = 0 := map_zero _
    rw [this]; simp [log_cubed_bound]
  rw [scaled_valuation_apply w N hN hlg h_forall_k_j hg, exp_of_val_zero]

theorem exists_eq_val_of_four {L : Type} [Field L] (w : Valuation L Γ) (u : Fin 4 → L) :
    ∃ k, norm_sup w u = w (u k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  exact ⟨k, hk⟩


theorem four_element_property_preserved {L K F : Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (j : L →+* F) (e : ℂ →+* K) (hj : ∀ c, j (algebraMap ℂ L c) = algebraMap K F (e c))
    (u : Fin 4 → L) (hu : ∀ i, u i ≠ 0) (hat : valuation_divisibility_property_valuation_dichotomy_main ℂ u fun _ e => e = 0 ∨ 7 ≤ e) :
    valuation_divisibility_property_valuation_dichotomy_main K (fun i => j (u i)) fun _ e => e = 0 ∨ 7 ≤ e := by
  intro v boolean_component_weight _ i
  set w : Valuation L Γ := v.comap j with h_w_def
  have hwa : ∀ g, w g = v (j g) := fun g => rfl
  have add_order_eq_n : to_fin_conversion v (fun i => j (u i)) i = to_fin_conversion w u i := rfl
  rw [add_order_eq_n]
  have hlg : ∀ g, log_cubed_bound (w g) = 0 := fun g => boolean_component_weight.1 (j g)
  have hw0 : ∀ g, g ≠ 0 → w g ≠ 0 := fun g hg => (w.ne_zero_iff).2 hg
  have hmul : ∀ a b, a ≠ 0 → b ≠ 0 → valuation_int_part (w (a * b)) = valuation_int_part (w a) + valuation_int_part (w b) := fun a b ha hb => by
    rw [map_mul, log_mul_eq_add_valuation_approximation_and_transfer (hw0 a ha) (hw0 b hb) (hlg a) (hlg b)]
  let H : AddSubgroup ℤ :=
    { carrier := {n | ∃ g, g ≠ 0 ∧ valuation_int_part (w g) = n}
      zero_mem' := ⟨1, one_ne_zero, by rw [map_one, valuation_integer_part_one_eq_zero]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_ne_zero ha hb, hmul a b ha hb⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
        have := hmul a a⁻¹ ha (inv_ne_zero ha)
        rw [mul_inv_cancel₀ ha, map_one, valuation_integer_part_one_eq_zero] at this
        omega }
  obtain ⟨a, hH⟩ := Int.subgroup_cyclic H
  have mem : ∀ n, n ∈ H ↔ a ∣ n := fun n => by
    rw [hH, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
  have hdvd : ∀ g, g ≠ 0 → a ∣ valuation_int_part (w g) := fun g hg => (mem _).1 ⟨g, hg, rfl⟩
  obtain ⟨k, hk⟩ := exists_eq_val_of_four w u
  have h_base_change : ∀ (w' : Valuation L Γ), to_fin_conversion w' u i = valuation_int_part (w' (u i)) - valuation_int_part (norm_sup w' u) := fun _ => rfl
  by_cases a0 : a = 0
  · subst a0
    left
    rw [h_base_change, hk, zero_dvd_iff.1 (hdvd _ (hu i)), zero_dvd_iff.1 (hdvd _ (hu k)), sub_zero]
  set N : ℕ := a.natAbs with card_def_x
  have hN : 0 < N := Int.natAbs_pos.2 a0
  have h_forall_k_j : ∀ g, g ≠ 0 → (N : ℤ) ∣ valuation_int_part (w g) := fun g hg => Int.natAbs_dvd.2 (hdvd g hg)
  obtain ⟨t, height_of_finite_family_nonneg, applied_result⟩ : (N : ℤ) ∈ H := (mem _).2 (Int.dvd_natAbs.2 dvd_rfl)
  set w' := scaled_valuation_valuation_approximation_and_transfer w N hN hlg h_forall_k_j with h_w_def_2
  have specialized_chart_implication : ∀ g, valuation_int_part (w' g) = valuation_int_part (w g) / N := log_scaled_valuation_eq_div w N hN hlg h_forall_k_j
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have intertwining_structured_decomposition_partition_3 : theory_with_continuous_lub ℂ w' := by
    refine ⟨scaled_valuation_val_zero w N hN hlg h_forall_k_j, fun c => ?_⟩
    rw [specialized_chart_implication, hwa, hj, boolean_component_weight.2, Int.zero_ediv]
  have h1 : ∃ t, valuation_int_part (w' t) = 1 := ⟨t, by rw [specialized_chart_implication, applied_result, Int.ediv_self hN']⟩
  have hk' : norm_sup w' u = w' (u k) := by
    refine le_antisymm (Finset.sup_le fun m _ => ?_)
      (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
    have hm : w (u m) ≤ w (u k) := hk ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m)
    rw [log_le_log_iff_2 (hw0 _ (hu m)) (hw0 _ (hu k)) (hlg _) (hlg _)] at hm
    have hm' : valuation_int_part (w (u k)) / N ≤ valuation_int_part (w (u m)) / N := Int.ediv_le_ediv (by omega) hm
    rw [scaled_valuation_apply w N hN hlg h_forall_k_j (hu m),
      scaled_valuation_apply w N hN hlg h_forall_k_j (hu k),
      exp_of_val_le_iff]
    omega
  have key : to_fin_conversion w u i = N * to_fin_conversion w' u i := by
    rw [h_base_change, h_base_change, hk, hk', specialized_chart_implication, specialized_chart_implication, mul_sub, Int.mul_ediv_cancel' (h_forall_k_j _ (hu i)),
      Int.mul_ediv_cancel' (h_forall_k_j _ (hu k))]
  rw [key]
  rcases hat w' intertwining_structured_decomposition_partition_3 h1 i with h | h
  · left; rw [h, mul_zero]
  · right
    have : (1 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith

theorem exists_valuation_exceeding_one {L K F : Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (hC : transcendental_degree_one_with_rational_algebraic ℂ L) (j : L →+* F)
    (h_cone_admissibility : ∀ O ∈ upper_range_set ℂ L, ∃ v : Valuation F Γ, theory_with_continuous_lub K v ∧ ∀ g, v (j g) ≤ 1 ↔ g ∈ O) :
    ∃ v : Valuation F Γ, theory_with_continuous_lub K v ∧ ∃ g, 1 < v g := by
  obtain ⟨O, hO⟩ := nonempty_valuation_set hC
  obtain ⟨v, boolean_component_weight, h_val_psi_iff⟩ := h_cone_admissibility O hO
  obtain ⟨⟨t, ht, -⟩, -⟩ := hC
  have key : ∃ g, g ∉ O := by
    by_cases h : t ∈ O
    · obtain ⟨c, hc⟩ := hO.2 t h
      have h0 : t - algebraMap ℂ L c ≠ 0 := fun e =>
        ht (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
      refine ⟨(t - algebraMap ℂ L c)⁻¹, fun hm => ?_⟩
      have h1 := (O.valuation_le_one_iff _).2 hm
      have h2 : O.valuation (t - algebraMap ℂ L c) ≠ 0 := O.valuation.ne_zero_iff.2 h0
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 h2)] at h1
      exact (not_le.2 hc) h1
    · exact ⟨t, h⟩
  obtain ⟨g, hg⟩ := key
  exact ⟨v, boolean_component_weight, j g, lt_of_not_ge fun h => hg ((h_val_psi_iff g).1 h)⟩

theorem valuation_log_mul_valuation_approximation_and_transfer {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold valuation_int_part
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = _
  ring

theorem log_valuation_nonzero_for_gt_one {a : Γ} (h1 : 1 < a) (hl : log_cubed_bound a = 0) : valuation_int_part a ≠ 0 := by
  intro h0
  have ha : a ≠ 0 := (zero_lt_one.trans h1).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  unfold valuation_int_part at h0
  unfold log_cubed_bound at hl
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 hl
  have hx : x = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by simpa using h0)
  rw [hx, WithZero.coe_one] at h1
  exact lt_irrefl _ h1

theorem valuation_ratio_invariance {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : to_fin_conversion w (fun k => u k / u 0) i = to_fin_conversion w u i := by
  have hc : w (u 0)⁻¹ ≠ 0 := (map_ne_zero w).2 (inv_ne_zero (hu 0))
  have hn : norm_sup w u ≠ 0 := ((zero_lt_iff.2 ((map_ne_zero w).2 (hu 0))).trans_le
    (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0))).ne'
  have e1 : norm_sup w (fun k => u k / u 0) = norm_sup w u * w (u 0)⁻¹ := by
    unfold norm_sup
    simp only [div_eq_mul_inv, map_mul]
    exact (Finset.apply_sup_eq_sup_comp (· * w (u 0)⁻¹)
      (fun x y => Monotone.map_sup (f := (· * w (u 0)⁻¹)) (fun _ _ h => by dsimp only; gcongr) x y)
      (by simp)).symm
  unfold to_fin_conversion
  rw [e1]
  simp only [div_eq_mul_inv, map_mul]
  rw [valuation_log_mul_valuation_approximation_and_transfer ((map_ne_zero w).2 (hu i)) hc, valuation_log_mul_valuation_approximation_and_transfer hn hc]
  ring

theorem existence_of_eighth_root_extension (h_proportionality : auxiliary_decomposition_data_height_bound_specialization) {K F : Type} [Field K] [Field F] [Algebra K F] (φ : ℂ ≃+* K)
    (D : Derivation K F F) (hF : transcendental_degree_one_with_rational_algebraic K F) (hD : derivation_kernel_condition D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (z_sub_x_ne_zero : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ e = 8) (v : Valuation F Γ) (boolean_component_weight : theory_with_continuous_lub K v)
    (hv1 : ∃ g, 1 < v g) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (j' : F →+* L') (a : Fin 4 → L'),
      transcendental_degree_one_with_rational_algebraic ℂ L' ∧ kaehler_differential_rank ℂ L' ≤ 1 ∧ (∀ i, a i ^ 8 = j' (u i / u 0)) ∧
      ∀ c : ℂ, j' (algebraMap K F (φ c)) = algebraMap ℂ L' c := by
  let _ : Algebra ℂ F := ((algebraMap K F).comp φ.toRingHom).toAlgebra
  have hA : ∀ c : ℂ, algebraMap ℂ F c = algebraMap K F (φ c) := fun _ => rfl
  have hA' : ∀ k : K, algebraMap K F k = algebraMap ℂ F (φ.symm k) := fun k => by
    rw [hA, φ.apply_symm_apply]
  have hP : ∀ w : Valuation F Γ, theory_with_continuous_lub K w → theory_with_continuous_lub ℂ w := fun w h =>
    ⟨h.1, fun c => by rw [hA]; exact h.2 _⟩
  have hP' : ∀ w : Valuation F Γ, theory_with_continuous_lub ℂ w → theory_with_continuous_lub K w := fun w h =>
    ⟨h.1, fun c => by rw [hA']; exact h.2 _⟩
  let D' : Derivation ℂ F F :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, Algebra.smul_def, hA]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun a b => D.leibniz a b }
  have hAlg : ∀ x : F, IsAlgebraic ℂ x → IsAlgebraic K x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.toRingHom, (Polynomial.map_ne_zero_iff φ.injective).2 hp, by
      rw [aeval_def, eval₂_map]; exact e⟩
  have algebraic_transfer : ∀ x : F, IsAlgebraic K x → IsAlgebraic ℂ x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.symm.injective).2 hp, by
      have h : (algebraMap ℂ F).comp φ.symm.toRingHom = algebraMap K F :=
        RingHom.ext fun k => (hA' k).symm
      rw [aeval_def, eval₂_map, h]; exact e⟩
  have hC : transcendental_degree_one_with_rational_algebraic ℂ F := by
    obtain ⟨⟨t, ht, hfin⟩, halg⟩ := hF
    refine ⟨⟨t, fun h => ht (hAlg t h), ?_⟩, fun x hx => ?_⟩
    · have hsub : ∀ x ∈ K⟮t⟯, x ∈ ℂ⟮t⟯ := by
        intro x hx
        have hle : K⟮t⟯.toSubfield ≤ ℂ⟮t⟯.toSubfield := by
          rw [adjoin_toSubfield]
          refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
          · rintro _ ⟨k, rfl⟩
            rw [hA']
            exact ℂ⟮t⟯.algebraMap_mem _
          · rw [Set.singleton_subset_iff]
            exact mem_adjoin_simple_self ℂ t
        exact hle hx
      let _ : Algebra K⟮t⟯ ℂ⟮t⟯ := RingHom.toAlgebra
        { toFun := fun x => ⟨x.1, hsub x.1 x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have : IsScalarTower K⟮t⟯ ℂ⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact Module.Finite.of_restrictScalars_finite K⟮t⟯ ℂ⟮t⟯ F
    · obtain ⟨c, hc⟩ := halg x (hAlg x hx)
      exact ⟨φ.symm c, (hA' c).symm.trans hc⟩
  have h_eval_factor : derivation_kernel_condition D' :=
    ⟨fun g h => by
      obtain ⟨c, hc⟩ := hD.ker g h
      exact ⟨φ.symm c, hc.trans (hA' c)⟩,
     fun w hw g hg => hD.reg w (hP' w hw) g hg,
     fun g h => by
      obtain ⟨c, hc⟩ := hD.const g fun w hw => h w (hP w hw)
      exact ⟨φ.symm c, hc.trans (hA' c)⟩⟩
  have hu' : ∀ i, u i / u 0 ≠ 0 := fun i => div_ne_zero (hu i) (hu 0)
  have hat : valuation_divisibility_property_valuation_dichotomy_main ℂ (fun i => u i / u 0) fun _ e => 8 ∣ e := fun w hw ht i => by
    rw [valuation_ratio_invariance w u hu i]
    rcases z_sub_x_ne_zero w (hP' w hw) ht i with h | h <;> simp [h]
  obtain ⟨g, hg⟩ := hv1
  obtain ⟨L, _, _, j, a, hL, g_in_closure, ha, -⟩ := h_proportionality ℂ F D' (fun i => u i / u 0) v hC h_eval_factor hu'
    (div_self (hu 0)) hat (hP v boolean_component_weight) ⟨g, log_valuation_nonzero_for_gt_one hg (boolean_component_weight.1 g)⟩
  exact ⟨L, _, _, j.toRingHom, a, hL, g_in_closure, ha, fun c => j.commutes c⟩

theorem special_configuration_preservation (hL : valuation_derivation_core.eighth_power_sum_condition) {L L' : Type} [Field L] [Algebra ℂ L] [Field L']
    [Algebra ℂ L'] (J : L →+* L') (left_kernel_of_one_minus_eps : ∀ c : ℂ, J (algebraMap ℂ L c) = algebraMap ℂ L' c)
    (hC : transcendental_degree_one_with_rational_algebraic ℂ L') (hg : kaehler_differential_rank ℂ L' ≤ 1) (u : Fin 4 → L) (hsum : ∑ i, u i = 0)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (pred_trace : ∃ i j, Transcendental ℂ (u i / u j)) (a : Fin 4 → L') (ha : ∀ i, a i ^ 8 = J (u i / u 0)) :
    valuation_derivation_core.eighth_power_decomposition fun i => J (u i / u 0) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by norm_num : 0 < 8)
  have z_pow_eight_eq_neg_one : (algebraMap ℂ L' ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have h0 : J (u 0 / u 0) = 1 := by rw [div_self (kernel_nonzero_3 0), map_one]
  have theta_series_eq : ∑ i, J (u i / u 0) = 0 := by
    rw [← map_sum, ← Finset.sum_div, hsum, zero_div, map_zero]
  have h_upper_bound : valuation_derivation_core.closure_set ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] =
      fun i => J (u i / u 0) := by
    funext i
    fin_cases i <;> simp [valuation_derivation_core.closure_set, mul_pow, z_pow_eight_eq_neg_one, ha, -map_div₀]
  have h_lift_preserves_pair : ∀ i, i ≠ 0 → J (u i / u 0) ≠ -1 := by
    intro i hi h
    apply hoff 0 i (Ne.symm hi)
    have e : J ((u 0 + u i) / u 0) = 0 := by rw [add_div, map_add, h, h0, add_neg_cancel]
    exact (div_eq_zero_iff.1 ((map_eq_zero J).1 e)).resolve_right (kernel_nonzero_3 0)
  have key := hL L' ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] hC hg ?_ ?_
  · rcases key with h | h | h | h
    · exfalso
      refine h_lift_preserves_pair 1 (by decide) ?_
      simp [mul_pow, z_pow_eight_eq_neg_one, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine h_lift_preserves_pair 2 (by decide) ?_
      simp [mul_pow, z_pow_eight_eq_neg_one, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine h_lift_preserves_pair 3 (by decide) ?_
      simp [ha, h0, -map_div₀] at h
      linear_combination h
    · rwa [h_upper_bound] at h
  · simp [mul_pow, z_pow_eight_eq_neg_one, ha, h0, -map_div₀]
    rw [Fin.sum_univ_four, h0] at theta_series_eq
    linear_combination theta_series_eq
  · rintro ⟨g, c, hc⟩
    obtain ⟨i, j, hij⟩ := pred_trace
    have boolean_component_weight : ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] =
        fun i => algebraMap ℂ L' (c i) * g := funext hc
    have hw : ∀ i, J (u i / u 0) = algebraMap ℂ L' (valuation_derivation_core.closure_set c i) * g ^ 8 := by
      intro i
      rw [← congrFun h_upper_bound i, boolean_component_weight]
      fin_cases i <;> simp [valuation_derivation_core.closure_set, mul_pow]
    have hc0 : algebraMap ℂ L' (valuation_derivation_core.closure_set c 0) * g ^ 8 = 1 := by rw [← hw 0, h0]
    have quadratic_form_real_part_nonnegativity : algebraMap ℂ L' (valuation_derivation_core.closure_set c 0) ≠ 0 := left_ne_zero_of_mul_eq_one hc0
    have hk : ∀ i, u i / u 0 = algebraMap ℂ L (valuation_derivation_core.closure_set c i / valuation_derivation_core.closure_set c 0) := by
      intro i
      apply J.injective
      rw [left_kernel_of_one_minus_eps, hw i, map_div₀, eq_div_iff quadratic_form_real_part_nonnegativity]
      linear_combination (algebraMap ℂ L' (valuation_derivation_core.closure_set c i)) * hc0
    apply hij
    rw [← div_div_div_cancel_right₀ (kernel_nonzero_3 0) (u i) (u j), hk i, hk j, ← map_div₀]
    exact isAlgebraic_algebraMap _

theorem special_config_preserved_under_ring_hom {R R' : Type} [Field R] [Field R'] (f : R →+* R') {u : Fin 4 → R}
    (h : valuation_derivation_core.eighth_power_decomposition u) : valuation_derivation_core.eighth_power_decomposition fun i => f (u i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  refine ⟨σ, f α, f A, f B, f C, f E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_pow, h1, map_ofNat]
  · rw [← map_pow, h2]
  · rw [← map_pow, h3]
  · rw [← map_pow, h4, map_neg]
  · rw [← map_pow, h5, map_neg]
  · simp only [← map_pow, ← map_add, ← map_mul, reduction_coordinate_height_dichotomy]
  · simp only [← map_pow, ← map_add, ← map_mul, h7]

theorem special_config_preserved_under_scalar_eighth_power {R : Type} [Field R] {w u : Fin 4 → R} (β : R)
    (hw : ∀ i, β ^ 8 * w i = u i) (h : valuation_derivation_core.eighth_power_decomposition w) : valuation_derivation_core.eighth_power_decomposition u := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  refine ⟨σ, α, β * A, β * B, β * C, β * E, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, h2, hw]
  · rw [mul_pow, h3, hw]
  · rw [mul_pow, h4, mul_neg, hw]
  · rw [mul_pow, h5, mul_neg, hw]
  · linear_combination β ^ 2 * reduction_coordinate_height_dichotomy
  · linear_combination β ^ 2 * h7

theorem special_config_preserved_under_algebra_map {L L' : Type} [Field L] [Field L'] [Algebra L L'] (w : Fin 4 → L)
    (h : valuation_derivation_core.eighth_power_decomposition fun i => algebraMap L L' (w i)) :
    valuation_derivation_core.eighth_power_decomposition fun i => algebraMap L (algebraicClosure L L') (w i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  have hm : ∀ (x : L') (c : L), (x ^ 8 = algebraMap L L' c ∨ x ^ 8 = -algebraMap L L' c) →
      x ∈ algebraicClosure L L' := by
    intro x c hx
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (n := 8) (by norm_num) ?_
    rcases hx with hx | hx <;> rw [hx]
    · exact isIntegral_algebraMap
    · exact isIntegral_algebraMap.neg
  have hα : α ∈ algebraicClosure L L' := by
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (n := 4) (by norm_num) ?_
    rw [h1, ← map_ofNat (algebraMap L L') 2]
    exact isIntegral_algebraMap
  have hA := hm A _ (Or.inl h2)
  have hB := hm B _ (Or.inl h3)
  have hC := hm C _ (Or.inr h4)
  have hE := hm E _ (Or.inr h5)
  refine ⟨σ, ⟨α, hα⟩, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, ⟨E, hE⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Subtype.val_injective <;> simp [h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7] <;>
    exact (map_ofNat (algebraicClosure L L').val 2).symm

theorem special_config_via_normalized_ratios {L L' : Type} [Field L] [Field L'] (J : L →+* L') (u : Fin 4 → L)
    (hu : u 0 ≠ 0) (h : valuation_derivation_core.eighth_power_decomposition fun i => J (u i / u 0)) :
    valuation_derivation_core.eighth_power_decomposition fun i => algebraMap L (AlgebraicClosure L) (u i) := by
  let _ := J.toAlgebra
  have h' : valuation_derivation_core.eighth_power_decomposition fun i => algebraMap L L' (u i / u 0) := h
  have hM := special_config_preserved_under_algebra_map _ h'
  let φ : algebraicClosure L L' →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  have h2 := special_config_preserved_under_ring_hom φ.toRingHom hM
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at h2
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) (u 0))
    (n := 8) (by norm_num)
  refine special_config_preserved_under_scalar_eighth_power β (fun i => ?_) h2
  rw [hβ, ← map_mul, mul_div_cancel₀ _ hu]

end valuation_approximation_and_transfer

theorem main_theorem_instance_valuation_geometric_conditions : implication_chain_to_transcendental_ratio := by
  intro hG hDf hA hE h_proportionality hL L _ _ u hC hg hsum kernel_nonzero_3 hoff pred_trace hat
  rcases hG ℂ L hC hg (valuation_approximation_and_transfer.nonempty_valuation_set hC) with ⟨t, ht⟩ | ⟨f, t, y, f1, f2, parametric_hypotheses_imply_cardinality_bound⟩
  · obtain ⟨i, k, hik⟩ := pred_trace
    have tt := valuation_approximation_and_transfer.transcendental_generation_preservation t _ ht hik
    obtain ⟨g, P, hg0, h0, hcop, integer_primitive⟩ := valuation_approximation_and_transfer.common_factorization_four_elements t ht tt u kernel_nonzero_3
    obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain⟩ := valuation_approximation_and_transfer.transfer_polynomial_properties t tt u hsum hoff ⟨i, k, hik⟩ hat g P hg0
      h0 hcop integer_primitive (valuation_approximation_and_transfer.exists_valuation_root_multiplicity t ht tt) (valuation_approximation_and_transfer.exists_valuation_degree t ht tt)
    exact (valuation_approximation_and_transfer.contradiction_from_polynomial_conditions hDf P h0 s1 s2 hcop main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains hypotheses_implication_chain).elim
  · obtain ⟨φ⟩ := valuation_approximation_and_transfer.complex_padic_ring_equiv
    obtain ⟨F, _, _, D, j, -, -, q, hj, -, -, h_cone_admissibility⟩ := hA 2 ℂ L φ.toRingHom f t y (by norm_num) f1 f2 parametric_hypotheses_imply_cardinality_bound
    obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := q rfl
    have h_prob_bound := valuation_approximation_and_transfer.four_element_property_preserved j φ.toRingHom hj u kernel_nonzero_3 hat
    have inj := j.injective
    have constrained_kernel_image_submodule : valuation_dichotomy_main.sub_equiv_inductive D (fun i => j (u i)) := by
      refine ⟨?_, fun i => (map_ne_zero j).2 (kernel_nonzero_3 i), fun i k hik => ?_, ?_⟩
      · rw [← map_sum, hsum, map_zero]
      · rw [← map_add]; exact (map_ne_zero j).2 (hoff i k hik)
      · obtain ⟨i, k, hik⟩ := pred_trace
        refine ⟨i, k, fun h0 => hik ?_⟩
        obtain ⟨c, hc⟩ := q_bracket_bound.ker _ h0
        rw [← map_div₀] at hc
        have e1 : u i / u k = algebraMap ℂ L (φ.symm c) := inj (by rw [hc, hj]; simp)
        rw [e1]; exact isAlgebraic_algebraMap _
    have z_sub_x_ne_zero := hE (PadicAlgCl 2) F D (fun i => j (u i)) constrained_kernel_image_submodule q_bracket_bound pm_identity ev_negation_identity h_prob_bound
    obtain ⟨v, boolean_component_weight, hv1⟩ := valuation_approximation_and_transfer.exists_valuation_exceeding_one hC j h_cone_admissibility
    obtain ⟨L', _, _, j', a, hC', hg', ha, hj'⟩ := valuation_approximation_and_transfer.existence_of_eighth_root_extension h_proportionality φ D pm_identity q_bracket_bound
      (fun i => j (u i)) (fun i => (map_ne_zero j).2 (kernel_nonzero_3 i)) z_sub_x_ne_zero v boolean_component_weight hv1
    have left_kernel_of_one_minus_eps : ∀ c : ℂ, (j'.comp j) (algebraMap ℂ L c) = algebraMap ℂ L' c := fun c => by
      rw [RingHom.comp_apply, hj]; exact hj' c
    have h_main_implication_2 := valuation_approximation_and_transfer.special_configuration_preservation hL (j'.comp j) left_kernel_of_one_minus_eps hC' hg' u hsum kernel_nonzero_3 hoff pred_trace a
      (fun i => by simp only [ha, RingHom.comp_apply, map_div₀])
    exact valuation_approximation_and_transfer.special_config_via_normalized_ratios (j'.comp j) u (kernel_nonzero_3 0) h_main_implication_2

end bounded_height_framework.valuation_geometric_conditions
