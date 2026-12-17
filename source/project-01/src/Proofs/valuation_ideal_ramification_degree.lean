module
public import Proofs.galois_height_averaging

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3
open bounded_height_framework_2.height_bound_implications.Core NumberField IsDedekindDomain
open scoped Pointwise

theorem card_stabilizer_coset_bijection {G X : Type*} [Group G] [Finite G] [MulAction G X] (x : X)
    (Y : Set X) (hY : Y.Finite) (y_in_orbit : Y ⊆ MulAction.orbit G x) :
    Nat.card {g : G // g • x ∈ Y} = Y.ncard * Nat.card {h : G // h • x = x} := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    Set.ncard_eq_toFinset_card Y hY,
    Finset.card_eq_sum_card_fiberwise (f := fun g => g • x) (t := hY.toFinset) (by
      intro g hg
      simpa using hg)]
  refine Finset.sum_const_nat fun y hy => ?_
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨g₀, rfl⟩ := y_in_orbit hy
  refine Finset.card_nbij' (fun g => g₀⁻¹ * g) (fun h => g₀ * h) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg.2, inv_smul_smul]
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [mul_smul, hh]
    exact ⟨hy, rfl⟩
  · intro g _
    simp
  · intro h _
    simp

theorem valuation_inequality_iff_ideal_comap {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (τ : F →+* L) (w : homogeneous_prime_annihilator L) (P : homogeneous_prime_annihilator F) :
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) ↔
      w.asIdeal.comap (RingOfIntegers.mapRingHom τ) = P.asIdeal := by
  constructor
  · intro h
    ext a
    rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    exact (h (a : F)).symm
  · intro h y
    let : Algebra F L := τ.toAlgebra
    have : w.asIdeal.LiesOver P.asIdeal := ⟨h.symm⟩
    have he : P.valuation F y ^ P.asIdeal.ramificationIdx' w.asIdeal = w.valuation L (τ y) :=
      HeightOneSpectrum.valuation_liesOver L P w y
    have kernel_nonzero : P.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
    rw [← he]
    constructor
    · intro hy
      exact pow_lt_one₀ zero_le hy kernel_nonzero
    · intro hy
      by_contra hc
      exact not_le.mpr hy (one_le_pow₀ (not_lt.mp hc))

theorem ideal_comap_gal_action_commute {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (σ : F →+* L) (g : L ≃ₐ[ℚ] L) (I : Ideal (𝓞 L)) :
    I.comap (RingOfIntegers.mapRingHom ((g : L →+* L).comp σ)) = (g⁻¹ • I).comap (RingOfIntegers.mapRingHom σ) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  rfl

def prime_ideal_of_int_algebraic_height_bounds_5 (q : ℕ) (hq : q.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(q : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)
  ne_bot := by simpa using hq.ne_zero

theorem prime_lies_over_ramified {K : Type} [Field K] [NumberField K] (q : ℕ) (hq : q.Prime) (v : homogeneous_prime_annihilator K)
    (ratio_le_sum_cross : (q : 𝓞 K) ∈ v.asIdeal) : v.asIdeal.LiesOver (prime_ideal_of_int_algebraic_height_bounds_5 q hq).asIdeal := by
  refine ⟨((prime_ideal_of_int_algebraic_height_bounds_5 q hq).isPrime.isMaximal (prime_ideal_of_int_algebraic_height_bounds_5 q hq).ne_bot).eq_of_le
    (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
  rw [prime_ideal_of_int_algebraic_height_bounds_5, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact ratio_le_sum_cross

theorem valuation_degree_formula_algebraic_height_bounds_5_3 : valuation_degree_formula_algebraic_height_bounds_5_2 := by
  intro L F _ _ _ _ _ σ w q P hw neg_j_tau_product
  obtain ⟨hq, hqw⟩ := hw
  classical
  let : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq (fun x => (σ.commutes x).symm)
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  set v := prime_ideal_of_int_algebraic_height_bounds_5 q hq with ratio_le_sum_cross
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have hwv : w.asIdeal.LiesOver v.asIdeal := prime_lies_over_ramified q hq w hqw
  have h_matrix_identity : P.asIdeal.LiesOver v.asIdeal := prime_lies_over_ramified q hq P neg_j_tau_product
  set G := L ≃ₐ[ℚ] L
  set X := v.asIdeal.primesOver (𝓞 L)
  set Y := P.asIdeal.primesOver (𝓞 L)
  have as_ideal_in_x : w.asIdeal ∈ X := ⟨inferInstance, hwv⟩
  have h_galois_stable : ∀ g : G, g • w.asIdeal ∈ X := fun g => ⟨inferInstance, inferInstance⟩
  have h_factorization_13 : Nat.card {g : G // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} =
      Nat.card {g : G // g • w.asIdeal ∈ Y} := by
    refine Nat.card_congr ((Equiv.inv G).subtypeEquiv fun g => ?_)
    refine (valuation_inequality_iff_ideal_comap ((g : L →+* L).comp σ.toRingHom) w P).trans ?_
    rw [ideal_comap_gal_action_commute, Equiv.inv_apply]
    have := (h_galois_stable g⁻¹).1
    constructor
    · intro h
      exact ⟨inferInstance, ⟨h.symm⟩⟩
    · rintro ⟨_, h⟩
      exact h.over.symm
  have h_subset_orbit : X ⊆ MulAction.orbit G w.asIdeal := by
    rintro Q ⟨_, _⟩
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q G
    exact ⟨g, hg⟩
  have hYX : Y ⊆ X := by
    rintro Q ⟨_, _⟩
    exact ⟨inferInstance, Ideal.LiesOver.trans Q P.asIdeal v.asIdeal⟩
  have h_card_primes := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) G
  have h_ncard_primes := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.asIdeal (𝓞 L) (L ≃ₐ[F] L)
  have h_min_spec : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h_alg_indep_apply : Nat.card (L ≃ₐ[F] L) ≠ 0 := Nat.card_pos.ne'
  have h_n_plus_one_x_lt_one : X.ncard ≠ 0 := fun h => h_min_spec (by rw [← h_card_primes, h, zero_mul])
  have h_strict_witness : Y.ncard ≠ 0 := fun h => h_alg_indep_apply (by rw [← h_ncard_primes, h, zero_mul])
  have h_last_mul_zero : X.Finite := Set.finite_of_ncard_ne_zero h_n_plus_one_x_lt_one
  have finite_set_x : Y.Finite := Set.finite_of_ncard_ne_zero h_strict_witness
  have hGX : Nat.card G = X.ncard * Nat.card {h : G // h • w.asIdeal = w.asIdeal} := by
    rw [← card_stabilizer_coset_bijection w.asIdeal X h_last_mul_zero h_subset_orbit]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv h_galois_stable)).symm
  have h_card_bijection := card_stabilizer_coset_bijection w.asIdeal Y finite_set_x (hYX.trans h_subset_orbit)
  obtain ⟨Q, hQ⟩ := Set.nonempty_of_ncard_ne_zero h_strict_witness
  obtain ⟨_, _⟩ := hQ
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P.asIdeal v.asIdeal
  have heX := Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q G
  have hfX := Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q G
  have ramification_idx_eq := Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q (L ≃ₐ[F] L)
  have h_witness_108 := Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q (L ≃ₐ[F] L)
  have h_ramification_tower := Ideal.ramificationIdx_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have h_exists_28 := Ideal.inertiaDeg_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have hGH : Nat.card (L ≃ₐ[F] L) * Module.finrank ℚ F = Nat.card G := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, mul_comm,
      Module.finrank_mul_finrank ℚ F L]
  have log_bound : Nat.card {g : G // g • w.asIdeal ∈ Y} * Module.finrank ℚ F =
      Nat.card G * (P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ) := by
    have hS : Nat.card {h : G // h • w.asIdeal = w.asIdeal} =
        v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h_n_plus_one_x_lt_one)
      rw [← hGX, h_card_primes]
    rw [h_card_bijection, hS, heX, hfX, h_ramification_tower, h_exists_28, ← hGH, ← h_ncard_primes, ramification_idx_eq, h_witness_108]
    ring
  have add_order_eq_n_2 : to_fin_conversion P (q : F) = P.asIdeal.ramificationIdx ℤ := by
    have h1 := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hq.ne_zero) rfl,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot] at h1
    have h2 : P.valuation F (q : F) = P.intValuation (algebraMap ℤ (𝓞 F) (q : ℤ)) := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
      simp
    rw [to_fin_conversion, h2, ← h1, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  have hnorm : (Ideal.absNorm P.asIdeal : ℝ) = (q : ℝ) ^ P.asIdeal.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := P.asIdeal)]
    simp [ratio_le_sum_cross, prime_ideal_of_int_algebraic_height_bounds_5]
  rw [h_factorization_13, add_order_eq_n_2, hnorm, Real.log_pow]
  have card_finrank_eq : (Nat.card {g : G // g • w.asIdeal ∈ Y} : ℝ) * Module.finrank ℚ F =
      Nat.card G * ((P.asIdeal.ramificationIdx ℤ : ℝ) * P.asIdeal.inertiaDeg ℤ) := by
    exact_mod_cast log_bound
  push_cast
  linear_combination Real.log q * card_finrank_eq

end bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3
