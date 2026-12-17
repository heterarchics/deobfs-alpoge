module
public import Proofs.weierstrass_curve_data
public import Proofs.minimal_weierstrass_model
public import Proofs.ramification_inertia_valuation
public import Proofs.stabilizer_cardinality_bound
public import Proofs.prime_ideal_valuation
public import Proofs.torsion_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Module

private lemma valuation_le_one_iff_nonneg_val_valuation_height_bounds_5 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (x : K) : w.valuation K x ≤ 1 ↔ 0 ≤ valuation_log_at w x := by
  by_cases hx : x = 0
  · simp [hx, valuation_log_at]
  have h0 : w.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [valuation_log_at, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma coprime_nat_not_in_ideal_valuation_height_bounds_5 {R : Type} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {p n : ℕ}
    (hcop : Nat.Coprime n p) (hp : (p : R) ∈ I) : (n : R) ∉ I := by
  intro hn
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hcop : IsCoprime (n : ℤ) p)
  apply hI
  rw [Ideal.eq_top_iff_one]
  have h := congrArg (Int.cast : ℤ → R) hab
  push_cast at h
  rw [← h]
  exact I.add_mem (I.mul_mem_left _ hn) (I.mul_mem_left _ hp)

private lemma valuation_of_p_and_1728_at_special_place {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : (n : 𝓞 K) ∉ w.asIdeal) :
    w.valuation K (n : K) = 1 := by
  have h := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) (v := w)).2 hn
  rwa [map_natCast] at h

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Classical in
theorem galois_descent_p_torsion [IsGalois F L] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (p : ℕ)
    [Fact p.Prime] (hp : 5 ≤ p) (v : HeightOneSpectrum (𝓞 F)) (h_selector_def : (p : 𝓞 F) ∈ v.asIdeal)
    (hj : v.valuation F (j_invariant_variant W) ≤ 1) (u : L) (hu : u ^ 12 = algebraMap F L W.Δ)
    (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective eL)
    (hs : ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
      ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a))
    (ρ : Option (ZMod p) → F)
    (hρ : ∀ c, algebraMap F L (ρ c) = division_polynomial_product (W.baseChange L) p (eL (zmod_pair_selector p c)))
    (hsum : ∑ c, valuation_log_at v (ρ c) = -12 * valuation_log_at v (p : F)) :
    ∃ (P : HeightOneSpectrum (𝓞 L)) (W' : WeierstrassCurve L)
      (e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point), height_one_spectrum_weierstrass_data p v P u W' e' ρ := by
  have hpp : p.Prime := Fact.out
  obtain ⟨P, h_matrix_identity⟩ := height_one_spectrum_lifting (L := L) v
  have add_order_eq_n := ramification_index_formula_valuation_height_bounds_5 v P h_matrix_identity
  have hmem : ∀ n : ℕ, (n : 𝓞 L) ∈ P.asIdeal → (n : 𝓞 F) ∈ v.asIdeal := by
    intro n hn
    rw [← h_matrix_identity, Ideal.mem_comap, map_natCast]
    exact hn
  have hpP : (p : 𝓞 L) ∈ P.asIdeal := by
    have h : (p : 𝓞 F) ∈ P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) := h_matrix_identity ▸ h_selector_def
    rwa [Ideal.mem_comap, map_natCast] at h
  have hcard : (0 : ℤ) < Nat.card (decomposition_group_at_height_one F P) := by
    have h1 := (valuation_at_prime_bounded P hpp hpP).1
    rw [← map_natCast (algebraMap F L), add_order_eq_n] at h1
    rcases Nat.eq_zero_or_pos (Nat.card (decomposition_group_at_height_one F P)) with h | h
    · rw [h] at h1
      simp at h1
    · exact_mod_cast h
  have complex_sign_to_zmod2 : ∀ r : F, P.valuation L (algebraMap F L r) ≤ 1 ↔ v.valuation F r ≤ 1 := by
    intro r
    rw [valuation_le_one_iff_nonneg_val_valuation_height_bounds_5, valuation_le_one_iff_nonneg_val_valuation_height_bounds_5, add_order_eq_n,
      mul_nonneg_iff_of_pos_left hcard]
  have hunit : ∀ n : ℕ, n.Prime → n < p → P.valuation L (n : L) = 1 := by
    intro n hn hnp
    refine valuation_of_p_and_1728_at_special_place P fun h => ?_
    exact coprime_nat_not_in_ideal_valuation_height_bounds_5 v.asIdeal v.isPrime.ne_top
      ((Nat.coprime_primes hn hpp).2 (by omega)) h_selector_def (hmem n h)
  have h2 : P.valuation L (2 : L) = 1 := by
    simpa using hunit 2 Nat.prime_two (by omega)
  have h3 : P.valuation L (3 : L) = 1 := by
    simpa using hunit 3 Nat.prime_three (by omega)
  have reduction_coordinate_height_dichotomy : valuation_log_at P (6 : L) = 0 := by
    have h : P.valuation L (6 : L) = 1 := by
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, h2, h3, one_mul]
    simp [valuation_log_at, h]
  have h_s_lt_j_plus_l : j_invariant_variant (W.baseChange L) = algebraMap F L (j_invariant_variant W) := by
    simp [j_invariant_variant, baseChange, map_c₄, map_Δ]
  have h_aeval_equality : (W.baseChange L).Δ = algebraMap F L W.Δ := by
    simp [baseChange, map_Δ]
  have h_disc_ne_zero_2 : (W.baseChange L).Δ ≠ 0 := by
    rw [h_aeval_equality]
    exact (map_ne_zero _).2 hΔ
  have h_mem_p : P.valuation L (j_invariant_variant (W.baseChange L)) ≤ 1 := by
    rw [h_s_lt_j_plus_l, complex_sign_to_zmod2]
    exact hj
  obtain ⟨W', φ, cone_satisfaction, hx, hiso⟩ := minimal_weierstrass_model_existence (P.valuation L) (W.baseChange L)
    h_disc_ne_zero_2 u (hu.trans h_aeval_equality.symm) h_mem_p h2 h3
  let e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point := φ.symm.toAddMonoidHom.comp eL
  have coroot_commutes_with_other_e : Function.Injective e' := φ.symm.injective.comp he
  have hg : ∀ c, zmod_pair_selector p c ≠ 0 := by
    intro c h
    cases c with
    | none =>
      have h1 := congrFun h 1
      simp [zmod_pair_selector] at h1
    | some t =>
      have h0 := congrFun h 0
      simp [zmod_pair_selector] at h0
  have horder : ∀ {A : Type} [AddCommGroup A] (f : (Fin 2 → ZMod p) →+ A),
      Function.Injective f → ∀ a, a ≠ 0 → addOrderOf (f a) = p := by
    intro A _ f hf a ha
    apply addOrderOf_eq_prime
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul,
        map_zero]
    · exact fun h => ha (hf (h.trans (map_zero f).symm))
  have h_ratio_in_oval : ∀ c, algebraMap F L (ρ c) = division_polynomial_product W' p (e' (zmod_pair_selector p c)) := by
    intro c
    rw [hρ c, ← hiso p (e' (zmod_pair_selector p c)) hpp (by omega) (horder e' coroot_commutes_with_other_e _ (hg c))]
    simp [e']
  refine ⟨P, W', e', ?_⟩
  refine
    { lower_bound_on_M := hp
      good := cone_satisfaction
      injective := coroot_commutes_with_other_e
      local_height_multiplicativity_under_base_change := add_order_eq_n
      ratio := h_ratio_in_oval
      deficiency_sum := hsum
      root_multiplicity_le_degree_frobenius_polynomial_weights := ?_
      valuation_lt_one_pos := ?_
      scalar := ?_
      card_le := card_bound_stabilizer_intersection P u (by norm_num) ⟨W.Δ, hu⟩ }
  · intro c
    have hloc := ((global_torsion_height_bound_proof L (W.baseChange L) p (eL (zmod_pair_selector p c)) h_disc_ne_zero_2 hpp (by omega)
      (horder eL he _ (hg c))).2 P).1 ((valuation_le_one_iff_nonneg_val_valuation_height_bounds_5 P _).1 h_mem_p)
    rw [reduction_coordinate_height_dichotomy, mul_zero, ← hρ c, add_order_eq_n] at hloc
    by_contra kernel_nonzero
    have hpos := mul_pos hcard (not_le.1 kernel_nonzero)
    omega
  · have h1 := (valuation_at_prime_bounded v hpp h_selector_def).1
    omega
  · intro σ _ h_sigma_property
    obtain ⟨c, hc0, hc⟩ := hs σ
    refine ⟨c, hc0, fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha
      simp [e']
    have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
    have hT : eL a ≠ 0 := fun h => ha (he (h.trans (map_zero eL).symm))
    have hT' : eL (c • a) ≠ 0 := fun h => hca (he (h.trans (map_zero eL).symm))
    have h_x_decomposition : σ ((eL a).xRep 0) = (eL (c • a)).xRep 0 := by
      rw [← hc a]
      generalize eL a = T
      cases T with
      | zero => exact map_one σ
      | some x y h => rfl
    change σ ((φ.symm (eL a)).xRep 0) = (φ.symm (eL (c • a))).xRep 0
    rw [hx _ hT, hx _ hT', map_div₀, map_add, map_mul, map_mul, map_pow, h_sigma_property, h_x_decomposition]
    simp only [baseChange, map_b₂, AlgEquiv.commutes]
    rw [map_ofNat σ 36, map_ofNat σ 3]

end valuation_height_bounds_4
