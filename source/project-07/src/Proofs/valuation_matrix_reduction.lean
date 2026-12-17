module
public import Proofs.heegner_point_valuation
public import Proofs.weber_function_lattice
public import Proofs.sl2z_valuation_bounds
public import Proofs.sl2_integrality_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



open Classical in
private lemma affine_point_map_x_coordinate_valuation_height_bounds_5 {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

private lemma valuation_power_relation_valuation_height_bounds_5 {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 M)}
    (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ y : L, w'.valuation M (algebraMap L M y) = w.valuation L y ^ n := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot,
    fun y => (HeightOneSpectrum.valuation_liesOver M w w' y).symm⟩

private lemma valuation_triangle_lt_one_valuation_height_bounds_5_3 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma valuation_pow_diff_lt_one_valuation_height_bounds_5 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b : M}
    (ha : v a ≤ 1) (hab : v (a - b) < 1) (n : ℕ) : v (a ^ n - b ^ n) < 1 := by
  have hb : v b ≤ 1 := by
    rw [show b = a - (a - b) by ring]
    exact (v.map_sub a (a - b)).trans (max_le ha hab.le)
  rw [← (Commute.all a b).geom_sum₂_mul, map_mul, mul_comm]
  refine mul_lt_one_of_lt_of_le hab ?_
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

private lemma nonsingular_matrix_mulvec_nonzero {p : ℕ} [Fact p.Prime] {B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) : B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact boolean_component_weight ((smul_eq_zero.1 this).resolve_left hB)

private lemma neg_matrix_fixed_point {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : perm_preserves_agreement_sets X τ τ) :
    perm_preserves_agreement_sets (-X) τ τ := by
  refine ⟨by simpa [Matrix.det_neg] using h.1, ?_⟩
  simp only [Matrix.neg_apply, Int.cast_neg]
  linear_combination -h.2

private lemma adjugate_preserves_relation_valuation_height_bounds_5 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : perm_preserves_agreement_sets X τ τ) :
    perm_preserves_agreement_sets X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma zero_implies_valuation_one {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {x : F} (hx : x ≠ 0) (h : valuation_log_at v x = 0) : v.valuation F x = 1 := by
  have kernel_nonzero : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold valuation_log_at at h
  rw [← WithZero.exp_log kernel_nonzero, neg_eq_zero.1 h, WithZero.exp_zero]

private lemma valuation_close_elements_equal_one {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ)))
    {a b : M} (ha : v a = 1) (hab : v (a - b) < 1) : v b = 1 := by
  rw [show b = a - (a - b) by ring, Valuation.map_sub_eq_of_lt_left v (by rw [ha]; exact hab), ha]

open Classical in
private theorem matrix_lifting_modular (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective e)
    (l : ℕ) (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : fixed_point_mod_prime_ideal l w σ) (h_matrix : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_sum_log_nonneg : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_matrix.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_tau_pos : perm_preserves_agreement_sets A τ₀ τ₀)
    (X : (Fin 2 → ZMod p) → M)
    (m_x_v_formula : ∀ v, v ≠ 0 → ιM (X v) = power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p v τ₀)
    (hXY : ∀ v, v ≠ 0 → w'.valuation M (algebraMap L M (weber_function_value 0 p W (e v)) - X v) < 1)
    (hint : ∀ v, v ≠ 0 → w'.valuation M (X v) ≤ 1)
    (hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w'.valuation M (X a - X b) = 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ perm_preserves_agreement_sets A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_matrix := by
  classical
  set Y : (Fin 2 → ZMod p) → L := fun v => weber_function_value 0 p W (e v) with hY
  set v' := w'.valuation M
  obtain ⟨n, hn, complex_sign_to_zmod2⟩ := valuation_power_relation_valuation_height_bounds_5 hw'
  have valuation_lt_one : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have h_extra_37 : ∀ v, σ (Y v) = Y (h_matrix.mulVec v) := by
    intro v
    simp only [hY, ← h_sum_log_nonneg v, weber_function_value, affine_point_map_x_coordinate_valuation_height_bounds_5, map_mul, map_div₀, map_add, map_natCast,
      map_ofNat, AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]
  have kernel_nonzero : ∀ v, v ≠ 0 → h_matrix.mulVec v ≠ 0 := by
    intro v boolean_component_weight h
    have h1 := h_sum_log_nonneg v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[K] L))
      (by rw [h1, map_zero])
    exact boolean_component_weight (he (by rw [h2, map_zero]))
  have h_coeff_product : ∀ v, v ≠ 0 → v' (X (h_matrix.mulVec v) - X v ^ l) < 1 := by
    intro v boolean_component_weight
    have h_ratios : v' (algebraMap L M (Y v)) ≤ 1 := by
      rw [show algebraMap L M (Y v) = (algebraMap L M (Y v) - X v) + X v by ring]
      exact (v'.map_add _ _).trans (max_le (hXY v boolean_component_weight).le (hint v boolean_component_weight))
    have hL : w.valuation L (Y (h_matrix.mulVec v) - Y v ^ l) < 1 := by
      rw [← h_extra_37 v]
      refine hσ _ ?_
      have h0 := h_ratios
      rw [complex_sign_to_zmod2, pow_le_one_iff hn] at h0
      exact h0
    have hM : v' (algebraMap L M (Y (h_matrix.mulVec v)) - algebraMap L M (Y v) ^ l) < 1 := by
      rw [← map_pow, ← map_sub, complex_sign_to_zmod2, pow_lt_one_iff hn]
      exact hL
    have h1 : v' (X (h_matrix.mulVec v) - algebraMap L M (Y (h_matrix.mulVec v))) < 1 := by
      rw [Valuation.map_sub_swap]
      exact hXY _ (kernel_nonzero v boolean_component_weight)
    exact valuation_triangle_lt_one_valuation_height_bounds_5_3 v' (valuation_triangle_lt_one_valuation_height_bounds_5_3 v' h1 hM)
      (valuation_pow_diff_lt_one_valuation_height_bounds_5 v' h_ratios (hXY v boolean_component_weight) l)
  have valuation_separation : ∀ a b, a ≠ 0 → b ≠ 0 → v' (X a - X b) < 1 → a = b ∨ a = -b := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    exact absurd (hsep a b ha hb hcon.1 hcon.2) hab.ne
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have log_nonneg_5 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact ring_equiv_mul_div_identity ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have c_pow_le_det : B.det = l := by
    rw [hB, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
      ← RingHom.map_det, hA]
    simp
  have h_b_stable : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v boolean_component_weight =>
    nonsingular_matrix_mulvec_nonzero (c_pow_le_det ▸ log_nonneg_5) boolean_component_weight
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have matrix_two_by_two : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      (-Z).map ((↑) : ℤ → ZMod p) = -Z.map ((↑) : ℤ → ZMod p) := fun Z =>
    (Int.castRingHom (ZMod p)).mapMatrix.map_neg Z
  rcases heegner_point_valuation_dichotomy hT ιM p l hl h_norm_bound_5 ring_equiv_mul_div_identity w' valuation_lt_one τ₀ A hA h_tau_pos 0 X m_x_v_formula with h1 | h2
  ·
    have existence_special_eigenvector : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        h_matrix.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hc : v' (X (h_matrix.mulVec a) - X (B.mulVec a)) < 1 := by
        have h3 := h1 a ha
        rw [Valuation.map_sub_swap] at h3
        exact valuation_triangle_lt_one_valuation_height_bounds_5_3 v' (h_coeff_product a ha) h3
      rcases valuation_separation _ _ (kernel_nonzero a ha) (h_b_stable a ha) hc with h | h
      · exact ⟨1, by simp, by simp [h]⟩
      · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ h_matrix B hp hμ existence_special_eigenvector
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A, hA, h_tau_pos, by rw [hMU, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at hMU
      refine ⟨-A, by simp [Matrix.det_neg, hA], neg_matrix_fixed_point h_tau_pos, ?_⟩
      rw [matrix_two_by_two, hMU, neg_one_mul]
  ·
    have existence_special_eigenvector : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (h_matrix * B).mulVec a = U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero log_nonneg_5 ha
      have hc : v' (X (h_matrix.mulVec (B.mulVec a)) - X ((l : ZMod p) • a)) < 1 :=
        valuation_triangle_lt_one_valuation_height_bounds_5_3 v' (h_coeff_product _ (h_b_stable a ha)) (h2 a ha)
      rw [← Matrix.mulVec_mulVec]
      rcases valuation_separation _ _ (kernel_nonzero _ (h_b_stable a ha)) hla hc with h | h
      · exact ⟨1, by simp, by rw [h, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
      · exact ⟨-1, by simp, by
          rw [h, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ (h_matrix * B) _ hp hμ existence_special_eigenvector
    have left_cancellation_x : h_matrix = U * B.adjugate := by
      have h3 : (l : ZMod p) • h_matrix = (l : ZMod p) • (U * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) hMU
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, c_pow_le_det, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ log_nonneg_5 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, show ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
        Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z from fun _ => rfl,
        RingHom.map_adjugate]
      rfl
    have h_adj_det : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A.adjugate, h_adj_det, adjugate_preserves_relation_valuation_height_bounds_5 h_tau_pos, by rw [hadj, left_cancellation_x, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at left_cancellation_x
      refine ⟨-A.adjugate, by simp [Matrix.det_neg, h_adj_det], neg_matrix_fixed_point (adjugate_preserves_relation_valuation_height_bounds_5 h_tau_pos), ?_⟩
      rw [matrix_two_by_two, hadj, left_cancellation_x, neg_one_mul]

open Classical in
theorem matrix_lifting_galois_weierstrass (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, period_pair_matches_invariants (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (incl_mem : ιM.comp (algebraMap L M) = ι) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (hj : j_invariant_variant W ≠ 0 ∧ j_invariant_variant W ≠ 1728 ∧ valuation_log_at q (j_invariant_variant W) = 0 ∧ valuation_log_at q (j_invariant_variant W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : fixed_point_mod_prime_ideal l w σ) (h_matrix : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_sum_log_nonneg : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_matrix.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_tau_pos : perm_preserves_agreement_sets A τ₀ τ₀) (j₀ : M)
    (sieve_bound : ιM j₀ = modular_j_invariant_ratio τ₀) (h_approx_bound_6 : w'.valuation M (algebraMap L M (algebraMap K L (j_invariant_variant W)) - j₀) < 1)
    (h_indexed_bound : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ₀ ∧
      w'.valuation M (algebraMap L M (weber_function_value k p W (e v)) - x) < 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ perm_preserves_agreement_sets A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_matrix := by
  have h_nonneg : 7 ≤ p := by omega
  set X : (Fin 2 → ZMod p) → M := fun v =>
    if h : v = 0 then 0 else Classical.choose (h_indexed_bound 0 v h) with hX
  have m_x_v_formula : ∀ v, v ≠ 0 → ιM (X v) = power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p v τ₀ := fun v boolean_component_weight => by
    simp only [hX, boolean_component_weight, dite_false]
    exact (Classical.choose_spec (h_indexed_bound 0 v boolean_component_weight)).1
  have hXY : ∀ v, v ≠ 0 →
      w'.valuation M (algebraMap L M (weber_function_value 0 p W (e v)) - X v) < 1 := fun v boolean_component_weight => by
    simp only [hX, boolean_component_weight, dite_false]
    exact (Classical.choose_spec (h_indexed_bound 0 v boolean_component_weight)).2
  obtain ⟨n₁, hn₁, hval₁⟩ := valuation_power_relation_valuation_height_bounds_5 hw
  obtain ⟨n₂, hn₂, hval₂⟩ := valuation_power_relation_valuation_height_bounds_5 hw'
  have hunit : ∀ x : K, x ≠ 0 → valuation_log_at q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := fun x hx h => by
    rw [hval₂, hval₁, zero_implies_valuation_one hx h, one_pow, one_pow]
  have h_val_j0_eq_one : w'.valuation M j₀ = 1 :=
    valuation_close_elements_equal_one _ (hunit _ hj.1 hj.2.2.1) h_approx_bound_6
  have h_val_1728 : w'.valuation M (j₀ - 1728) = 1 := by
    refine valuation_close_elements_equal_one _ (hunit _ (sub_ne_zero.2 hj.2.1) hj.2.2.2) ?_
    simpa [map_sub, map_ofNat, sub_sub_sub_cancel_right] using h_approx_bound_6
  have valuation_lt_one : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 ring_equiv_mul_div_identity)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have reduction_coordinate_height_dichotomy := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals first | omega | norm_num at hl
  have h_not_in_ideal : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
    intro reduction_coordinate_height_dichotomy
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 M) h
    push_cast at h' reduction_coordinate_height_dichotomy
    have h1 : (1 : 𝓞 M) ∈ w'.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ valuation_lt_one) (Ideal.mul_mem_right _ _ reduction_coordinate_height_dichotomy)
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  exact matrix_lifting_modular hT p h_nonneg W e he.1 l hl h_norm_bound_5 ring_equiv_mul_div_identity ιM q hq w hw w' hw' σ hσ h_matrix h_sum_log_nonneg
    τ₀ A hA h_tau_pos X m_x_v_formula hXY
    (fun v boolean_component_weight => height_one_valuation_bound_valuation_height_bounds_5 hT ιM p w' hl τ₀ A hA h_tau_pos 0 v boolean_component_weight (X v) (m_x_v_formula v boolean_component_weight))
    (fun a b ha hb hab hab' =>
      valuation_of_difference_of_j_invariants hT ιM p h_nonneg w' h_not_in_ideal τ₀ j₀ sieve_bound h_val_j0_eq_one h_val_1728 X m_x_v_formula a b ha hb hab hab')

end valuation_height_bounds_4
