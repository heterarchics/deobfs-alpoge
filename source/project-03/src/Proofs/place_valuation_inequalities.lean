module
public import Proofs.galois_height_averaging

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain

namespace height_one_place_valuation

section ramification_filtration
variable {L : Type} [Field L] [NumberField L]

theorem valuation_of_nat_coe_le_one (w : well_typed_assignment L) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem valuation_nat_lt_one_iff_ideal (w : well_typed_assignment L) (n : ℕ) : w.valuation L (n : L) < 1 ↔ (n : 𝓞 L) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := L) (n : 𝓞 L)

theorem coprime_nat_not_in_ideal_valuations_and_archimedean_inequalities {w : well_typed_assignment L} {q m : ℕ} (hw : Over w q) (hm : Nat.Coprime q m) : (m : 𝓞 L) ∉ w.asIdeal := by
  intro h
  have hb := Nat.gcd_eq_gcd_ab q m
  rw [hm.gcd_eq_one] at hb
  have h1 : (1 : 𝓞 L) = (q : 𝓞 L) * ((q.gcdA m : ℤ) : 𝓞 L) + (m : 𝓞 L) * ((q.gcdB m : ℤ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hb
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw.2) (w.asIdeal.mul_mem_right _ h)))

theorem exists_place_over_prime {q : ℕ} (hq : q.Prime) : ∃ w : well_typed_assignment L, Over w q := by
  have hP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) (Ideal.span {(q : ℤ)}) ⊥
    (by
      intro x hx
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := by exact_mod_cast (FaithfulSMul.algebraMap_injective ℤ (𝓞 L)) (by simpa using hx)
      simp [this])
  have hmem : (q : 𝓞 L) ∈ Q := by
    have : (q : ℤ) ∈ Ideal.under ℤ Q := hQP ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨⟨Q, hQ, ?_⟩, hq, hmem⟩
  intro h
  rw [h, Ideal.mem_bot] at hmem
  exact hq.ne_zero (by exact_mod_cast hmem)

theorem valuation_of_over_prime_positive {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) : 0 < valuation_log_val w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := (valuation_nat_lt_one_iff_ideal w q).2 hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  simp only [valuation_log_val]
  linarith

theorem valuation_eq_one_implies_int_val_zero {w : well_typed_assignment L} {y : L} (h : w.valuation L y = 1) : valuation_log_val w y = 0 := by
  simp [valuation_log_val, h]

theorem valuation_le_one_implies_int_val_nonneg {w : well_typed_assignment L} {y : L} (h : w.valuation L y ≤ 1) : 0 ≤ valuation_log_val w y := by
  by_cases h0 : w.valuation L y = 0
  · simp [valuation_log_val, h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [valuation_log_val]
  linarith

theorem int_val_neg_implies_val_gt_one {w : well_typed_assignment L} {y : L} (h : valuation_log_val w y < 0) : 1 < w.valuation L y := by
  by_contra h'
  exact absurd (valuation_le_one_implies_int_val_nonneg (not_lt.1 h')) (not_le.2 h)

theorem q_int_val_nonneg {w : well_typed_assignment L} {q : ℕ} {y : L} (hw : Over w q) (h : w.valuation L y ≤ 1) : 0 ≤ normalized_valuation_ratio_core_diophantine_approximation w q y :=
  div_nonneg (by exact_mod_cast valuation_le_one_implies_int_val_nonneg h) (by exact_mod_cast (valuation_of_over_prime_positive hw).le)

theorem q_int_val_ne_zero_implies_val_ne_one {w : well_typed_assignment L} {q : ℕ} {y : L} (h : normalized_valuation_ratio_core_diophantine_approximation w q y ≠ 0) : w.valuation L y ≠ 1 := by
  intro h1
  simp [normalized_valuation_ratio_core_diophantine_approximation, valuation_eq_one_implies_int_val_zero h1] at h

theorem no_strictly_smaller_bounded_val {a b : WithZero (Multiplicative ℤ)} (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) (hab : a < b) : False := by
  have corollary_Q : b ≠ 0 := ne_bot_of_gt hab
  have nonvanishing_log_representation : b.log ≤ 0 := by
    rw [← WithZero.exp_log corollary_Q, ← WithZero.exp_zero, WithZero.exp_le_exp] at hb
    exact hb
  have ha : a ≤ WithZero.exp (b.log - 1) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    rw [← WithZero.exp_log ha0, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha0, ← WithZero.exp_log corollary_Q, WithZero.exp_lt_exp] at hab
    omega
  have hn := (h (1 - b.log).toNat).1 (by
    convert ha using 2
    omega)
  rw [← WithZero.exp_log corollary_Q, WithZero.exp_le_exp] at hn
  simp only [WithZero.log_exp] at hn
  omega

variable (g : L ≃ₐ[ℚ] L)

def place_map_galois (w : well_typed_assignment L) : well_typed_assignment L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv : 𝓞 L →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w

theorem int_valuation_map_galois (w : well_typed_assignment L) (r : 𝓞 L) :
    (place_map_galois g w).intValuation r = w.intValuation (RingOfIntegers.mapRingEquiv g.toRingEquiv r) := by
  set e := RingOfIntegers.mapRingEquiv g.toRingEquiv
  have key : ∀ n : ℕ, r ∈ (place_map_galois g w).asIdeal ^ n ↔ e r ∈ w.asIdeal ^ n := by
    intro n
    have h1 : (place_map_galois g w).asIdeal = Ideal.map e.symm w.asIdeal := by
      rw [← Ideal.comap_symm, RingEquiv.symm_symm]
      rfl
    rw [h1, ← Ideal.map_pow, ← Ideal.comap_symm, RingEquiv.symm_symm, Ideal.mem_comap]
  have h : ∀ n : ℕ, (place_map_galois g w).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem, key]
  rcases lt_trichotomy ((place_map_galois g w).intValuation r) (w.intValuation (e r)) with hl | hl | hl
  · exact (no_strictly_smaller_bounded_val (w.intValuation_le_one _) h hl).elim
  · exact hl
  · exact (no_strictly_smaller_bounded_val ((place_map_galois g w).intValuation_le_one _) (fun n => (h n).symm) hl).elim

theorem valuation_map_galois (w : well_typed_assignment L) (y : L) : (place_map_galois g w).valuation L y = w.valuation L (g y) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have hg : ∀ r : 𝓞 L, g (algebraMap (𝓞 L) L r) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv g.toRingEquiv r) :=
    fun r => by
      change g.toRingEquiv (r : L) = _
      exact (RingOfIntegers.mapRingEquiv_apply _ r).symm
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, int_valuation_map_galois, int_valuation_map_galois]

theorem valuation_map_commute (w : well_typed_assignment L) (y : L) : valuation_log_val (place_map_galois g w) y = valuation_log_val w (g y) := by
  simp [valuation_log_val, valuation_map_galois]

theorem scaled_valuation_map_commute (w : well_typed_assignment L) (q : ℕ) (y : L) : normalized_valuation_ratio_core_diophantine_approximation (place_map_galois g w) q y = normalized_valuation_ratio_core_diophantine_approximation w q (g y) := by
  simp [normalized_valuation_ratio_core_diophantine_approximation, valuation_map_commute]

theorem over_preserved_under_automorphism_valuations_and_archimedean_inequalities {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) : Over (place_map_galois g w) q := by
  refine ⟨hw.1, ?_⟩
  rw [← valuation_nat_lt_one_iff_ideal, valuation_map_galois, map_natCast]
  exact (valuation_nat_lt_one_iff_ideal w q).2 hw.2

section equiv_structure
variable {F : Type} [Field F] [NumberField F]

theorem exists_chart_structure (τ : F →ₐ[ℚ] L) {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) :
    ∃ P : well_typed_assignment F, ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1 := by
  set f := RingOfIntegers.mapRingHom τ.toRingHom
  have hf : ∀ r : 𝓞 F, τ (algebraMap (𝓞 F) F r) = algebraMap (𝓞 L) L (f r) := fun r => by
    change τ.toRingHom (r : F) = _
    exact (RingOfIntegers.mapRingHom_apply _ r).symm
  have kernel_nonzero : w.asIdeal.comap f ≠ ⊥ := by
    intro h
    have hq : (q : 𝓞 F) ∈ w.asIdeal.comap f := by
      rw [Ideal.mem_comap, map_natCast]
      exact hw.2
    rw [h, Ideal.mem_bot] at hq
    exact hw.1.ne_zero (by exact_mod_cast hq)
  let P : well_typed_assignment F := ⟨w.asIdeal.comap f, Ideal.comap_isPrime f w.asIdeal, kernel_nonzero⟩
  have aux : ∀ y : F, P.valuation F y ≤ 1 → (P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) := by
    intro y hy
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (K := F) y hy
    have hd : P.valuation F (algebraMap (𝓞 F) F d) = 1 := (P.valuation_eq_one_iff_notMem).2 d.2
    have hd' : w.valuation L (algebraMap (𝓞 L) L (f d)) = 1 := (w.valuation_eq_one_iff_notMem).2 d.2
    have h1 : P.valuation F y = P.valuation F (algebraMap (𝓞 F) F n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h2 : w.valuation L (τ y) = w.valuation L (algebraMap (𝓞 L) L (f n)) := by
      rw [← hf, ← hnd, map_mul, map_mul, hf, hd', mul_one]
    rw [h1, h2, P.valuation_lt_one_iff_mem, w.valuation_lt_one_iff_mem]
    rfl
  refine ⟨P, fun y => ?_⟩
  by_cases hy : P.valuation F y ≤ 1
  · exact aux y hy
  have hlt : 1 < P.valuation F y := not_le.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hlt
  have hi : P.valuation F y⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hlt)).2 hlt
  have hw' := (aux y⁻¹ hi.le).1 hi
  rw [map_inv₀, map_inv₀] at hw'
  have hτ : τ y ≠ 0 := (map_ne_zero_iff τ τ.toRingHom.injective).2 hy0
  have hgt := (inv_lt_one₀ ((Valuation.pos_iff _).2 hτ)).1 hw'
  exact iff_of_false (not_lt.2 hlt.le) (not_lt.2 hgt.le)

theorem unit_valuation_iff_exponent_zero {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {y : K}
    (hy : y ≠ 0) : v y = 1 ↔ ¬ v y < 1 ∧ ¬ v y⁻¹ < 1 := by
  have hpos : 0 < v y := (Valuation.pos_iff v).2 hy
  rw [map_inv₀, inv_lt_one₀ hpos]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem valuation_eq_one_preserved_by_embedding {P : well_typed_assignment F} {w : well_typed_assignment L} {τ : F →ₐ[ℚ] L}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) {y : F} (hy : y ≠ 0) :
    P.valuation F y = 1 ↔ w.valuation L (τ y) = 1 := by
  rw [unit_valuation_iff_exponent_zero _ hy, unit_valuation_iff_exponent_zero _ ((map_ne_zero_iff τ τ.toRingHom.injective).2 hy), hP, hP,
    map_inv₀]

theorem finrank_bounded_by_galois_group_order [IsGalois ℚ L] (τ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤ Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := τ.toLinearMap) τ.toRingHom.injective

def galois_action_on_embedding_indices {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) where
  toFun i := σ.symm ((γ : L →ₐ[ℚ] L).comp (σ i))
  invFun i := σ.symm ((γ.symm : L →ₐ[ℚ] L).comp (σ i))
  left_inv i := by
    apply σ.injective
    ext y
    simp
  right_inv i := by
    apply σ.injective
    ext y
    simp

theorem galois_action_on_embedding_eval {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    γ (σ i y) = σ (galois_action_on_embedding_indices σ γ i) y := by
  simp [galois_action_on_embedding_indices]

end equiv_structure

theorem root_of_unity_has_trivial_valuation {w : well_typed_assignment L} {u : L} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) : w.valuation L u = 1 := by
  have h := congrArg (w.valuation L) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_left hN).1 h

theorem automorphism_fixes_root_of_unity_coprime {w : well_typed_assignment L} {q N : ℕ} {γ : L ≃ₐ[ℚ] L} {ζ : L} (hw : Over w q) (hγ : galois_ramification_condition w γ)
    (hN : Nat.Coprime q N) (valuation_bound_submodule_2 : N ≠ 0) (hζ : ζ ^ N = 1) : γ ζ = ζ := by
  have zeta_nonneg : ζ ≠ 0 := by
    rintro rfl
    simp [valuation_bound_submodule_2] at hζ
  by_contra kernel_nonzero
  set δ := γ ζ / ζ with hδ
  have h_delta_bound_7 : δ ^ N = 1 := by
    rw [hδ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hδ1 : δ ≠ 1 := fun h => kernel_nonzero ((div_eq_one_iff_eq zeta_nonneg).1 h)
  have h_valuation_lt_one : w.valuation L (1 - δ) < 1 := by
    have h : 1 - δ = -(γ ζ - ζ) / ζ := by
      rw [hδ]
      field_simp
      ring
    rw [h, map_div₀, Valuation.map_neg, root_of_unity_has_trivial_valuation valuation_bound_submodule_2 hζ, div_one]
    exact hγ ζ (root_of_unity_has_trivial_valuation valuation_bound_submodule_2 hζ).le
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - δ ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hδ1, h_delta_bound_7]
    simp
  have hlt : w.valuation L (N : L) < 1 := by
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_neg_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun i _ => ?_)) h_valuation_lt_one
    rw [root_of_unity_has_trivial_valuation valuation_bound_submodule_2 (u := δ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, h_delta_bound_7, one_pow])]
  exact coprime_nat_not_in_ideal_valuations_and_archimedean_inequalities hw hN ((valuation_nat_lt_one_iff_ideal w N).1 hlt)

def adic_base (w : well_typed_assignment L) (q : ℕ) : NNReal := ⟨Real.exp (1 / valuation_log_val w (q : L)), (Real.exp_pos _).le⟩

theorem adic_base_gt_one_valuations_and_archimedean_inequalities {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) : 1 < adic_base w q := by
  rw [← NNReal.coe_lt_coe]
  show (1 : ℝ) < Real.exp (1 / valuation_log_val w (q : L))
  exact lt_of_eq_of_lt Real.exp_zero.symm (Real.exp_lt_exp.2 (div_pos one_pos (by exact_mod_cast valuation_of_over_prime_positive hw)))

theorem adic_log_equals_scaled_valuation {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    -Real.log (w.adicAbv (adic_base_gt_one_valuations_and_archimedean_inequalities hw) y) = normalized_valuation_ratio_core_diophantine_approximation w q y := by
  have boolean_component_weight : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show -Real.log ((WithZeroMulInt.toNNReal (ne_zero_of_lt (adic_base_gt_one_valuations_and_archimedean_inequalities hw)) (w.valuation L y) : NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight, NNReal.coe_zpow]
  have h1 : (WithZero.unzero boolean_component_weight).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero boolean_component_weight]
    rfl
  rw [h1, Real.log_zpow, show ((adic_base w q : NNReal) : ℝ) = Real.exp (1 / valuation_log_val w (q : L)) from rfl, Real.log_exp]
  simp only [normalized_valuation_ratio_core_diophantine_approximation, valuation_log_val]
  push_cast
  ring

theorem valuation_inequality_max_plus_complement {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) (z : L) :
    max (normalized_valuation_ratio_core_diophantine_approximation w q z) 0 + normalized_valuation_ratio_core_diophantine_approximation w q (1 - z) ≤ truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) z := by
  unfold truncated_valuation_sum
  rcases le_or_gt 0 (normalized_valuation_ratio_core_diophantine_approximation w q z) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -normalized_valuation_ratio_core_diophantine_approximation w q z ≤ 0)]
    linarith [le_max_left (normalized_valuation_ratio_core_diophantine_approximation w q (1 - z)) 0]
  have add_order_eq_n : valuation_log_val w z < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 hc) (by exact_mod_cast (valuation_of_over_prime_positive hw).le)))
  have h1 : w.valuation L (1 - z) = w.valuation L z :=
    Valuation.map_sub_eq_of_lt_right (w.valuation L) (by rw [map_one]; exact int_val_neg_implies_val_gt_one add_order_eq_n)
  have h2 : normalized_valuation_ratio_core_diophantine_approximation w q (1 - z) = normalized_valuation_ratio_core_diophantine_approximation w q z := by simp [normalized_valuation_ratio_core_diophantine_approximation, valuation_log_val, h1]
  rw [h2, max_eq_right h.le, max_eq_left (by linarith : 0 ≤ -normalized_valuation_ratio_core_diophantine_approximation w q z)]
  linarith

theorem archimedean_inequality_log_norm (φ : L →+* ℂ) (z : L) :
    max (-Real.log ‖φ z‖) 0 + -Real.log ‖φ (1 - z)‖ - Real.log 2 ≤ truncated_valuation_sum (fun y => -Real.log ‖φ y‖) z := by
  unfold truncated_valuation_sum
  have hab : ‖φ z‖ ≤ 1 + ‖φ (1 - z)‖ := by
    have := norm_sub_le (1 : ℂ) (φ (1 - z))
    simpa [map_sub] using this
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : max (Real.log ‖φ z‖) 0 ≤ max (Real.log ‖φ (1 - z)‖) 0 + Real.log 2 := by
    rcases le_or_gt ‖φ z‖ 1 with ha | ha
    · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha)]
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    rw [max_eq_left (Real.log_nonneg ha.le)]
    rcases le_or_gt ‖φ (1 - z)‖ 1 with hb | hb
    · have : Real.log ‖φ z‖ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    · have : Real.log ‖φ z‖ ≤ Real.log (2 * ‖φ (1 - z)‖) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [le_max_left (Real.log ‖φ (1 - z)‖) 0]
  have e1 : max (-Real.log ‖φ (1 - z)‖) 0 = max (Real.log ‖φ (1 - z)‖) 0 - Real.log ‖φ (1 - z)‖ := by
    rcases le_total (Real.log ‖φ (1 - z)‖) 0 with hc | hc
    · rw [max_eq_left (by linarith), max_eq_right hc]
      ring
    · rw [max_eq_right (by linarith), max_eq_left hc]
      ring
  rw [e1, neg_neg]
  linarith

def bad_primes_of_element (y : L) : Set Nat.Primes := {q | ∃ w : well_typed_assignment L, Over w q ∧ w.valuation L y ≠ 1}

theorem bad_primes_finite {y : L} (hy : y ≠ 0) : (bad_primes_of_element y).Finite := by
  have hsub : bad_primes_of_element y ⊆ ⋃ w ∈ HeightOneSpectrum.Support (𝓞 L) y ∪ HeightOneSpectrum.Support (𝓞 L) y⁻¹,
      {q : Nat.Primes | Over w q} := by
    rintro q ⟨w, hw, boolean_component_weight⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    refine ⟨w, ?_, hw⟩
    rcases lt_or_gt_of_ne boolean_component_weight with h | h
    · right
      show 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
    · exact Or.inl h
  refine Set.Finite.subset (Set.Finite.biUnion ((HeightOneSpectrum.Support.finite _ y).union
    (HeightOneSpectrum.Support.finite _ y⁻¹)) fun w _ => Set.Subsingleton.finite ?_) hsub
  intro q hq q' hq'
  by_contra kernel_nonzero
  have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => kernel_nonzero (Subtype.ext h)
  exact coprime_nat_not_in_ideal_valuations_and_archimedean_inequalities hq hc hq'.2

theorem local_weight_zero_outside_bad_primes {y : L} {w : well_typed_assignment L} {q : Nat.Primes} (hw : Over w q) (hq : q ∉ bad_primes_of_element y) :
    normalized_valuation_ratio_core_diophantine_approximation w q y = 0 := by
  by_contra h
  exact hq ⟨w, hw, q_int_val_ne_zero_implies_val_ne_one h⟩

def correction_factor (w : well_typed_assignment L) (y : L) (e : ℕ) : ℝ :=
  if w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 then 1 - 1 / (e : ℝ) else 1

theorem correction_factor_nonneg (w : well_typed_assignment L) (y : L) (e : ℕ) : 0 ≤ correction_factor w y e := by
  unfold correction_factor
  split_ifs
  · have : 1 / (e : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
    linarith
  · norm_num

theorem height_sum_bounded_by_one {d s : ℕ} (ζ : L) (x : Fin d → L) (w : well_typed_assignment L) (H : Fin s → branch_data d) :
    valuation_indicator_algebraic_height_bounds_5 ζ x w H ≤ 1 := by
  unfold valuation_indicator_algebraic_height_bounds_5
  split_ifs <;> norm_num

omit [NumberField L] in
theorem nonvanishing_implies_component_nonzero {d s : ℕ} {ζ : L} {x : Fin d → L} {full_step_window_sub : Fin d → Fin s → L} {H : Fin s → branch_data d}
    (left_kernel_of_one_minus_eps : det_ratio_def ζ x full_step_window_sub H ≠ 0) (a : Fin s) : (H a).pair_def ζ x ≠ 0 := by
  intro h
  apply left_kernel_of_one_minus_eps
  unfold det_ratio_def
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h]

end ramification_filtration

theorem main_inequality_galois (h_mem_t_4 : galois_automorphism_fixed_point_existence) (hFI : subalgebra_extension_existence.galois_invariant_element_is_integer) (hIP : automorphism_power_fixes_valuation_elements_algebraic_height_bounds_5_2) (h_le_smul_symm : height_bound_with_permutation)
    (h_local_bound_2 : absolute_value_height_bound_algebraic_height_bounds_5_2) {L F : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (full_step_window_sub : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hgen : good_hypothesis ζ (fun i => σ i x₀) full_step_window_sub) (det_bound_divisibility : (Matrix.of fun a => full_step_window_sub (A a)).det ≠ 0)
    (d_hyp : d ≤ Nat.card (L ≃ₐ[ℚ] L)) {W : well_typed_assignment L} {q : ℕ} (hW : Over W q) (P : Fin d → well_typed_assignment F)
    (hP : ∀ i y, (P i).valuation F y < 1 ↔ W.valuation L (σ i y) < 1) :
    ∃ H : Fin s → branch_data d, (det_ratio_def ζ (fun i => σ i x₀) full_step_window_sub H ≠ 0 ∧ (∀ a, (H a).branch_shift_constraint) ∧
      (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, maximal_galois_element W γ ∧ linear_map_compatibility_group_action_lifting ζ (fun i => σ i x₀) γ π ∧ ∀ a, (H a).perm = π)) ∧
      ∑ a, (truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation W q) (σ (A a) x₀) - correction_factor W (σ (A a) x₀) (valuation_log_val (P (A a)) (q : F)).toNat) -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + normalized_valuation_ratio_core_diophantine_approximation W q (d.factorial : L)) + 1 else 0) -
        normalized_valuation_ratio_core_diophantine_approximation W q (Matrix.of fun a => full_step_window_sub (A a)).det ≤
      -normalized_valuation_ratio_core_diophantine_approximation W q (det_ratio_def ζ (fun i => σ i x₀) full_step_window_sub H) - valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) W H := by
  by_cases hq : q ≤ Nat.card (L ≃ₐ[ℚ] L)
  · obtain ⟨H, hH, left_kernel_of_one_minus_eps, hineq⟩ := h_local_bound_2 L ζ (fun i => σ i x₀) full_step_window_sub A (W.adicAbv (adic_base_gt_one_valuations_and_archimedean_inequalities hW)) hgen.ne det_bound_divisibility
    refine ⟨H, ⟨left_kernel_of_one_minus_eps, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd h (not_lt.2 hq)⟩, ?_⟩
    simp only [hq, ↓reduceIte]
    have h_aeval_eq_submodule : ∑ a, truncated_valuation_sum (fun y => -Real.log (W.adicAbv (adic_base_gt_one_valuations_and_archimedean_inequalities hW) y)) (σ (A a) x₀) =
        ∑ a, truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation W q) (σ (A a) x₀) := Finset.sum_congr rfl fun a _ => by
      unfold truncated_valuation_sum
      dsimp only
      rw [adic_log_equals_scaled_valuation hW (hgen.ne _).1, adic_log_equals_scaled_valuation hW (sub_ne_zero.2 (hgen.ne _).2.symm)]
    have hfac : Real.log (W.adicAbv (adic_base_gt_one_valuations_and_archimedean_inequalities hW) ((d.factorial : ℕ) : L)) = -normalized_valuation_ratio_core_diophantine_approximation W q (d.factorial : L) := by
      rw [← adic_log_equals_scaled_valuation hW (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
      ring
    have hD : -Real.log (W.adicAbv (adic_base_gt_one_valuations_and_archimedean_inequalities hW) (Matrix.of fun a => full_step_window_sub (A a)).det) =
        normalized_valuation_ratio_core_diophantine_approximation W q (Matrix.of fun a => full_step_window_sub (A a)).det := adic_log_equals_scaled_valuation hW det_bound_divisibility
    have hJ' : Real.log (W.adicAbv (adic_base_gt_one_valuations_and_archimedean_inequalities hW) (det_ratio_def ζ (fun i => σ i x₀) full_step_window_sub H)) =
        -normalized_valuation_ratio_core_diophantine_approximation W q (det_ratio_def ζ (fun i => σ i x₀) full_step_window_sub H) := by
      rw [← adic_log_equals_scaled_valuation hW left_kernel_of_one_minus_eps]
      ring
    rw [h_aeval_eq_submodule, hfac, hD, hJ'] at hineq
    have hr : ∑ a, (truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation W q) (σ (A a) x₀) - correction_factor W (σ (A a) x₀) (valuation_log_val (P (A a)) (q : F)).toNat) ≤
        ∑ a, truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation W q) (σ (A a) x₀) :=
      Finset.sum_le_sum fun a _ => by linarith [correction_factor_nonneg W (σ (A a) x₀) (valuation_log_val (P (A a)) (q : F)).toNat]
    linarith [height_sum_bounded_by_one ζ (fun i => σ i x₀) W H]
  · have h_g_bound : Nat.card (L ≃ₐ[ℚ] L) < q := not_le.1 hq
    obtain ⟨γ, hγ⟩ := h_mem_t_4 L W q hW h_g_bound
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hW.1).2 fun h => by
        have := (Nat.Prime.dvd_factorial hW.1).1 h
        omega
    have h_cont_aut_extension : linear_map_compatibility_group_action_lifting ζ (fun i => σ i x₀) γ (galois_action_on_embedding_indices σ γ) :=
      ⟨automorphism_fixes_root_of_unity_coprime hW hγ.1 hcop d.factorial_ne_zero hgen.prim.pow_eq_one, fun i => galois_action_on_embedding_eval σ γ i x₀⟩
    have h_pow_bound_4 : ∀ i, Over (P i) q := fun i => ⟨hW.1, (valuation_nat_lt_one_iff_ideal (P i) q).1 ((hP i q).2 (by
      rw [map_natCast]
      exact (valuation_nat_lt_one_iff_ideal W q).2 hW.2))⟩
    have he : ∀ i, 0 < (valuation_log_val (P i) (q : F)).toNat ∧ (γ ^ (valuation_log_val (P i) (q : F)).toNat) (σ i x₀) = σ i x₀ := fun i =>
      ⟨by have := valuation_of_over_prime_positive (h_pow_bound_4 i); omega, hIP L F (σ i) W (P i) q γ hW hγ (hP i) x₀⟩
    obtain ⟨H, hH, left_kernel_of_one_minus_eps, hineq⟩ := h_le_smul_symm hFI L ζ (fun i => σ i x₀) full_step_window_sub A W q γ (galois_action_on_embedding_indices σ γ)
      (fun i => (valuation_log_val (P i) (q : F)).toNat) hgen hW (lt_of_le_of_lt d_hyp h_g_bound) hγ h_cont_aut_extension he det_bound_divisibility
    refine ⟨H, ⟨left_kernel_of_one_minus_eps, fun a => (hH a).2, fun h => absurd h hq, fun _ => ⟨γ, galois_action_on_embedding_indices σ γ, hγ, h_cont_aut_extension, fun a => (hH a).1⟩⟩, ?_⟩
    simp only [hq, ↓reduceIte, correction_factor]
    linarith

theorem archimedean_inequality (h_local_bound_2 : absolute_value_height_bound_algebraic_height_bounds_5_2) {L : Type} [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L)
    (full_step_window_sub : Fin d → Fin s → L) (A : Fin s → Fin d) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (det_bound_divisibility : (Matrix.of fun a => full_step_window_sub (A a)).det ≠ 0) (φ : L →+* ℂ) :
    ∃ H : Fin s → branch_data d, (det_ratio_def ζ x full_step_window_sub H ≠ 0 ∧ ∀ a, (H a).perm = 1 ∧ (H a).branch_shift_constraint) ∧
      ∑ a, truncated_valuation_sum (fun y => -Real.log ‖φ y‖) (x (A a)) - s * (Real.log 2 - Real.log (d.factorial : ℝ)) +
        Real.log ‖φ (Matrix.of fun a => full_step_window_sub (A a)).det‖ ≤ Real.log ‖φ (det_ratio_def ζ x full_step_window_sub H)‖ := by
  obtain ⟨H, hH, left_kernel_of_one_minus_eps, hineq⟩ := h_local_bound_2 L ζ x full_step_window_sub A (NumberField.place φ) hx det_bound_divisibility
  refine ⟨H, ⟨left_kernel_of_one_minus_eps, hH⟩, ?_⟩
  simp only [NumberField.place_apply, map_natCast, Complex.norm_natCast] at hineq
  linarith

end height_one_place_valuation
end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
