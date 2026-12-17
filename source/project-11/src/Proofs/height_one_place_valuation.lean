import Proofs.galois_height_valuation_bound

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.valuation_transfer_main
open NumberField IsDedekindDomain

namespace height_one_place_valuation

section valuation_transfer_main
variable {L : Type} [Field L] [NumberField L]

theorem valuation_of_natural_number_le_one_height_one_place_valuation (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (n : ℕ) : w.valuation L (n : L) ≤
    1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem valuation_lt_one_iff_in_ideal_height_one_place_valuation (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (n : ℕ) : w.valuation L (n : L) <
    1 ↔
    (n : 𝓞 L) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := L) (n : 𝓞 L)

theorem coprime_natural_not_in_ideal {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q m : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) (hm :
    Nat.Coprime q m) :
    (m : 𝓞 L) ∉ w.asIdeal := by
  intro h
  have hb := Nat.gcd_eq_gcd_ab q m
  rw [hm.gcd_eq_one] at hb
  have h1 : (1 : 𝓞 L) = (q : 𝓞 L) * ((q.gcdA m : ℤ) : 𝓞 L) + (m : 𝓞 L) *
      ((q.gcdB m : ℤ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hb
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw.2) (w.asIdeal.mul_mem_right _ h)))

theorem transcendental_element_gives_place {q : ℕ} (hq : q.Prime) : ∃ w : number_field_height_closure.height_one_spectrum_number_field_height_closure L, number_field_height_closure.prime_in_valuation_ideal w
    q := by
  have hP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
      (Ideal.span {(q : ℤ)}) ⊥
    (by
      intro x hx
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := by exact_mod_cast (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))
                           (by simpa using hx)
      simp [this])
  have hmem : (q : 𝓞 L) ∈ Q := by
    have : (q : ℤ) ∈ Ideal.under ℤ Q := hQP ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨⟨Q, hQ, ?_⟩, hq, hmem⟩
  intro h
  rw [h, Ideal.mem_bot] at hmem
  exact hq.ne_zero (by exact_mod_cast hmem)

theorem int_valuation_of_residue_char_positive {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) : 0 <
    number_field_height_closure.height_one_valuation_log w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := (valuation_lt_one_iff_in_ideal_height_one_place_valuation w q).2 hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  simp only [number_field_height_closure.height_one_valuation_log]
  linarith

theorem unit_valuation_implies_zero_int_valuation {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {y : L} (h : w.valuation L y = 1) :
    number_field_height_closure.height_one_valuation_log w y = 0 := by
  simp [number_field_height_closure.height_one_valuation_log, h]

theorem nonneg_int_valuation_when_val_le_one {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {y : L} (h : w.valuation L y ≤ 1) : 0 ≤
    number_field_height_closure.height_one_valuation_log w y := by
  by_cases h0 : w.valuation L y = 0
  · simp [number_field_height_closure.height_one_valuation_log, h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [number_field_height_closure.height_one_valuation_log]
  linarith

theorem neg_int_valuation_implies_val_gt_one {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {y : L} (h : number_field_height_closure.height_one_valuation_log w y < 0) :
    1 < w.valuation L y := by
  by_contra h'
  exact absurd (nonneg_int_valuation_when_val_le_one (not_lt.1 h')) (not_le.2 h)

theorem nonneg_q_valuation_when_val_le_one {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} {y : L} (hw : number_field_height_closure.prime_in_valuation_ideal w q) (h :
    w.valuation L y ≤ 1) : 0 ≤
    number_field_height_closure.valuation_ratio w q y :=
  div_nonneg (by exact_mod_cast nonneg_int_valuation_when_val_le_one h) (by exact_mod_cast (int_valuation_of_residue_char_positive hw).le)

theorem nonzero_q_valuation_implies_val_ne_one {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} {y : L} (h :
    number_field_height_closure.valuation_ratio w q y ≠ 0) :
    w.valuation L y ≠ 1 := by
  intro h1
  simp [number_field_height_closure.valuation_ratio, unit_valuation_implies_zero_int_valuation h1] at h

theorem no_gap_in_with_zero_exp {a b : WithZero (Multiplicative ℤ)} (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) (hab : a < b) :
        False := by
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

def height_one_place_comap (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) : number_field_height_closure.height_one_spectrum_number_field_height_closure L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv : 𝓞 L →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w

theorem comap_int_valuation_eq (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (r : 𝓞 L) :
    (height_one_place_comap g w).intValuation r = w.intValuation
        (RingOfIntegers.mapRingEquiv g.toRingEquiv r) := by
  set e := RingOfIntegers.mapRingEquiv g.toRingEquiv
  have key : ∀ n : ℕ, r ∈ (height_one_place_comap g w).asIdeal ^ n ↔ e r ∈ w.asIdeal ^ n := by
    intro n
    have h1 : (height_one_place_comap g w).asIdeal = Ideal.map e.symm w.asIdeal := by
      rw [← Ideal.comap_symm, RingEquiv.symm_symm]
      rfl
    rw [h1, ← Ideal.map_pow, ← Ideal.comap_symm, RingEquiv.symm_symm, Ideal.mem_comap]
  have h : ∀ n : ℕ, (height_one_place_comap g w).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, key]
  rcases lt_trichotomy ((height_one_place_comap g w).intValuation r) (w.intValuation (e r)) with hl | hl | hl
  · exact (no_gap_in_with_zero_exp (w.intValuation_le_one _) h hl).elim
  · exact hl
  · exact (no_gap_in_with_zero_exp ((height_one_place_comap g w).intValuation_le_one _) (fun n => (h n).symm) hl).elim

theorem comap_valuation_eq (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (y : L) : (height_one_place_comap g w).valuation L y =
    w.valuation L (g y) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have hg : ∀ r : 𝓞 L, g (algebraMap (𝓞 L) L r) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv g.toRingEquiv r) :=
    fun r => by
      change g.toRingEquiv (r : L) = _
      exact (RingOfIntegers.mapRingEquiv_apply _ r).symm
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, comap_int_valuation_eq, comap_int_valuation_eq]

theorem valuation_of_composed_galois_eq_valuation_of_galois_action (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (y : L) : number_field_height_closure.height_one_valuation_log (height_one_place_comap g w) y
    = number_field_height_closure.height_one_valuation_log w (g y) := by
  simp [number_field_height_closure.height_one_valuation_log, comap_valuation_eq]

theorem adic_abv_of_composed_galois_eq_adic_abv_of_galois_action (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (q : ℕ) (y : L) : number_field_height_closure.valuation_ratio
    (height_one_place_comap g w) q y = number_field_height_closure.valuation_ratio w q (g y) := by
  simp [number_field_height_closure.valuation_ratio, valuation_of_composed_galois_eq_valuation_of_galois_action]

theorem adic_abv_condition_preserved_under_galois_twist {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) :
    number_field_height_closure.prime_in_valuation_ideal (height_one_place_comap g w) q := by
  refine ⟨hw.1, ?_⟩
  rw [← valuation_lt_one_iff_in_ideal_height_one_place_valuation, comap_valuation_eq, map_natCast]
  exact (valuation_lt_one_iff_in_ideal_height_one_place_valuation w q).2 hw.2

section equiv_structure
variable {F : Type} [Field F] [NumberField F]

theorem exists_chart_structure (τ : F →ₐ[ℚ] L) {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal
    w q) :
    ∃ P : number_field_height_closure.height_one_spectrum_number_field_height_closure F, ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1 := by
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
  let P : number_field_height_closure.height_one_spectrum_number_field_height_closure F := ⟨w.asIdeal.comap f, Ideal.comap_isPrime f w.asIdeal, kernel_nonzero⟩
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

theorem valuation_eq_one_iff_unit_in_int_valuation {K : Type} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : K}
    (hy : y ≠ 0) : v y = 1 ↔ ¬ v y < 1 ∧ ¬ v y⁻¹ < 1 := by
  have hpos : 0 < v y := (Valuation.pos_iff v).2 hy
  rw [map_inv₀, inv_lt_one₀ hpos]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem valuation_eq_one_preserved_under_embedding {P : number_field_height_closure.height_one_spectrum_number_field_height_closure F} {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {τ
    : F →ₐ[ℚ] L}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) {y : F} (hy : y ≠ 0) :
    P.valuation F y = 1 ↔ w.valuation L (τ y) = 1 := by
  rw [valuation_eq_one_iff_unit_in_int_valuation _ hy, valuation_eq_one_iff_unit_in_int_valuation _
    ((map_ne_zero_iff τ τ.toRingHom.injective).2 hy), hP, hP, map_inv₀]

theorem finrank_le_galois_group_card [IsGalois ℚ L] (τ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤
    Nat.card (L ≃ₐ[ℚ] L) := by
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

theorem valuation_of_root_of_unity_is_one_height_one_place_valuation {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {u : L} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) :
    w.valuation L u = 1 := by
  have h := congrArg (w.valuation L) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_left hN).1 h

theorem galois_fixes_root_of_unity_coprime_to_q {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q N : ℕ} {γ : L ≃ₐ[ℚ] L} {ζ : L} (hw :
    number_field_height_closure.prime_in_valuation_ideal w q) (hγ : number_field_height_closure.isometry_condition_number_field_height_closure w γ)
    (hN : Nat.Coprime q N) (valuation_bound_submodule_2 : N ≠ 0) (hζ : ζ ^ N = 1) : γ ζ = ζ := by
  have zeta_nonneg : ζ ≠ 0 := by
    rintro rfl
    simp [valuation_bound_submodule_2] at hζ
  by_contra kernel_nonzero
  set δ := γ ζ / ζ with hδ
  have h_delta_bound_5 : δ ^ N = 1 := by
    rw [hδ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hδ1 : δ ≠ 1 := fun h => kernel_nonzero ((div_eq_one_iff_eq zeta_nonneg).1 h)
  have h_valuation_lt_one : w.valuation L (1 - δ) < 1 := by
    have h : 1 - δ = -(γ ζ - ζ) / ζ := by
      rw [hδ]
      field_simp
      ring
    rw [h, map_div₀, Valuation.map_neg, valuation_of_root_of_unity_is_one_height_one_place_valuation valuation_bound_submodule_2 hζ, div_one]
    exact hγ ζ (valuation_of_root_of_unity_is_one_height_one_place_valuation valuation_bound_submodule_2 hζ).le
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - δ ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hδ1, h_delta_bound_5]
    simp
  have hlt : w.valuation L (N : L) < 1 := by
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_neg_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun i _ => ?_)) h_valuation_lt_one
    rw [valuation_of_root_of_unity_is_one_height_one_place_valuation valuation_bound_submodule_2 (u := δ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, h_delta_bound_5, one_pow])]
  exact coprime_natural_not_in_ideal hw hN ((valuation_lt_one_iff_in_ideal_height_one_place_valuation w N).1 hlt)

def adic_exp_param (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (q : ℕ) : NNReal := ⟨Real.exp (1 / number_field_height_closure.height_one_valuation_log w
    (q : L)), (Real.exp_pos _).le⟩

theorem adic_exp_param_gt_one {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) : 1 <
    adic_exp_param w q := by
  rw [← NNReal.coe_lt_coe]
  show (1 : ℝ) < Real.exp (1 / number_field_height_closure.height_one_valuation_log w (q : L))
  exact lt_of_eq_of_lt Real.exp_zero.symm
      (Real.exp_lt_exp.2 (div_pos one_pos (by exact_mod_cast int_valuation_of_residue_char_positive hw)))

theorem neg_log_adic_abv_eq_adic_val {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) {y : L}
    (hy : y ≠ 0) :
    -Real.log (w.adicAbv (adic_exp_param_gt_one hw) y) = number_field_height_closure.valuation_ratio w q y := by
  have boolean_component_weight : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show -Real.log ((WithZeroMulInt.toNNReal (ne_zero_of_lt (adic_exp_param_gt_one hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight, NNReal.coe_zpow]
  have h1 : (WithZero.unzero boolean_component_weight).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero boolean_component_weight]
    rfl
  rw [h1, Real.log_zpow, show ((adic_exp_param w q : NNReal) : ℝ) = Real.exp (1 / number_field_height_closure.height_one_valuation_log w (q
      : L)) from rfl,
      Real.log_exp]
  simp only [number_field_height_closure.valuation_ratio, number_field_height_closure.height_one_valuation_log]
  push_cast
  ring

theorem adic_val_subadditivity_inequality {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) (z : L) :
    max (number_field_height_closure.valuation_ratio w q z) 0 + number_field_height_closure.valuation_ratio w q (1 - z) ≤
        number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio w q) z := by
  unfold number_field_height_closure.truncated_valuation_sum
  rcases le_or_gt 0 (number_field_height_closure.valuation_ratio w q z) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -number_field_height_closure.valuation_ratio w q z ≤ 0)]
    linarith [le_max_left (number_field_height_closure.valuation_ratio w q (1 - z)) 0]
  have add_order_eq_n : number_field_height_closure.height_one_valuation_log w z < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 hc)
        (by exact_mod_cast (int_valuation_of_residue_char_positive hw).le)))
  have h1 : w.valuation L (1 - z) = w.valuation L z :=
    Valuation.map_sub_eq_of_lt_right (w.valuation L) (by rw [map_one]; exact neg_int_valuation_implies_val_gt_one add_order_eq_n)
  have h2 : number_field_height_closure.valuation_ratio w q (1 - z) = number_field_height_closure.valuation_ratio w q z :=
      by simp [number_field_height_closure.valuation_ratio, number_field_height_closure.height_one_valuation_log, h1]
  rw [h2, max_eq_right h.le, max_eq_left (by linarith : 0 ≤ -number_field_height_closure.valuation_ratio w q z)]
  linarith

theorem archimedean_subadditivity_inequality (φ : L →+* ℂ) (z : L) :
    max (-Real.log ‖φ z‖) 0 + -Real.log ‖φ (1 - z)‖ - Real.log 2 ≤
        number_field_height_closure.truncated_valuation_sum (fun y => -Real.log ‖φ y‖) z := by
  unfold number_field_height_closure.truncated_valuation_sum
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
    · have : Real.log ‖φ z‖ ≤ Real.log (2 * ‖φ (1 - z)‖) :=
          Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [le_max_left (Real.log ‖φ (1 - z)‖) 0]
  have e1 : max (-Real.log ‖φ (1 - z)‖) 0 =
      max (Real.log ‖φ (1 - z)‖) 0 - Real.log ‖φ (1 - z)‖ := by
    rcases le_total (Real.log ‖φ (1 - z)‖) 0 with hc | hc
    · rw [max_eq_left (by linarith), max_eq_right hc]
      ring
    · rw [max_eq_right (by linarith), max_eq_left hc]
      ring
  rw [e1, neg_neg]
  linarith

def primes_with_nonunit_valuation (y : L) : Set Nat.Primes := {q | ∃ w : number_field_height_closure.height_one_spectrum_number_field_height_closure L, number_field_height_closure.prime_in_valuation_ideal w q
    ∧ w.valuation L y ≠ 1}

theorem primes_with_nonunit_valuation_finite {y : L} (hy : y ≠ 0) : (primes_with_nonunit_valuation y).Finite := by
  have hsub : primes_with_nonunit_valuation y ⊆ ⋃ w ∈ HeightOneSpectrum.Support (𝓞 L) y ∪ HeightOneSpectrum.Support
      (𝓞 L) y⁻¹, {q : Nat.Primes | number_field_height_closure.prime_in_valuation_ideal w q} := by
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
  exact coprime_natural_not_in_ideal hq hc hq'.2

theorem valuation_vanishes_outside_support {y : L} {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : Nat.Primes} (hw :
    number_field_height_closure.prime_in_valuation_ideal w q)
    (hq : q ∉ primes_with_nonunit_valuation y) :
    number_field_height_closure.valuation_ratio w q y = 0 := by
  by_contra h
  exact hq ⟨w, hw, nonzero_q_valuation_implies_val_ne_one h⟩

def valuation_correction_factor_height_one_place_valuation (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (y : L) (e : ℕ) : ℝ :=
  if w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 then 1 - 1 / (e : ℝ) else 1

theorem valuation_correction_factor_nonneg_height_one_place_valuation (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (y : L) (e : ℕ) : 0 ≤ valuation_correction_factor_height_one_place_valuation w y e := by
  unfold valuation_correction_factor_height_one_place_valuation
  split_ifs
  · have : 1 / (e : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
    linarith
  · norm_num

theorem auxiliary_sum_bounded_by_one {d s : ℕ} (ζ : L) (x : Fin d → L) (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (H : Fin s
    → number_field_height_closure.branch_data d) :
    number_field_height_closure.valuation_indicator_number_field_height_closure ζ x w H ≤ 1 := by
  unfold number_field_height_closure.valuation_indicator_number_field_height_closure
  split_ifs <;> norm_num

omit [NumberField L] in
theorem nonzero_determinant_implies_nonzero_perm {d s : ℕ} {ζ : L} {x : Fin d → L} {full_step_window_sub : Fin d → Fin s → L}
    {H : Fin s → number_field_height_closure.branch_data d}
    (left_kernel_of_one_minus_eps : number_field_height_closure.jacobian_matrix_outside_set ζ x full_step_window_sub H ≠ 0) (a : Fin s) : (H a).sieve_main_bound ζ x ≠ 0 := by
  intro h
  apply left_kernel_of_one_minus_eps
  unfold number_field_height_closure.jacobian_matrix_outside_set
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h]

end valuation_transfer_main

theorem main_valuation_inequality_height_one_place_valuation (h_mem_t_2 : number_field_height_closure.galois_valuation_existence) (hFI : valuation_ratio_properties.integral_element_on_fixed_subfield)
    (hIP : number_field_height_closure.field_embedding_valuation_transfer) (h_le_smul_symm : number_field_height_closure.height_bound_with_valuation_correction)
    (h_local_bound : number_field_height_closure.absolute_value_height_bound_number_field_height_closure) {L F : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (full_step_window_sub : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hgen : number_field_height_closure.good_hypothesis ζ (fun i => σ i x₀) full_step_window_sub) (det_bound_divisibility : (Matrix.of fun a => full_step_window_sub (A a)).det ≠ 0)
    (d_hyp : d ≤ Nat.card (L ≃ₐ[ℚ] L)) {W : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hW : number_field_height_closure.prime_in_valuation_ideal
        W q) (P : Fin d → number_field_height_closure.height_one_spectrum_number_field_height_closure F)
    (hP : ∀ i y, (P i).valuation F y < 1 ↔ W.valuation L (σ i y) < 1) :
    ∃ H : Fin s → number_field_height_closure.branch_data d, (number_field_height_closure.jacobian_matrix_outside_set ζ
        (fun i => σ i x₀) full_step_window_sub H ≠ 0 ∧ (∀ a, (H a).bounded_error_term) ∧
      (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, number_field_height_closure.is_generator_of_galois_group W γ ∧ number_field_height_closure.galois_compatibility_condition_number_field_height_closure ζ
          (fun i => σ i x₀) γ π ∧ ∀ a,
      (H a).perm = π)) ∧ ∑ a, (number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio W q) (σ (A a) x₀) -
          valuation_correction_factor_height_one_place_valuation W (σ (A a) x₀)
          (number_field_height_closure.height_one_valuation_log (P (A a)) (q : F)).toNat) -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + number_field_height_closure.valuation_ratio W q
            (d.factorial : L)) + 1 else 0) -
        number_field_height_closure.valuation_ratio W q (Matrix.of fun a => full_step_window_sub (A a)).det ≤
      -number_field_height_closure.valuation_ratio W q (number_field_height_closure.jacobian_matrix_outside_set ζ
          (fun i => σ i x₀) full_step_window_sub H) - number_field_height_closure.valuation_indicator_number_field_height_closure ζ (fun i => σ i x₀) W H := by
  by_cases hq : q ≤ Nat.card (L ≃ₐ[ℚ] L)
  · obtain ⟨H, hH, left_kernel_of_one_minus_eps, hineq⟩ := h_local_bound L ζ (fun i => σ i x₀) full_step_window_sub A
        (W.adicAbv (adic_exp_param_gt_one hW)) hgen.ne det_bound_divisibility
    refine ⟨H, ⟨left_kernel_of_one_minus_eps, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd h (not_lt.2 hq)⟩, ?_⟩
    simp only [hq, ↓reduceIte]
    have h_aeval_eq_submodule : ∑ a, number_field_height_closure.truncated_valuation_sum
        (fun y => -Real.log (W.adicAbv (adic_exp_param_gt_one hW) y)) (σ (A a) x₀) =
        ∑ a, number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio W q) (σ (A a) x₀) := Finset.sum_congr
            rfl fun a _ => by
      unfold number_field_height_closure.truncated_valuation_sum
      dsimp only
      rw [neg_log_adic_abv_eq_adic_val hW (hgen.ne _).1, neg_log_adic_abv_eq_adic_val hW (sub_ne_zero.2 (hgen.ne _).2.symm)]
    have hfac : Real.log (W.adicAbv (adic_exp_param_gt_one hW) ((d.factorial : ℕ) : L)) =
        -number_field_height_closure.valuation_ratio W q (d.factorial : L) := by
      rw [← neg_log_adic_abv_eq_adic_val hW (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
      ring
    have hD : -Real.log (W.adicAbv (adic_exp_param_gt_one hW) (Matrix.of fun a => full_step_window_sub (A a)).det) =
        number_field_height_closure.valuation_ratio W q (Matrix.of fun a => full_step_window_sub (A a)).det := neg_log_adic_abv_eq_adic_val hW det_bound_divisibility
    have hJ' : Real.log (W.adicAbv (adic_exp_param_gt_one hW) (number_field_height_closure.jacobian_matrix_outside_set ζ
        (fun i => σ i x₀) full_step_window_sub H)) =
        -number_field_height_closure.valuation_ratio W q (number_field_height_closure.jacobian_matrix_outside_set ζ (fun i => σ i x₀) full_step_window_sub H) := by
      rw [← neg_log_adic_abv_eq_adic_val hW left_kernel_of_one_minus_eps]
      ring
    rw [h_aeval_eq_submodule, hfac, hD, hJ'] at hineq
    have hr : ∑ a, (number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio W q) (σ (A a) x₀) - valuation_correction_factor_height_one_place_valuation W (σ
        (A a) x₀)
        (number_field_height_closure.height_one_valuation_log (P (A a)) (q : F)).toNat) ≤ ∑ a, number_field_height_closure.truncated_valuation_sum
            (number_field_height_closure.valuation_ratio W q) (σ (A a) x₀) :=
      Finset.sum_le_sum fun a _ => by linarith [valuation_correction_factor_nonneg_height_one_place_valuation W (σ (A a) x₀)
                                        (number_field_height_closure.height_one_valuation_log (P (A a)) (q : F)).toNat]
    linarith [auxiliary_sum_bounded_by_one ζ (fun i => σ i x₀) W H]
  · have h_g_bound : Nat.card (L ≃ₐ[ℚ] L) < q := not_le.1 hq
    obtain ⟨γ, hγ⟩ := h_mem_t_2 L W q hW h_g_bound
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hW.1).2 fun h => by
        have := (Nat.Prime.dvd_factorial hW.1).1 h
        omega
    have h_cont_aut_extension : number_field_height_closure.galois_compatibility_condition_number_field_height_closure ζ (fun i => σ i x₀) γ (galois_action_on_embedding_indices σ γ) :=
      ⟨galois_fixes_root_of_unity_coprime_to_q hW hγ.1 hcop d.factorial_ne_zero hgen.prim.pow_eq_one, fun i =>
          galois_action_on_embedding_eval σ γ i x₀⟩
    have h_pow_bound_3 : ∀ i, number_field_height_closure.prime_in_valuation_ideal (P i) q := fun i =>
        ⟨hW.1, (valuation_lt_one_iff_in_ideal_height_one_place_valuation (P i) q).1 ((hP i q).2 (by
      rw [map_natCast]
      exact (valuation_lt_one_iff_in_ideal_height_one_place_valuation W q).2 hW.2))⟩
    have he : ∀ i, 0 < (number_field_height_closure.height_one_valuation_log (P i) (q : F)).toNat ∧ (γ ^ (number_field_height_closure.height_one_valuation_log (P i)
        (q : F)).toNat) (σ i x₀) =
        σ i x₀ := fun i =>
      ⟨by have := int_valuation_of_residue_char_positive (h_pow_bound_3 i); omega, hIP L F (σ i) W (P i) q γ hW hγ (hP i) x₀⟩
    obtain ⟨H, hH, left_kernel_of_one_minus_eps, hineq⟩ := h_le_smul_symm hFI L ζ (fun i => σ i x₀) full_step_window_sub A W q γ (galois_action_on_embedding_indices σ γ)
      (fun i => (number_field_height_closure.height_one_valuation_log (P i) (q : F)).toNat) hgen hW
          (lt_of_le_of_lt d_hyp h_g_bound) hγ h_cont_aut_extension he det_bound_divisibility
    refine ⟨H, ⟨left_kernel_of_one_minus_eps, fun a => (hH a).2, fun h => absurd h hq, fun _ =>
        ⟨γ, galois_action_on_embedding_indices σ γ, hγ, h_cont_aut_extension, fun a => (hH a).1⟩⟩, ?_⟩
    simp only [hq, ↓reduceIte, valuation_correction_factor_height_one_place_valuation]
    linarith

theorem archimedean_log_inequality (h_local_bound : number_field_height_closure.absolute_value_height_bound_number_field_height_closure) {L : Type} [Field L] [NumberField L] {d s : ℕ} (ζ :
    L)
    (x : Fin d → L)
    (full_step_window_sub : Fin d → Fin s → L) (A : Fin s → Fin d) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (det_bound_divisibility : (Matrix.of fun a => full_step_window_sub (A a)).det ≠ 0) (φ : L →+* ℂ) :
    ∃ H : Fin s → number_field_height_closure.branch_data d, (number_field_height_closure.jacobian_matrix_outside_set ζ x full_step_window_sub H ≠ 0 ∧ ∀ a, (H a).perm = 1 ∧ (H
        a).bounded_error_term) ∧
      ∑ a, number_field_height_closure.truncated_valuation_sum (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
        (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => full_step_window_sub (A a)).det‖ ≤
            Real.log ‖φ (number_field_height_closure.jacobian_matrix_outside_set ζ x full_step_window_sub H)‖ := by
  obtain ⟨H, hH, left_kernel_of_one_minus_eps, hineq⟩ := h_local_bound L ζ x full_step_window_sub A (NumberField.place φ) hx det_bound_divisibility
  refine ⟨H, ⟨left_kernel_of_one_minus_eps, hH⟩, ?_⟩
  simp only [NumberField.place_apply, map_natCast, Complex.norm_natCast] at hineq
  linarith

end height_one_place_valuation
end multivariate_polynomial_homogeneous.witt_vector_height_assembly.valuation_transfer_main
