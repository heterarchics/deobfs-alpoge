module
public import Proofs.modular_form_height_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

section l_function_analytic

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem valuation_additive_on_product_modular_forms_eisenstein_galois {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency w (x * y) = local_deficiency w x + local_deficiency w y := by
  simp only [local_deficiency, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem valuation_pow_modular_forms_eisenstein_galois_2 (x : L) (n : ℕ) : local_deficiency w (x ^ n) = n * local_deficiency w x := by
  simp only [local_deficiency, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem valuation_div_modular_forms_eisenstein_galois_2 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency w (x / y) = local_deficiency w x - local_deficiency w y := by
  simp only [local_deficiency, map_div₀]
  rw [WithZero.log_div ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem valuation_log_zero_modular_forms_eisenstein_galois : local_deficiency w (0 : L) = 0 := by
  simp [local_deficiency]

private theorem order_nat_cast_nonneg (n : ℕ) : 0 ≤ local_deficiency w (n : L) := by
  have h1 : w.valuation L (n : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (n : 𝓞 L)
    simpa using this
  unfold local_deficiency
  by_cases h0 : w.valuation L (n : L) = 0
  · simp [h0]
  · have := (WithZero.log_le_iff_le_exp h0 (a := (0 : ℤ))).mpr (by simpa using h1)
    omega

private theorem valuation_log_bound_modular_forms_eisenstein_galois {y C D : L} (hy : y ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3) :
    -local_deficiency w y ≤ 3 * max (-local_deficiency w C) (-local_deficiency w D) := by
  have hy' := (Valuation.ne_zero_iff (w.valuation L)).mpr hy
  have hC' := (Valuation.ne_zero_iff (w.valuation L)).mpr hC
  have hD' := (Valuation.ne_zero_iff (w.valuation L)).mpr hD
  have hmono : Monotone (WithZero.exp : ℤ → WithZero (Multiplicative ℤ)) := fun a b hab => WithZero.exp_le_exp.mpr hab
  simp only [local_deficiency, neg_neg]
  rw [WithZero.log_le_iff_le_exp hy', show (3 : ℤ) * max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) = (3 : ℕ) • max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) by simp, WithZero.exp_nsmul, hmono.map_max,
    WithZero.exp_log hC', WithZero.exp_log hD']
  exact h

end l_function_analytic

section Transport

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem adic_to_valuation_bound (hb : (1 : NNReal) < 2) {y C D : L}
    (h : w.adicAbv hb y ≤ max (w.adicAbv hb C) (w.adicAbv hb D) ^ 3) :
    w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3 := by
  have hm := WithZeroMulInt.toNNReal_strictMono hb
  rw [← hm.le_iff_le, map_pow, hm.monotone.map_max]
  have h' : ((w.adicAbvDef hb y : NNReal) : ℝ) ≤
      ((max (w.adicAbvDef hb C) (w.adicAbvDef hb D) ^ 3 : NNReal) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h'

private theorem nonarchimedean_pullback (ι : L →+* ℂ) (A : AbsoluteValue L ℝ) (hA : IsNonarchimedean A) :
    ∃ v : AbsoluteValue ι.fieldRange ℝ, IsNonarchimedean v ∧
      ∀ t, v (ι.rangeRestrictFieldEquiv t) = A t := by
  let e := ι.rangeRestrictFieldEquiv
  refine ⟨{ toFun := fun a => A (e.symm a)
            map_mul' := fun a b => by simp
            nonneg' := fun a => A.nonneg _
            eq_zero' := fun a => by simp
            add_le' := fun a b => by simpa using A.add_le (e.symm a) (e.symm b) }, ?_, ?_⟩
  · intro a b
    simpa using hA (e.symm a) (e.symm b)
  · intro t
    simp [e]

omit [NumberField L] in
private theorem cyclotomic_integer_lift {p : ℕ} [Fact p.Prime] (ι : L →+* ℂ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {c : ℂ} (hc : c ∈ cyclotomic_subring p) :
    ∃ r : 𝓞 L, ι (algebraMap (𝓞 L) L r) = c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hle : cyclotomic_subring p ≤ (ι.comp (algebraMap (𝓞 L) L)).range := by
    unfold cyclotomic_subring
    rw [Subring.closure_le, Set.singleton_subset_iff]
    have hι := hζ.map_of_injective ι.injective
    have house_pow_le_pow_house : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one house_pow_le_pow_house
    refine ⟨hζ.toInteger ^ i, ?_⟩
    simp only [RingHom.comp_apply, map_pow, ← hi]
    rfl
  obtain ⟨r, hr⟩ := hle hc
  exact ⟨r, hr⟩

end Transport

private theorem eta_multiplier_transform {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) :
    orbit_sum_weil_action ρ J (eta_power_theta_series κ s τ) x = ModularForm.eta τ ^ s * orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) x := by
  simp only [orbit_sum_weil_action, Finset.sum_apply, weil_tensor_action, eta_power_theta_series, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => by ring

theorem main_height_bound_implication_modular_forms_eisenstein_galois_2 : main_height_bound_implication_modular_forms_eisenstein_galois_3 := by
  intro h_deriv_integrable h_intro_var_41 F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp hT hS hW hcyc hz w x
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ι, τ, μ, infimum_related_value, indicator_map_eq_tau⟩ := hz
  obtain ⟨g, hg, h_deg⟩ := h_intro_var_41 p n s k κ ρ J x hp hT hS hW
  have hk : 2 * k = s + 3 := by rcases hT with ⟨-, -, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ <;> rfl
  have h_aeval_equality : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).mpr hΔ
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases hzx : z x = 0
  · rw [hzx, zero_pow (by norm_num), zero_div, valuation_log_zero_modular_forms_eisenstein_galois]
    have h1 := order_nat_cast_nonneg w p
    have h2 := min_le_left (0 : ℤ) (local_deficiency w (algebraMap F L (j_invariant_variant W)))
    omega
  have h_discriminant_2 : ι (algebraMap F L W.Δ) = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h1
    rw [infimum_related_value.2.1, infimum_related_value.2.2] at h1
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    linear_combination h1 / 1728
  have hy : ι ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) = μ ^ (12 * 3) * g τ := by
    have hd : ModularForm.discriminant τ = ModularForm.eta τ ^ 24 := rfl
    have hden : μ ^ 12 * ModularForm.eta τ ^ 24 ≠ 0 := by
      rw [← hd, ← h_discriminant_2]
      exact (map_ne_zero ι).mpr h_aeval_equality
    have hμ : (μ ^ k) ^ 24 = (μ ^ 12) ^ s * μ ^ 36 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, map_natCast, indicator_map_eq_tau, eta_multiplier_transform, h_discriminant_2, hd,
      hg, div_eq_iff (pow_ne_zero _ hden), mul_pow, mul_pow, hμ]
    ring
  have hb : (1 : NNReal) < 2 := by norm_num
  obtain ⟨v, boolean_component_weight, h_valuation_bound_13⟩ := nonarchimedean_pullback ι (w.adicAbv hb) (w.isNonarchimedean_adicAbv hb)
  have hcoe : ∀ t, ((ι.rangeRestrictFieldEquiv t : ι.fieldRange) : ℂ) = ι t := fun t => rfl
  obtain ⟨h_exists, -⟩ := h_deriv_integrable p 3 g ι.fieldRange v τ μ (ι.rangeRestrictFieldEquiv (algebraMap F L W.c₄ ^ 3))
    (ι.rangeRestrictFieldEquiv (algebraMap F L W.Δ)) (Fact.out : p.Prime).one_lt.le boolean_component_weight infimum_related_value.1
    (by rw [hcoe, map_pow, infimum_related_value.2.1]; ring) (by rw [hcoe, h_discriminant_2]) (by
      intro γ i
      obtain ⟨r, hr⟩ := cyclotomic_integer_lift ι (IsCyclotomicExtension.zeta_spec p F L) (h_deg γ i)
      refine ⟨ι.rangeRestrictFieldEquiv (algebraMap _ L r), by rw [hcoe, hr], ?_⟩
      rw [h_valuation_bound_13, HeightOneSpectrum.adicAbv_of_algebraMap]
      exact w.intAdicAbv_le_one hb r)
  have hle := h_exists (ι.rangeRestrictFieldEquiv ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s))
    (by rw [hcoe, hy])
  rw [h_valuation_bound_13, h_valuation_bound_13, h_valuation_bound_13] at hle
  have hV := adic_to_valuation_bound w hb hle
  have y_ne_zero_2 : (p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ h_aeval_equality)
  have h_y_ge_o : local_deficiency w ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) =
      144 * local_deficiency w (p : L) + 24 * local_deficiency w (z x) - s * local_deficiency w (algebraMap F L W.Δ) := by
    rw [valuation_div_modular_forms_eisenstein_galois_2 w (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ h_aeval_equality),
      valuation_additive_on_product_modular_forms_eisenstein_galois w (pow_ne_zero _ hpL) (pow_ne_zero _ hzx), valuation_pow_modular_forms_eisenstein_galois_2, valuation_pow_modular_forms_eisenstein_galois_2, valuation_pow_modular_forms_eisenstein_galois_2]
    push_cast
    ring
  have h_map_injective : local_deficiency w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k)) =
      24 * local_deficiency w (z x) - (s + 3) * local_deficiency w (algebraMap F L W.Δ) := by
    rw [valuation_div_modular_forms_eisenstein_galois_2 w (pow_ne_zero _ hzx) (pow_ne_zero _ h_aeval_equality), valuation_pow_modular_forms_eisenstein_galois_2, valuation_pow_modular_forms_eisenstein_galois_2, hk]
    push_cast
    ring
  rw [h_map_injective]
  by_cases h_c_sq_bound : W.c₄ = 0
  · have hj : local_deficiency w (algebraMap F L (j_invariant_variant W)) = 0 := by
      simp [j_invariant_variant, h_c_sq_bound, valuation_log_zero_modular_forms_eisenstein_galois]
    have h0 : w.valuation L (algebraMap F L W.c₄ ^ 3) = 0 := by simp [h_c_sq_bound]
    rw [h0, max_eq_right zero_le, ← max_self (w.valuation L (algebraMap F L W.Δ))] at hV
    have h := valuation_log_bound_modular_forms_eisenstein_galois w y_ne_zero_2 h_aeval_equality h_aeval_equality hV
    rw [h_y_ge_o, max_self] at h
    rw [hj, min_self]
    linarith
  · have h_c4_mem : algebraMap F L W.c₄ ≠ 0 := (map_ne_zero _).mpr h_c_sq_bound
    have hj : local_deficiency w (algebraMap F L (j_invariant_variant W)) =
        3 * local_deficiency w (algebraMap F L W.c₄) - local_deficiency w (algebraMap F L W.Δ) := by
      rw [j_invariant_variant, map_div₀, map_pow, valuation_div_modular_forms_eisenstein_galois_2 w (pow_ne_zero _ h_c4_mem) h_aeval_equality, valuation_pow_modular_forms_eisenstein_galois_2]
      push_cast
      ring
    have h := valuation_log_bound_modular_forms_eisenstein_galois w y_ne_zero_2 (pow_ne_zero _ h_c4_mem) h_aeval_equality hV
    rw [h_y_ge_o, valuation_pow_modular_forms_eisenstein_galois_2, max_neg_neg] at h
    rw [hj]
    push_cast at h
    rcases min_cases (3 * local_deficiency w (algebraMap F L W.c₄)) (local_deficiency w (algebraMap F L W.Δ)) with h1 | h1 <;>
      rcases min_cases (0 : ℤ) (3 * local_deficiency w (algebraMap F L W.c₄) - local_deficiency w (algebraMap F L W.Δ))
        with h2 | h2 <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
