module
public import Proofs.theta_series_modular_lift

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix UpperHalfPlane
open scoped MatrixGroups

namespace theta_series_inversion_and_characters

theorem neg_invariance_theta_series_inversion_and_characters (M : ℕ) (r : ZMod M) (τ : ℂ) :
    theta_series_modular_forms_eisenstein_galois M (-r) τ = theta_series_modular_forms_eisenstein_galois M r τ := by
  unfold theta_series_modular_forms_eisenstein_galois
  conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1
  funext m
  simp only [Equiv.neg_apply, Int.cast_neg, neg_inj, neg_sq]

theorem inversion_formula_theta_series_inversion_and_characters (hs : jacobi_theta_transform) (M : ℕ) [NeZero M] (r : ZMod M) (τ : ℂ)
    (hτ : 0 < τ.im) : theta_series_modular_forms_eisenstein_galois M r (-1 / τ) =
      (-Complex.I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
        ∑ t : ZMod M, ZMod.stdAddChar (-(r * t)) * theta_series_modular_forms_eisenstein_galois M t τ := by
  rw [hs M r τ hτ]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun t => by simp [neg_invariance_theta_series_inversion_and_characters]

theorem product_inversion_formula (hs : jacobi_theta_transform) (M : ℕ) [NeZero M] (c : Fin 3 → ZMod M) (τ : ℂ)
    (hτ : 0 < τ.im) : ∏ i, theta_series_modular_forms_eisenstein_galois M (c i) (-1 / τ) =
      ((-Complex.I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ)) ^ 3 *
        ∑ t : Fin 3 → ZMod M, ZMod.stdAddChar (-(c ⬝ᵥ t)) * ∏ i, theta_series_modular_forms_eisenstein_galois M (t i) τ := by
  rw [Finset.prod_congr rfl fun i _ => inversion_formula_theta_series_inversion_and_characters hs M (c i) τ hτ, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum]
  congr 1
  refine Fintype.sum_congr _ _ fun t => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, neg_add, AddChar.map_add_eq_mul]

theorem additive_char_crt_decomposition (p : ℕ) [NeZero p] (u w : ℤ) (huw : u * p + 24 * w = 1)
    (z : ZMod (24 * p)) : ZMod.stdAddChar z =
      ZMod.stdAddChar ((u : ZMod 24) * ZMod.castHom (dvd_mul_right 24 p) (ZMod 24) z) *
        ZMod.stdAddChar ((w : ZMod p) * ZMod.castHom (dvd_mul_left p 24) (ZMod p) z) := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast (ZMod.castHom _ (ZMod 24)), map_intCast (ZMod.castHom _ (ZMod p)), ← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h : (u : ℂ) * p + 24 * w = 1 := by exact_mod_cast huw
  push_cast
  field_simp
  linear_combination (-(n : ℂ)) * h

theorem crt_injectivity_24p (p : ℕ) (hcop : IsCoprime (24 : ℤ) p) (d : ZMod (24 * p))
    (h_sq_le_pow4 : ZMod.castHom (dvd_mul_right 24 p) (ZMod 24) d = 0)
    (hp : ZMod.castHom (dvd_mul_left p 24) (ZMod p) d = 0) : d = 0 := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective d
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h_sq_le_pow4 hp
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact hcop.mul_dvd (by exact_mod_cast h_sq_le_pow4) hp

theorem periodic_function_mod24_well_defined (κ : (Fin 3 → ℤ) → ℤ) (hper : ∀ v w, κ (v + 24 • w) = κ v)
    {v w : Fin 3 → ℤ} (h : ∀ i, (v i : ZMod 24) = w i) : κ v = κ w := by
  have hd : ∀ i, ∃ k : ℤ, v i = w i + 24 * k := fun i => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h i).symm
    exact ⟨k, by push_cast at hk; linarith⟩
  choose k hk using hd
  have : v = w + 24 • k := funext fun i => by simp [hk i]
  rw [this, hper]

theorem prime_ge_20_not_divides_48 (p : ℕ) (hp : p.Prime) (h_pow_le_pow_7 : 20 ≤ p) : ¬ p ∣ 48 := by
  intro h
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

theorem character_sum_evaluation_formula (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (h_pow_le_pow_7 : 20 ≤ p)
    (hκ : is_valid_theta_kernel n κ) : ∃ K : ℂ, ∀ (x : Fin 3 → ZMod p) (t : Fin 3 → ZMod (24 * p)),
      ∑ c : Fin 3 → ZMod (24 * p),
        (if (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) = x then
          (κ (fun i => ((c i).val : ℤ)) : ℂ) * ZMod.stdAddChar (-(c ⬝ᵥ t)) else 0) =
        K * κ (fun i => ((t i).val : ℤ)) *
          scaled_additive_character (-2 * (x ⬝ᵥ fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (t i))) := by
  have hpr : p.Prime := Fact.out
  have hnd := prime_ge_20_not_divides_48 p hpr h_pow_le_pow_7
  have hcop : IsCoprime (24 : ℤ) p := by
    have : Nat.Coprime p 24 :=
      (Nat.Prime.coprime_iff_not_dvd hpr).mpr fun h => hnd (h.trans (by norm_num))
    exact Nat.isCoprime_iff_coprime.mpr this.symm
  obtain ⟨a, b, hab⟩ := hcop
  have huw : b * p + 24 * a = 1 := by linarith
  have find_greatest_le_six : IsCoprime b 6 := ⟨p, 4 * a, by linear_combination huw⟩
  obtain ⟨K, hK⟩ := hκ.2.2 b find_greatest_le_six
  refine ⟨K, fun x t => ?_⟩
  have h_mul_eq_one : (24 : ZMod p) * a = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod p) huw
    push_cast at this
    simpa using this
  have h_four_le_b_pow : (48 : ZMod p) ≠ 0 := fun h =>
    hnd ((ZMod.natCast_eq_zero_iff 48 p).mp (by exact_mod_cast h))
  have uniform_height_bound_for_large_k : ((b * p : ℤ) : ZMod 24) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod 24) huw
    push_cast at this
    have h0 : (24 : ZMod 24) = 0 := by decide
    simpa [h0] using this
  have hsplit : ∀ c : Fin 3 → ZMod (24 * p), (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) = x →
      ZMod.stdAddChar (-(c ⬝ᵥ t)) =
        ZMod.stdAddChar ((b : ZMod 24) * -((fun i => ZMod.castHom (dvd_mul_right 24 p) (ZMod 24) (c i)) ⬝ᵥ fun i => ZMod.castHom (dvd_mul_right 24 p) (ZMod 24) (t i))) *
          scaled_additive_character (-2 * (x ⬝ᵥ fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (t i))) := by
    intro c hc
    subst hc
    rw [additive_char_crt_decomposition p b a huw, map_neg, map_neg, RingHom.map_dotProduct,
      RingHom.map_dotProduct]
    simp only [Function.comp_def, scaled_additive_character]
    congr 2
    linear_combination (-(2 * (48 : ZMod p)⁻¹ * ((fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) ⬝ᵥ
        fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (t i)))) * h_mul_eq_one +
      (a * ((fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) ⬝ᵥ
        fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (t i))) * mul_inv_cancel₀ h_four_le_b_pow
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun c hc => by
    rw [hsplit c (Finset.mem_filter.mp hc).2, ← mul_assoc], ← Finset.sum_mul]
  congr 1
  have hbij : ∑ c ∈ Finset.univ.filter (fun c : Fin 3 → ZMod (24 * p) => (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) = x),
      (κ (fun i => ((c i).val : ℤ)) : ℂ) *
        ZMod.stdAddChar ((b : ZMod 24) * -((fun i => ZMod.castHom (dvd_mul_right 24 p) (ZMod 24) (c i)) ⬝ᵥ fun i => ZMod.castHom (dvd_mul_right 24 p) (ZMod 24) (t i))) =
      ∑ y : Fin 3 → ZMod 24, (κ (fun i => ((y i).val : ℤ)) : ℂ) *
        ZMod.stdAddChar ((b : ZMod 24) * -(y ⬝ᵥ fun i => ZMod.castHom (dvd_mul_right 24 p) (ZMod 24) (t i))) := by
    refine Finset.sum_nbij (fun c i => ZMod.castHom (dvd_mul_right 24 p) (ZMod 24) (c i)) (by simp) ?_ ?_ ?_
    · intro c hc c' hc' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
      funext i
      rw [← sub_eq_zero]
      apply crt_injectivity_24p p ⟨a, b, hab⟩
      · rw [map_sub, sub_eq_zero]; exact congr_fun h i
      · rw [map_sub, sub_eq_zero]; exact (congr_fun hc i).trans (congr_fun hc' i).symm
    · intro y _
      refine ⟨fun i => ((b * p : ℤ) : ZMod (24 * p)) * ((y i).val : ZMod (24 * p)) +
        ((24 * a : ℤ) : ZMod (24 * p)) * ((x i).val : ZMod (24 * p)), ?_, ?_⟩
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        funext i
        simp only [map_add, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val]
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_mul, zero_add, h_mul_eq_one, one_mul]
      · funext i
        simp only [map_add, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val, uniform_height_bound_for_large_k]
        push_cast
        have h0 : (24 : ZMod 24) = 0 := by decide
        rw [h0]
        ring
    · intro c _
      congr 2
      refine periodic_function_mod24_well_defined κ hκ.2.1 fun i => ?_
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [← map_natCast (ZMod.castHom (dvd_mul_right 24 p) (ZMod 24)), ZMod.natCast_zmod_val]
  rw [hbij, ← hK (fun i => ((t i).val : ℤ))]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun y => ?_
  simp only [Equiv.refl_apply]
  congr 1
  have hcast : (b : ZMod 24) * -(y ⬝ᵥ fun i => ZMod.castHom (dvd_mul_right 24 p) (ZMod 24) (t i)) =
      ((-(b * ((fun i => ((t i).val : ℤ)) ⬝ᵥ fun i => ((y i).val : ℤ))) : ℤ) : ZMod 24) := by
    have e : (((fun i => ((t i).val : ℤ)) ⬝ᵥ fun i => ((y i).val : ℤ) : ℤ) : ZMod 24) =
        y ⬝ᵥ fun i => ZMod.castHom (dvd_mul_right 24 p) (ZMod 24) (t i) := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, ← map_natCast (ZMod.castHom (dvd_mul_right 24 p) (ZMod 24)), ZMod.natCast_zmod_val]
    rw [Int.cast_neg, Int.cast_mul, e, mul_neg]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring_nf
  rfl

end theta_series_inversion_and_characters

open theta_series_inversion_and_characters in
theorem modular_form_equality_via_hypotheses (hp : theta_lift_decomposition_modular_forms_eisenstein_galois_2) (hs : jacobi_theta_transform) : s_transform_of_theta_lift := by
  intro p n _ κ h_pow_le_pow_7 _ hκ
  obtain ⟨K, hK⟩ := character_sum_evaluation_formula p n κ h_pow_le_pow_7 hκ
  refine ⟨K / (Real.sqrt ((24 * p : ℕ) : ℝ) : ℂ) ^ 3, fun τ x => ?_⟩
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / τ := by
    rw [modular_S_smul, coe_mk, neg_div, one_div, inv_neg]
  have hA : ((-Complex.I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt ((24 * p : ℕ) : ℝ) : ℂ)) ^ 3 =
      (-Complex.I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt ((24 * p : ℕ) : ℝ) : ℂ) ^ 3 := by
    rw [div_pow, ← Complex.cpow_nat_mul]
    norm_num
  rw [hp p κ hκ.2.1 (ModularGroup.S • τ) x, hS]
  simp only [hp p κ hκ.2.1 τ]
  calc _ = ∑ t : Fin 3 → ZMod (24 * p), ∑ c : Fin 3 → ZMod (24 * p),
        ((-Complex.I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt ((24 * p : ℕ) : ℝ) : ℂ)) ^ 3 *
          ((if (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) = x then
            (κ (fun i => ((c i).val : ℤ)) : ℂ) * ZMod.stdAddChar (-(c ⬝ᵥ t)) else 0) *
            ∏ i, theta_series_modular_forms_eisenstein_galois (24 * p) (t i) τ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs
        · rw [product_inversion_formula hs _ c _ hτ, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
        · simp
    _ = ∑ t : Fin 3 → ZMod (24 * p),
          K / (Real.sqrt ((24 * p : ℕ) : ℝ) : ℂ) ^ 3 * (-Complex.I * τ) ^ (3 / 2 : ℂ) *
          (scaled_additive_character (-2 * (x ⬝ᵥ fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (t i))) *
            ((κ (fun i => ((t i).val : ℤ)) : ℂ) * ∏ i, theta_series_modular_forms_eisenstein_galois (24 * p) (t i) τ)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, hK x t, hA]
        ring
    _ = _ := by
        simp only [Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
