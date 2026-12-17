module

public import Proofs.torsion_descent_height

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField Module WeierstrassCurve Finset

section l_function_analytic

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private lemma order_mul_additive_valuation_height_bounds_5 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency w (x * y) = local_deficiency w x + local_deficiency w y := by
  simp only [local_deficiency, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma order_pow_homogeneous_valuation_height_bounds_5 (x : K) (n : ℕ) : local_deficiency w (x ^ n) = n * local_deficiency w x := by
  simp [local_deficiency, WithZero.log_pow]

private lemma valuation_prod_valuation_properties_4 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    local_deficiency w (∏ i ∈ s, f i) = ∑ i ∈ s, local_deficiency w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [local_deficiency]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, order_mul_additive_valuation_height_bounds_5 w (hf a (mem_insert_self a s))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

end l_function_analytic

private lemma j_invariant_formula_diophantine_approximation_and_torsion {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (W : WeierstrassCurve F) : j_invariant_variant (W.baseChange L) = algebraMap F L (j_invariant_variant W) := by
  simp [j_invariant_variant, baseChange, map_c₄, map_Δ]

theorem main_hypothesis_bundle_alias : main_hypothesis_bundle_valuation_height_bounds_5_2 := by
  classical
  intro h_covariance h_growth_lower_bound_2 h_good_element h_integrality_bounds h_phi_2 F _ _ W p L hΔ hp hp3 hfin h_extra_40 hpL hL v boolean_component_weight
  have := Fact.mk hp
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨w, e, he, add_order_eq_n, hdvd⟩ := h_growth_lower_bound_2 F L v
  obtain ⟨E, ⟨h_injective_12, -⟩, H_product_rule⟩ := h_phi_2 F W p hΔ hp3
  have hdesc (u : Fin 2 → ZMod p) :
      ∃ T : (W.baseChange L).toAffine.Point, Affine.Point.map (W' := W) L.val T = E u := by
    refine h_good_element F W L (E u) fun σ hσ => hL σ hσ _ ?_
    rw [← map_nsmul]
    convert map_zero E
    ext i
    simp
  choose T hT using hdesc
  have h_aeval_equality : (W.baseChange L).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have horder (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (T u) = p := by
    rw [← addOrderOf_injective _ (Affine.Point.map_injective (W' := W) L.val), hT,
      addOrderOf_injective E h_injective_12]
    exact addOrderOf_eq_prime (by ext i; simp) hu
  have hloc (u : Fin 2 → ZMod p) (hu : u ≠ 0) :=
    h_integrality_bounds L (W.baseChange L) p (T u) h_aeval_equality hp hp3 (by convert horder u hu)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 2 → ZMod p) → L, ∀ u, ρ u = division_polynomial_product (W.baseChange L) p (T u) :=
    ⟨_, fun _ => rfl⟩
  have prod_rho_eq_one : (p : L) ^ (12 * (p - 1)) * ∏ u ∈ univ.erase 0, ρ u = 1 := by
    apply L.val.toRingHom.injective
    have hE (u : Fin 2 → ZMod p) : division_polynomial_product _ p (E u) = L.val (ρ u) := by
      rw [hρ, ← hT]
      exact h_covariance _ _ _ W L.val p (T u)
    simpa [hE, map_prod] using H_product_rule
  have h_delta_bound_2 (u : Fin 2 → ZMod p) (hu : u ∈ univ.erase 0) : ρ u ≠ 0 :=
    hρ u ▸ (hloc u (ne_of_mem_erase hu)).1
  have hsum : 12 * ((p : ℤ) - 1) * (e * local_deficiency v (p : F)) +
      ∑ u ∈ univ.erase 0, local_deficiency w (ρ u) = 0 := by
    have := congrArg (local_deficiency w) prod_rho_eq_one
    have h_submodule_pow_le : local_deficiency w (p : L) = e * local_deficiency v (p : F) := by
      rw [← add_order_eq_n, map_natCast]
    rw [order_mul_additive_valuation_height_bounds_5 w (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)) (prod_ne_zero_iff.2 h_delta_bound_2),
      order_pow_homogeneous_valuation_height_bounds_5, valuation_prod_valuation_properties_4 w _ _ h_delta_bound_2, h_submodule_pow_le] at this
    simpa [Nat.cast_sub hp.one_le, local_deficiency] using this
  have hj : local_deficiency w (j_invariant_variant (W.baseChange L)) = e * local_deficiency v (j_invariant_variant W) := by
    rw [j_invariant_formula_diophantine_approximation_and_torsion, add_order_eq_n]
  have prime_int_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpe : ¬ (p : ℤ) ∣ e := fun h => hpL ((Int.natCast_dvd_natCast.mp h).trans (hdvd h_extra_40))
  have hpp : ¬ (p : ℤ) ∣ p - 1 := fun h =>
    prime_int_p.not_dvd_one (by simpa using dvd_sub (dvd_refl (p : ℤ)) h)
  have h_nilpotent : local_deficiency w (j_invariant_variant (W.baseChange L)) < 0 := by
    rw [hj]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast he) boolean_component_weight
  by_cases h_j_bound_2 : ∃ u ∈ univ.erase 0, ¬ local_deficiency w (ρ u) ≤ (p - 1) * (e * local_deficiency v (j_invariant_variant W))
  · obtain ⟨u, hu, hlt⟩ := h_j_bound_2
    have h := ((hloc u (ne_of_mem_erase hu)).2 w).2 h_nilpotent
    rw [← hρ, hj] at h
    have log_height_division_bound : (p : ℤ) ∣ (p - 1) * (e * local_deficiency v (j_invariant_variant W)) :=
      ⟨-local_deficiency w (ρ u), by linarith [h.resolve_left hlt]⟩
    left
    rcases prime_int_p.dvd_or_dvd log_height_division_bound with h1 | h2
    · exact absurd h1 hpp
    · exact (prime_int_p.dvd_or_dvd h2).resolve_left hpe
  · push Not at h_j_bound_2
    right
    have hcard : ((univ.erase (0 : Fin 2 → ZMod p)).card : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      push_cast
      ring
    have hle := sum_le_card_nsmul _ _ _ h_j_bound_2
    rw [nsmul_eq_mul, hcard] at hle
    have hc : 0 < ((p : ℤ) - 1) * e := by
      have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      exact mul_pos (by linarith) (by exact_mod_cast he)
    refine le_of_mul_le_mul_left ?_ hc
    linear_combination hle - hsum

end valuation_height_bounds_4
