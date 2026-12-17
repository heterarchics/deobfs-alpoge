module
public import Proofs.local_height_estimates
public import Proofs.height_extension_invariance

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module
open scoped Classical

namespace height_one_valuation_bounds

private lemma valuation_of_natural_le_one_valuation_height_bounds_5 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma height_one_valuation_six_p_implies_p {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (p : F) = 1 := by
  have reduction_coordinate_height_dichotomy := valuation_of_natural_le_one_valuation_height_bounds_5 v 6
  have hp := valuation_of_natural_le_one_valuation_height_bounds_5 v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm hp ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ 1 * v.valuation F (p : F) := mul_le_mul' reduction_coordinate_height_dichotomy le_rfl
    _ = v.valuation F (p : F) := one_mul _

private lemma height_one_valuation_six_p_implies_six {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (6 : F) = 1 := by
  have reduction_coordinate_height_dichotomy := valuation_of_natural_le_one_valuation_height_bounds_5 v 6
  have hp := valuation_of_natural_le_one_valuation_height_bounds_5 v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm (by simpa using reduction_coordinate_height_dichotomy) ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ v.valuation F ((6 : ℕ) : F) * 1 := mul_le_mul' le_rfl hp
    _ = v.valuation F (6 : F) := by simp

private lemma valuation_trivial_below_extension {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (boolean_component_weight : w.asIdeal.under (𝓞 F) = v.asIdeal) (n : ℕ) (hw : w.valuation L (n : L) = 1) :
    v.valuation F (n : F) = 1 := by
  by_contra h
  have hlt : v.valuation F ((n : 𝓞 F) : F) < 1 :=
    lt_of_le_of_ne (v.valuation_le_one _) (by simpa using h)
  rw [v.valuation_lt_one_iff_mem, ← boolean_component_weight, Ideal.under_def, Ideal.mem_comap, map_natCast] at hlt
  have hw' := (w.valuation_lt_one_iff_mem (K := L) _).2 hlt
  simp [hw] at hw'

private def power_of_two_definition (m : ℕ) : ℕ := 2 ^ m

private lemma two_pow_m_ge_twenty (m : ℕ) (h : 5 ≤ m) : 20 ≤ power_of_two_definition m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma prime_ge_twenty {p : ℕ} (hp : security_parameter_bound ≤ p) : 20 ≤ p :=
  (two_pow_m_ge_twenty (2 ^ 160) (by norm_num)).trans hp

private lemma valuation_one_implies_reduction_zero {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : v.valuation F x = 1) : local_deficiency v x = 0 := by
  simp [local_deficiency, h]

end height_one_valuation_bounds

open height_one_valuation_bounds in
theorem main_implication_chain_theorem_modular_forms_eisenstein_galois : height_one_valuation_bounds := by
  intro h_alg witness_exists_2 h_galois_factorization hAlg h_weight_le_submodule h_bound_41 h_quad_relation hNO F _ _ W p hΔ hp h_height_error_eq total_coeff_degree hN
  have := Fact.mk hp
  have h_pow_le_pow_7 : 20 ≤ p := prime_ge_twenty h_height_error_eq
  obtain ⟨degree_bound_eq_2, log_height_division_bound⟩ := hNO F W p hΔ hp h_pow_le_pow_7 hN
  rcases h_quad_relation F W p hΔ hp h_height_error_eq total_coeff_degree hN with h_j_bound_2 | complex_sign_to_zmod2
  · exact Or.inl h_j_bound_2
  right
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by norm_num)
    omega
  set k := if p % 3 = 2 then 2 else 10 with hk
  have h_intro_39 : p % 3 ≠ 2 → k = 10 := fun h => by simp [hk, h]
  have h_norm_ne_zero : k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ local_deficiency v (j_invariant_variant W) → (3 : ℤ) ∣ local_deficiency v W.Δ := by
    by_cases h2 : p % 3 = 2
    · exact Or.inl (by simp [hk, h2])
    · refine Or.inr ⟨h_intro_39 h2, fun v boolean_component_weight hj => log_height_division_bound (by omega) v (by simpa using boolean_component_weight) hj⟩
  refine h_bound_41 F W p k hΔ (by omega) h_norm_ne_zero degree_bound_eq_2 ?_
  obtain ⟨L, _, _, _, y, hcyc, hy, ideal_restriction_norm_bound, bound_monotone_exponent⟩ := complex_sign_to_zmod2
  set j := algebraMap F L (j_invariant_variant W) with h_j_def_2
  set φ := y ^ 24 / algebraMap F L W.Δ ^ (2 * k) with phi_def
  have h_aeval_equality : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
  have hφ : φ ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ h_aeval_equality)
  have hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F ((6 * p : ℕ) : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    fun v w boolean_component_weight reduction_coordinate_height_dichotomy => h_galois_factorization F L p hcyc v w boolean_component_weight (height_one_valuation_six_p_implies_p v p reduction_coordinate_height_dichotomy)
  have h_s_lt_j_plus_l : j = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    simp [h_j_def_2, j_invariant_variant, map_div₀, map_pow]
  have hrel : 1728 * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have := congrArg (algebraMap F L) W.c_relation
    simpa [map_sub, map_mul, map_pow, map_ofNat] using this
  have add_order_eq_n : ∀ w, 3 * min 0 (local_deficiency w j) - 144 * local_deficiency w (p : L) +
      (local_height_contribution_modular_forms_eisenstein_galois (6 * p) k j w : ℤ) ≤ local_deficiency w φ := by
    intro w
    by_cases hg : local_height_contribution_modular_forms_eisenstein_galois (6 * p) k j w = 0
    · simpa [hg] using ideal_restriction_norm_bound w
    unfold local_height_contribution_modular_forms_eisenstein_galois at hg ⊢
    split_ifs at hg ⊢ with hc
    · obtain ⟨h_not_in_ideal_2, hj0⟩ := hc
      have h_submodule_pow_le : local_deficiency w (p : L) = 0 := valuation_one_implies_reduction_zero w _ (height_one_valuation_six_p_implies_p w p h_not_in_ideal_2)
      have exists_orthogonal_nilpotent_element : min 0 (local_deficiency w j) = 0 := min_eq_left hj0
      have phi_bound : 0 ≤ local_deficiency w φ := by simpa [exists_orthogonal_nilpotent_element, h_submodule_pow_le] using ideal_restriction_norm_bound w
      have h_nk_plus_k_bound : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ local_deficiency w (algebraMap F L W.Δ) := by
        by_cases h2 : p % 3 = 2
        · exact Or.inl (by simp [hk, h2])
        refine Or.inr ⟨h_intro_39 h2, ?_⟩
        obtain ⟨v, boolean_component_weight⟩ := (hAlg F L).1 w
        have h_destruct_1 : v.valuation F ((6 * p : ℕ) : F) = 1 := valuation_trivial_below_extension v w boolean_component_weight _ h_not_in_ideal_2
        have he := hunr v w boolean_component_weight h_destruct_1
        have index_bound : 0 ≤ local_deficiency v (j_invariant_variant W) := by
          have := (hAlg F L).2 v w (j_invariant_variant W) boolean_component_weight
          rw [he, Nat.cast_one, one_mul] at this
          rw [← this]; exact hj0
        have h_aeval_cone_plus := (hAlg F L).2 v w W.Δ boolean_component_weight
        rw [he, Nat.cast_one, one_mul] at h_aeval_cone_plus
        rw [h_aeval_cone_plus]
        exact log_height_division_bound (by omega) v (by simpa using h_destruct_1) index_bound
      have := witness_exists_2 L w (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y k hrel h_aeval_equality hy
        (height_one_valuation_six_p_implies_six w p h_not_in_ideal_2) (h_s_lt_j_plus_l ▸ hj0) h_nk_plus_k_bound phi_bound
      rw [exists_orthogonal_nilpotent_element, h_submodule_pow_le, h_s_lt_j_plus_l]
      simpa using this
    · simp at hg
  have h_sum_log_bound_3 := h_alg L φ j p (local_height_contribution_modular_forms_eisenstein_galois (6 * p) k j) hφ (by omega) add_order_eq_n bound_monotone_exponent
  have hdesc := h_weight_le_submodule F L (j_invariant_variant W) (6 * p) k hunr
  rw [h_j_def_2, height_invariant_under_extension] at h_sum_log_bound_3
  exact le_trans hdesc h_sum_log_bound_3

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
