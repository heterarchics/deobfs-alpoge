import Proofs.empty_2
import Proofs.different_ideal_height

namespace discriminant_bound_number_field

open NumberField Module Real galois_stabilizer_spec Finset IsDedekindDomain

variable {K L : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] [NumberField L]

theorem sum_absNorm_bound_by_degree {Q : ℕ} (hQ : Q ≠ 0) (T : Finset (rule_entry L)) (h : ∀ w ∈ T, derivation_structure_standard_etale_charts w Q) :
    ∑ w ∈ T, log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ L * log Q := by
  have kernel_nonzero (w : rule_entry L) : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hd : ∏ w ∈ T, w.asIdeal ∣ Ideal.span {(Q : 𝓞 L)} := prod_dvd_of_coprime
    (fun v _ w _ hvw => v.isCoprime_of_ne w hvw) fun w hw => Ideal.dvd_span_singleton.2 (by simpa [derivation_structure_standard_etale_charts] using h w hw)
  have := Nat.le_of_dvd (pow_pos hQ.bot_lt _) (Ideal.absNorm_span_natCast (S := 𝓞 L) Q ▸ map_dvd Ideal.absNorm hd)
  rw [map_prod, RingOfIntegers.rank] at this
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (kernel_nonzero w), ← log_pow, ← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.2 (prod_pos fun w _ => (kernel_nonzero w).bot_lt)) (by exact_mod_cast this)

theorem ramification_index_one_under_splitting [Algebra K L] (hKL : ∀ x : K, (algebraMap K L x : algebraic_closure_Q_galois_stabilizer_arithmetic) = x) (v : rule_entry L)
    (h : ∀ g, galois_ramification_condition (v.under (𝓞 K)) g → ∀ z ∈ L, g.1 z = z) : v.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨E⟩ := kz_exponential_property.nonempty_kz_exponential_property v
  obtain ⟨t, ht⟩ := v.valuation_exists_uniformizer L
  obtain ⟨y, hy⟩ := galois_stabilizer_arithmetic.padic_norm_roots_of_unity.padic_norm_property_padic_norm_roots_of_unity K E.p E.e t fun g hg =>
    h g ⟨⟨E.p, E.e, fun z => (E.above (algebraMap _ _ z)).trans (by rw [← hKL]; rfl)⟩, hg⟩ t t.2
  rw [← hKL] at hy
  have h0 : t ≠ 0 := fun e => WithZero.exp_ne_zero (by rw [← ht, e, map_zero])
  have le {a b : L} (hb : b ≠ 0) (e : ‖E.e a‖ = ‖E.e b‖) : v.valuation L a ≤ v.valuation L b := by
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb)), ← map_div₀, kz_exponential_property.valuation_integrality_spectral.tensor_val_log_bound E,
      IntermediateField.coe_div, map_div₀, norm_div, e]
    exact div_self_le_one _
  have e := le_antisymm (le h0 hy.symm) (le (fun e => h0 (by simpa [e] using hy)) hy)
  have : v.asIdeal.LiesOver (v.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [ht, ← (v.under (𝓞 K)).valuation_liesOver L v y] at e
  replace e := congrArg WithZero.log e
  rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (v.under (𝓞 K)).ne_bot] at e
  simpa using Int.eq_one_or_neg_one_of_mul_eq_neg_one e

theorem discriminant_ratio_bound_number_field_discriminant_bounds_3 : ∃ Φ : ℕ → ℕ, ∀ (K L : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] [NumberField L] (n : ℕ) (S : Finset (rule_entry K)),
    K ≤ L → finrank ℚ L ≤ n → (∀ w ∉ S, ¬ derivation_structure_standard_etale_charts w n.factorial → ∀ g, galois_ramification_condition w g → ∀ z ∈ L, g.1 z = z) →
      log |(discr L : ℝ)| / finrank ℚ L ≤
        (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K + Φ n := by
  classical
  obtain ⟨Φ, -, hΦ⟩ := number_field_discriminant_height_bounds.uniform_height_bound_with_error
  refine ⟨fun n => n.factorial + Φ n, fun K L _ _ n S le hn h => ?_⟩
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have fin : {w : rule_entry K | derivation_structure_standard_etale_charts w n.factorial}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {((n.factorial : ℤ) : 𝓞 K)}) (by simpa using n.factorial_ne_zero)).subset
      fun v => Ideal.dvd_span_singleton.2
  have h₁ := hΦ K L n (S ∪ fin.toFinset) hn fun v boolean_component_weight => ramification_index_one_under_splitting (fun _ => rfl) v
    (h _ (mt (mem_union_left _) boolean_component_weight) fun c => boolean_component_weight (mem_union_right _ (fin.mem_toFinset.2 c)))
  have h₂ := (sum_absNorm_bound_by_degree n.factorial_ne_zero _ fun w => fin.mem_toFinset.1).trans
    (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have h₃ := sum_union_inter (s₁ := S) (s₂ := fin.toFinset) (f := fun w => log (Ideal.absNorm w.asIdeal))
  have h₄ (T : Finset (rule_entry K)) : 0 ≤ ∑ w ∈ T, log (Ideal.absNorm w.asIdeal) := by positivity
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (1 : ℝ) ≤ finrank K L := Nat.one_le_cast.2 finrank_pos
  simp only [number_field_discriminant_height_bounds.safe_pair_index, number_field_discriminant_height_bounds.s_eq_lam] at h₁
  rw [← finrank_mul_finrank ℚ K L, Nat.cast_mul, div_le_iff₀ (by positivity), add_mul, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), Nat.cast_add]
  nlinarith [h₄ (S ∪ fin.toFinset), mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (h₄ _)).trans
    (h₃.trans_le (add_le_add_right h₂ _))) (zero_le_one.trans hL),
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hK hL) (Φ n).cast_nonneg]

end discriminant_bound_number_field
