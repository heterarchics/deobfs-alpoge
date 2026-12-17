module

public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_4

private lemma lattice_closed_under_doubling {L : PeriodPair} {x : ℂ} (hx : x ∈ L.lattice) :
    2 * x ∈ L.lattice := by
  simpa [two_mul] using add_mem hx hx

private lemma lattice_membership_via_even_finset (valuation_bounds_3 : lattice_index_multiplication) {L L' : PeriodPair} {s : Finset ℂ}
    (h_aeval_eq_zero : lattice_coset_representatives L L' s) (heven : Even s.card) {x : ℂ} (hx : x ∈ L'.lattice)
    (h_d2_x_zero : 2 * x ∈ L.lattice) : x ∈ L.lattice := by
  obtain ⟨k, hk⟩ := heven
  have hmul := valuation_bounds_3 L L' s h_aeval_eq_zero x hx
  have hsub := sub_mem hmul (Submodule.smul_mem L.lattice (k : ℤ) h_d2_x_zero)
  convert hsub using 1
  rw [hk, zsmul_eq_mul]
  push_cast
  ring

private lemma half_sum_of_generators_not_in_lattice (L : PeriodPair) :
    L.ω₁ / 2 + L.ω₂ / 2 ∉ L.lattice := by
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)
  rwa [show ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ = L.ω₁ / 2 + L.ω₂ / 2 by
    push_cast; ring] at h

theorem main_theorem_implication_b_valuation_height_bounds_5_2 : lattice_index_discriminant_implication_chain := by
  intro valuation_bounds_3 h_triple_impl_a_to_v h_level2_nonvanishing L L' s hle heven hs hinj hcov
  have h_aeval_eq_zero : lattice_coset_representatives L L' s := ⟨hle, hs, hinj, hcov⟩
  set a := L.ω₁ / 2
  set b := L.ω₂ / 2
  have h_abs_bound_3 : 2 * a ∈ L.lattice := by simpa [a, mul_div_cancel₀] using L.ω₁_mem_lattice
  have h2b : 2 * b ∈ L.lattice := by simpa [b, mul_div_cancel₀] using L.ω₂_mem_lattice
  have ha : a ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hb : b ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hab : a + b ∉ L.lattice := half_sum_of_generators_not_in_lattice L
  have mul_add_mem_lattice : 2 * (a + b) ∈ L.lattice := by rw [mul_add]; exact add_mem h_abs_bound_3 h2b
  have hnot : ∀ c, 2 * c ∈ L.lattice → c ∉ L.lattice → c ∉ L'.lattice := fun c c_lt_two_pow hc hc' ↦
    hc (lattice_membership_via_even_finset valuation_bounds_3 h_aeval_eq_zero heven hc' c_lt_two_pow)
  set z := L'.ω₁ / 4
  have hz : 2 * z ∉ L'.lattice := by
    rw [show 2 * z = L'.ω₁ / 2 by ring]
    exact L'.ω₁_div_two_notMem_lattice
  have coeff_complex_height_bound : ∀ c, 2 * c ∈ L'.lattice → z + c ∉ L'.lattice := fun c hc h ↦ hz (by
    convert sub_mem (lattice_closed_under_doubling h) hc using 1
    ring)
  have hzt : ∀ t ∈ s, 2 * (z + t) ∉ L.lattice := fun t ht h ↦ hz (by
    convert sub_mem (hle h) (lattice_closed_under_doubling (hs t ht).1) using 1
    ring)
  have hT := fun c hc ↦ h_triple_impl_a_to_v L L' s h_aeval_eq_zero heven (z + c) (coeff_complex_height_bound c hc)
  have h0 := h_triple_impl_a_to_v L L' s h_aeval_eq_zero heven z (by simpa using coeff_complex_height_bound 0 (by simp))
  have H_product_rule := congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 (hT a (hle h_abs_bound_3)))
    (hT b (hle h2b))) (hT (a + b) (hle mul_add_mem_lattice))
  have log_height_bound_2 : ∀ t ∈ s, L.derivWeierstrassP (z + t) * L.derivWeierstrassP (z + a + t) *
      L.derivWeierstrassP (z + b + t) * L.derivWeierstrassP (z + (a + b) + t) =
        weierstrass_discriminant_valuation_height_bounds_5 L := fun t ht ↦ by
    rw [add_right_comm z a, add_right_comm z b, add_right_comm z (a + b)]
    exact h_level2_nonvanishing L a b h_abs_bound_3 h2b ha hb hab (z + t) (hzt t ht)
  have hL := h_level2_nonvanishing L a b h_abs_bound_3 h2b ha hb hab z (fun h ↦ hz (hle h))
  have hL' := h_level2_nonvanishing L' a b (hle h_abs_bound_3) (hle h2b) (hnot a h_abs_bound_3 ha) (hnot b h2b hb)
    (hnot (a + b) mul_add_mem_lattice hab) z hz
  change weierstrass_discriminant_valuation_height_bounds_5 L' * _ = weierstrass_discriminant_valuation_height_bounds_5 L ^ _
  rw [← hL', pow_succ (weierstrass_discriminant_valuation_height_bounds_5 L) s.card,
    ← Finset.prod_const (b := weierstrass_discriminant_valuation_height_bounds_5 L), ← Finset.prod_congr rfl log_height_bound_2, ← hL]
  simp only [Finset.prod_mul_distrib]
  linear_combination -H_product_rule

end valuation_height_bounds_4
