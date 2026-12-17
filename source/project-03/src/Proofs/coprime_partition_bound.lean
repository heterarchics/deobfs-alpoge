module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure

private theorem coprime_step_inequality (a b v : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    padic_definable_families a b v + 1 ≤ padic_definable_families a b (v + a * b) := by
  obtain ⟨k, h_k_exists, hka, diophantine_approximation_property_holds_integral_extension_auto⟩ : ∃ k, k < a * b ∧ k ≡ 0 [MOD a] ∧ k ≡ v [MOD b] :=
    ⟨_, Nat.chineseRemainder_lt_mul hab 0 v ha.ne' hb.ne', (Nat.chineseRemainder hab 0 v).2⟩
  have a_prime_plus_two_le_k : k % a = 0 := by simpa [Nat.ModEq] using hka
  have h_pow_mul_bound : k % b = v % b := diophantine_approximation_property_holds_integral_extension_auto
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ : ∃ i0, a * i0 = k := ⟨k / a, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero a_prime_plus_two_le_k)⟩
  obtain ⟨ring_int_embedding, hj0⟩ : b ∣ v + a * b - k :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.add_mul_mod_self_right]; exact h_pow_mul_bound.symm))
  have hib : i0 < b := by
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul (le_refl a) hc
    omega
  have hb1 : b ≤ a * b := by nlinarith
  have hj1 : ring_int_embedding ≤ b * ring_int_embedding := by nlinarith
  let S : ℕ → Finset (ℕ × ℕ) := fun w =>
    (Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q => a * q.1 + b * q.2 = w
  show (S v).card + 1 ≤ (S (v + a * b)).card
  have hinj : Function.Injective (fun q : ℕ × ℕ => (q.1 + b, q.2)) := by
    intro q r h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  have hsub : (S v).image (fun q : ℕ × ℕ => (q.1 + b, q.2)) ⊆ S (v + a * b) := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hr ⊢
    have e1 : a * (r.1 + b) = a * r.1 + a * b := mul_add _ _ _
    have e2 : r.1 ≤ a * r.1 := by nlinarith
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hnew : (i0, ring_int_embedding) ∈ S (v + a * b) := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hnot : (i0, ring_int_embedding) ∉ (S v).image (fun q : ℕ × ℕ => (q.1 + b, q.2)) := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨r, _, hr⟩ := h
    have := congrArg Prod.fst hr
    simp only at this
    omega
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨(i0, ring_int_embedding), hnew, hnot⟩)
  rw [Finset.card_image_of_injective _ hinj] at hlt
  exact hlt

theorem main_result_87 : weight_bound_inequality_weighted_homogeneity_frobenius_approximation := by
  intro a b w ha hb hab
  refine Nat.strong_induction_on w ?_
  intro w ih
  have e0 : a * b * (padic_definable_families a b w + 1) = a * b * padic_definable_families a b w + a * b := by ring
  by_cases hw : w < a * b
  · omega
  · push_neg at hw
    obtain ⟨v, rfl⟩ : ∃ v, w = v + a * b := ⟨w - a * b, by omega⟩
    have hpos : 0 < a * b := Nat.mul_pos ha hb
    have h1 := ih v (by omega)
    have h2 := coprime_step_inequality a b v ha hb hab
    have h3 : a * b * (padic_definable_families a b v + 1 + 1) ≤ a * b * (padic_definable_families a b (v + a * b) + 1) :=
      Nat.mul_le_mul (le_refl _) (by omega)
    have h4 : a * b * (padic_definable_families a b v + 1 + 1) = a * b * (padic_definable_families a b v + 1) + a * b := by ring
    omega

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
