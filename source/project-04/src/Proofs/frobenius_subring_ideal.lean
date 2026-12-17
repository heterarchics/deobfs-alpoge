module
public import Proofs.qexp_companion_eisenstein

@[expose] public section
namespace valuation_height_bounds_4



variable {p l : ℕ} [Fact p.Prime] {σ : ℂ ≃+* ℂ}

private lemma frobenius_expansion_in_subring {S : Subring ℂ} (hl : l.Prime) {a b : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) : ∃ r ∈ S, (a + b) ^ l = a ^ l + b ^ l + l * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl (⟨a, ha⟩ : S) ⟨b, hb⟩
  refine ⟨a * b * r, S.mul_mem (S.mul_mem ha hb) r.2, ?_⟩
  have h := congrArg Subtype.val hr
  push_cast at h
  rw [h]
  ring

private lemma std_add_char_zmod_equals_complex_embedding : std_add_char_zmod p = (ZMod.stdAddChar (1 : ZMod p) : ℂ) := rfl


theorem sigma_frobenius_minus_power_in_ideal (hl : l.Prime) (hσ : σ (std_add_char_zmod p) = std_add_char_zmod p ^ l) {c : ℂ}
    (hc : c ∈ cyclotomic_subring p) : σ c - c ^ l ∈ scalar_mul_add_subgroup (cyclotomic_subring p) l := by
  set R := cyclotomic_subring p
  have h_last_bound_2 : l ≠ 0 := hl.ne_zero
  suffices h : ∃ r ∈ R, σ c = c ^ l + l * r by
    obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, by rw [h]; ring⟩
  induction hc using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, R.zero_mem, by rw [← std_add_char_zmod_equals_complex_embedding, hσ]; ring⟩
  | zero => exact ⟨0, R.zero_mem, by simp [h_last_bound_2]⟩
  | one => exact ⟨0, R.zero_mem, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨r, hr, hr'⟩ := ihx
    obtain ⟨s, hs, hs'⟩ := ihy
    obtain ⟨t, ht, ht'⟩ := frobenius_expansion_in_subring hl hx hy
    refine ⟨r + s - t, R.sub_mem (R.add_mem hr hs) ht, ?_⟩
    rw [map_add, hr', hs', ht']
    ring
  | neg x hx ihx =>
    obtain ⟨r, hr, hr'⟩ := ihx
    obtain ⟨t, ht, ht'⟩ := frobenius_expansion_in_subring hl hx (R.neg_mem hx)
    refine ⟨t - r, R.sub_mem ht hr, ?_⟩
    rw [add_neg_cancel, zero_pow h_last_bound_2] at ht'
    rw [map_neg, hr']
    linear_combination ht'
  | mul x y hx hy ihx ihy =>
    obtain ⟨r, hr, hr'⟩ := ihx
    obtain ⟨s, hs, hs'⟩ := ihy
    refine ⟨r * y ^ l + s * x ^ l + l * r * s, ?_, ?_⟩
    · refine R.add_mem (R.add_mem (R.mul_mem hr (R.pow_mem hy _))
        (R.mul_mem hs (R.pow_mem hx _))) (R.mul_mem (R.mul_mem ?_ hr) hs)
      exact natCast_mem R l
    · rw [map_mul, hr', hs']
      ring

end valuation_height_bounds_4
