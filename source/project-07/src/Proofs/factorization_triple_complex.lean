module

public import Proofs.divisor_triple_upper_half

@[expose] public section

open UpperHalfPlane

noncomputable section

namespace modular_forms_q_expansion

theorem mem_factorization_set_iff {m : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ divisors_antidiagonal_triple_set m ↔ x.1 * x.2.2 = m ∧ m ≠ 0 ∧ x.2.1 < x.2.2 := by
  obtain ⟨a, b, d⟩ := x
  simp only [divisors_antidiagonal_triple_set, Finset.mem_biUnion, Nat.mem_divisorsAntidiagonal, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a', d', ⟨h, hm⟩, b', hb, rfl, rfl, rfl⟩
    exact ⟨h, hm, hb⟩
  · rintro ⟨h, hm, hb⟩
    exact ⟨a, d, ⟨h, hm⟩, b, hb, rfl, rfl, rfl⟩

theorem factorization_triple_to_complex {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ divisors_antidiagonal_triple_set m) (τ : ℍ) :
    (triple_to_upper_half_plane x τ : ℂ) = ((x.1 : ℂ) * τ + x.2.1) / x.2.2 := by
  obtain ⟨h, hm, -⟩ := mem_factorization_set_iff.1 hx
  have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦ hm (by rw [← h, h0, zero_mul])
  have hd : 0 < x.2.2 := Nat.pos_of_ne_zero fun h0 ↦ hm (by rw [← h, h0, mul_zero])
  rw [triple_to_upper_half_plane, ofComplex_apply_of_im_pos]
  rw [Complex.div_natCast_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    coe_im, coe_re, zero_mul, add_zero]
  have := τ.im_pos
  positivity

end modular_forms_q_expansion
