module
public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

private lemma padic_int_dvd_iff_zmod_zero {p : ℕ} [Fact p.Prime] (y : ℤ_[p]) :
    (p : ℤ_[p]) ∣ y ↔ PadicInt.toZMod y = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private lemma quadratic_root_mod_p {p : ℕ} [Fact p.Prime] (a b c : ZMod p) (ha : a ≠ 0)
    (hd : b ^ 2 - 4 * a * c = 0) :
    ∃ x : ZMod p, 2 * a * x + b = 0 ∧ a * x ^ 2 + b * x + c = 0 := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨c, ?_⟩
    decide +revert
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  have h_abs_bound_2 : 2 * a ≠ 0 := mul_ne_zero h2 ha
  refine ⟨-b / (2 * a), by field_simp; ring, ?_⟩
  have bounded_integral_power_and_root : 2 * a * (-b / (2 * a)) + b = 0 := by field_simp; ring
  have key : 4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) =
      (2 * a * (-b / (2 * a)) + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  rw [bounded_integral_power_and_root, hd] at key
  have inv_k_sq_cancel : 4 * a ≠ 0 := by
    rw [show (4 : ZMod p) * a = 2 * (2 * a) by ring]
    exact mul_ne_zero h2 h_abs_bound_2
  simpa [inv_k_sq_cancel] using key

theorem quadratic_congruence_root_exists_holds : quadratic_congruence_root_exists := by
  intro p _ a b c ha hd
  simp only [padic_int_dvd_iff_zmod_zero, map_sub, map_mul, map_pow, map_add,
    map_ofNat] at ha hd ⊢
  obtain ⟨x, h1, h2⟩ := quadratic_root_mod_p _ _ _ ha hd
  obtain ⟨y, rfl⟩ := ZMod.ringHom_surjective PadicInt.toZMod x
  exact ⟨y, h1, h2⟩

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
