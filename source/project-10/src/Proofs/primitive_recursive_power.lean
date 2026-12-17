module
public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem nat_pow_primrec_weierstrass_curve_modular_arithmetic : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem linear_3n_plus_2_primrec : Primrec fun n : ℕ => 3 * n + 2 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const 2)

private theorem primrec_weierstrass_curve_modular_arithmetic_2 : Primrec tower_2_pow :=
  nat_pow_primrec_weierstrass_curve_modular_arithmetic.comp (Primrec.const 2) (nat_pow_primrec_weierstrass_curve_modular_arithmetic.comp (Primrec.const 2) Primrec.succ)

private theorem primrec_weierstrass_curve_modular_arithmetic_3 : Primrec cubic_tower_bound :=
  Primrec.nat_mul.comp (Primrec.const 104)
    (nat_pow_primrec_weierstrass_curve_modular_arithmetic.comp (primrec_weierstrass_curve_modular_arithmetic_2.comp linear_3n_plus_2_primrec) (Primrec.const 3))

private theorem pair_of_computable_is_computable {C₁ C₂ : ℕ → ℕ} (h₁ : Computable C₁)
    (h₂ : Computable C₂) : Computable (global_bound_expression C₁ C₂) := by
  have hs := linear_3n_plus_2_primrec.to_comp
  have hω : Computable fun n => tower_2_pow (3 * n + 2) ^ 2 :=
    (nat_pow_primrec_weierstrass_curve_modular_arithmetic.comp (primrec_weierstrass_curve_modular_arithmetic_2.comp linear_3n_plus_2_primrec)
      (Primrec.const 2)).to_comp
  have ht : Computable fun n => weighted_count_bound C₁ C₂ (3 * n + 2) :=
    Primrec.nat_add.to_comp.comp
      ((Primrec.nat_mul.comp (Primrec.const 2)
        (primrec_weierstrass_curve_modular_arithmetic_3.comp linear_3n_plus_2_primrec)).to_comp)
      (Primrec.nat_mul.to_comp.comp (Computable.const 8)
        (Primrec.nat_add.to_comp.comp (h₁.comp hs) (h₂.comp hs)))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const (48 + 2 * constant_six_seventeen_three_twentyforty))
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 9) hω) ht))
    primrec_weierstrass_curve_modular_arithmetic_3.to_comp) h₁

theorem opaque_prop_implication_i_holds : prop_implication_computability := by
  intro hc K C hK hC
  obtain ⟨hS, hN, -⟩ := hc K C hK hC
  exact pair_of_computable_is_computable hS hN

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
