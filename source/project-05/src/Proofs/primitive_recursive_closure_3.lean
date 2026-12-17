module
public import Proofs.elliptic_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

private theorem primrec_exponentiation : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_add_valuation_height_bounds_5 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

private theorem primrec_mul_valuation_height_bounds_5 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

private theorem primrec_pow_valuation_height_bounds_5_2 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  primrec_exponentiation.comp hf hg

private theorem primrec_max {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => max (f a) (g a) :=
  Primrec.nat_max.comp hf hg

private theorem primrec_of_opaque_6 : Primrec linear_in_K := by
  show Primrec fun K => 7 * K + 160
  exact primrec_add_valuation_height_bounds_5 (primrec_mul_valuation_height_bounds_5 (Primrec.const _) Primrec.id) (Primrec.const _)

private theorem primrec_of_opaque_3 : Primrec multiplicity_bound_valuation_height_bounds_5 := by
  show Primrec fun K => 2 * euler_phi_value * linear_in_K K
  exact primrec_mul_valuation_height_bounds_5 (Primrec.const _) primrec_of_opaque_6

private theorem primrec_of_opaque_4 : Primrec exponential_in_H := by
  show Primrec fun H => 7 * 9 ^ H
  exact primrec_mul_valuation_height_bounds_5 (Primrec.const _) (primrec_pow_valuation_height_bounds_5_2 (Primrec.const _) Primrec.id)

private theorem primrec_of_opaque_2 : Primrec composite_bound_K := by
  show Primrec fun K => (exponential_in_H (1 + base_exponent_eight * multiplicity_bound_valuation_height_bounds_5 K) + 1) ^ 2 *
    (multiplicity_bound_valuation_height_bounds_5 K + 1)
  exact primrec_mul_valuation_height_bounds_5
    (primrec_pow_valuation_height_bounds_5_2 (primrec_add_valuation_height_bounds_5 (primrec_of_opaque_4.comp (primrec_add_valuation_height_bounds_5 (Primrec.const _)
      (primrec_mul_valuation_height_bounds_5 (Primrec.const _) primrec_of_opaque_3))) (Primrec.const _))
      (Primrec.const _))
    (primrec_add_valuation_height_bounds_5 primrec_of_opaque_3 (Primrec.const _))

private theorem primrec_of_opaque_8 : Primrec combined_bound_valuation_height_bounds_5_2 := by
  show Primrec fun K => max scaled_sum_bound_valuation_height_bounds_5 (composite_bound_K K)
  exact primrec_max (Primrec.const _) primrec_of_opaque_2

private theorem primrec_of_opaque : Primrec scaled_power_bound_valuation_height_bounds_5 := by
  show Primrec fun K => 20 * 4 ^ (base_exponent_param - 1) * linear_in_K K
  exact primrec_mul_valuation_height_bounds_5 (Primrec.const _) primrec_of_opaque_6

private theorem primrec_of_opaque_7 : Primrec combined_bound_valuation_height_bounds_5_3 := by
  unfold combined_bound_valuation_height_bounds_5_3
  exact primrec_max (Primrec.const _)
    (primrec_of_opaque_4.comp (primrec_mul_valuation_height_bounds_5 (Primrec.const _) primrec_of_opaque))

private theorem primrec_of_opaque_5 : Primrec quadratic_bound_valuation_height_bounds_5 := by
  show Primrec fun K => 2 * ((combined_bound_valuation_height_bounds_5_3 K + 1) * (combined_bound_valuation_height_bounds_5_3 K + 1) *
    (2 * 4 ^ combined_bound_valuation_height_bounds_5_3 K)) + 1
  have h₁ : Primrec fun K => combined_bound_valuation_height_bounds_5_3 K + 1 :=
    primrec_add_valuation_height_bounds_5 primrec_of_opaque_7 (Primrec.const _)
  exact primrec_add_valuation_height_bounds_5 (primrec_mul_valuation_height_bounds_5 (Primrec.const _) (primrec_mul_valuation_height_bounds_5 (primrec_mul_valuation_height_bounds_5 h₁ h₁)
    (primrec_mul_valuation_height_bounds_5 (Primrec.const _) (primrec_pow_valuation_height_bounds_5_2 (Primrec.const _)
      primrec_of_opaque_7)))) (Primrec.const _)

private theorem primrec2_of_opaque : Primrec₂ final_bound_valuation_height_bounds_5_4 := by
  show Primrec fun p : ℕ × ℕ => max (4 * (p.2 + base_exponent_eight) * combined_bound_valuation_height_bounds_5_2 p.1 + 1)
    (quadratic_bound_valuation_height_bounds_5 p.1 ^ 2)
  exact primrec_max
    (primrec_add_valuation_height_bounds_5 (primrec_mul_valuation_height_bounds_5 (primrec_mul_valuation_height_bounds_5 (Primrec.const _)
      (primrec_add_valuation_height_bounds_5 Primrec.snd (Primrec.const _))) (primrec_of_opaque_8.comp Primrec.fst))
      (Primrec.const _))
    (primrec_pow_valuation_height_bounds_5_2 (primrec_of_opaque_5.comp Primrec.fst) (Primrec.const _))

theorem computability_bundle_holds : computability_bundle_proposition :=
  ⟨primrec_of_opaque_8.to_comp, primrec_of_opaque_7.to_comp,
    primrec_of_opaque_5.to_comp, primrec2_of_opaque.to_comp⟩

end valuation_height_bounds_4
