module
public import Proofs.abc_quality_growth_bound

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

private theorem nat_pow_primrec_weierstrass_curve_modular_arithmetic : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem computable_add_height_and_lattice_definitions {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_height_and_lattice_definitions {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_max_of_computable {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => max (f n) (g n) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_pow_height_and_lattice_definitions {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  nat_pow_primrec_weierstrass_curve_modular_arithmetic.to_comp.comp hf hg

private theorem tower_2_pow_computable : Computable tower_2_pow :=
  computable_pow_height_and_lattice_definitions (Computable.const 2)
    (computable_pow_height_and_lattice_definitions (Computable.const 2) (computable_add_height_and_lattice_definitions Computable.id (Computable.const 1)))

private theorem composite_bound_n_computable {K C : ℕ → ℕ} (hK : Computable K)
    (hC : Computable C) : Computable (composite_bound_n K C) := by
  have hs : Computable fun n : ℕ => 80 * n + 79 :=
    computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 80) Computable.id) (Computable.const 79)
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions
    (Computable.const (36 * constant_2_12_3_14)) (tower_2_pow_computable.comp hs)) (hC.comp hs))
    (computable_max_of_computable (Computable.const 1) (hK.comp hs))) (Computable.const (threshold_K K))

private theorem amplified_bound_n_computable {K C : ℕ → ℕ} (hK : Computable K) (hC : Computable C) :
    Computable (amplified_bound_n K C) :=
  computable_mul_height_and_lattice_definitions (composite_bound_n_computable hK hC)
    (computable_add_height_and_lattice_definitions (Computable.const (1 + constant_2_12_3_14 * threshold_K K))
      (computable_mul_height_and_lattice_definitions (Computable.const 36) (computable_add_height_and_lattice_definitions Computable.id (Computable.const 1))))

private theorem bound_with_offset_computable {C : ℕ → ℕ} (hC : Computable C) :
    Computable (bound_with_offset C) :=
  computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 104)
    (computable_pow_height_and_lattice_definitions (tower_2_pow_computable.comp (computable_add_height_and_lattice_definitions
      (computable_mul_height_and_lattice_definitions (Computable.const 3) Computable.id) (Computable.const 2)))
      (Computable.const 3))) (Computable.const 9)) hC

theorem computability_of_derived_sequences_main : computability_of_derived_sequences_abc_discriminant_gcd_2 := by
  intro K C hK hC
  have hS := amplified_bound_n_computable hK hC
  have hN := bound_with_offset_computable hS
  exact ⟨hS, hN, computable_mul_height_and_lattice_definitions (Computable.const 5) (computable_add_height_and_lattice_definitions hS hN),
    computable_add_height_and_lattice_definitions (Computable.const 1044) hS⟩

end valuation_height_bounds_4.abc_discriminant_gcd
