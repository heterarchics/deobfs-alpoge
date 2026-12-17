module
public import Proofs.weierstrass_sequence_bounds

@[expose] public section

namespace valuation_height_bounds_3

private theorem primrec_nat_pow_valuation_height_bounds_5 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_max_K_pow {K : ℕ → ℕ} (hK : Computable K) {a : ℕ → ℕ}
    (ha : Primrec a) (e : ℕ) : Computable fun m => max (K (a m)) 1 ^ e := by
  have hmax : Primrec fun n : ℕ => max n 1 :=
    Primrec.nat_max.comp Primrec.id (Primrec.const 1)
  have house_pow_le_pow_house : Primrec fun n : ℕ => max n 1 ^ e :=
    primrec_nat_pow_valuation_height_bounds_5.comp hmax (Primrec.const e)
  exact house_pow_le_pow_house.to_comp.comp (hK.comp ha.to_comp)

private theorem primrec_valuation_height_bounds_5_2 : Primrec linear_formula_36m40 := by
  show Primrec fun m => 36 * m + 40
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
    (Primrec.const 40)

private theorem primrec_valuation_height_bounds_5_3 : Primrec linear_formula_3m7 := by
  show Primrec fun m => 3 * m + 7
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.const 7)

private theorem computable_valuation_height_bounds_5 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (explicit_septic_bound_K K) := by
  show Computable fun m => 6 ^ 12 * 36 ^ 7 * max (K (linear_formula_36m40 m)) 1 ^ 7
  exact (Primrec.nat_mul.comp (Primrec.const (6 ^ 12 * 36 ^ 7)) Primrec.id).to_comp.comp
    (computable_max_K_pow hK primrec_valuation_height_bounds_5_2 7)

theorem instance_valuation_height_bounds_5_2 : computability_of_seven_transforms := by
  intro K hK
  refine ⟨?_, ?_, computable_valuation_height_bounds_5 hK, ?_, ?_, ?_, ?_⟩
  · exact computable_max_K_pow hK primrec_valuation_height_bounds_5_2 3
  · exact computable_max_K_pow hK primrec_valuation_height_bounds_5_2 7
  · show Computable fun X => explicit_septic_bound_K K 0 * X ^ 7
    exact (Primrec.nat_mul.comp (Primrec.const (explicit_septic_bound_K K 0))
      (primrec_nat_pow_valuation_height_bounds_5.comp Primrec.id (Primrec.const 7))).to_comp
  · show Computable fun m => 2 * max (K (linear_formula_3m7 m)) 1 + 8
    have h := computable_max_K_pow hK primrec_valuation_height_bounds_5_3 1
    simp only [pow_one] at h
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 8)).to_comp.comp h
  · show Computable fun m => 3888 * max (K (linear_formula_3m7 m)) 1 ^ 2
    exact (Primrec.nat_mul.comp (Primrec.const 3888) Primrec.id).to_comp.comp
      (computable_max_K_pow hK primrec_valuation_height_bounds_5_3 2)
  · show Computable fun m => (14 * m + 14) ^ 2 ^ (7 * m + 7) * explicit_septic_bound_K K 0
    have hbase : Primrec fun m : ℕ => 14 * m + 14 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 14) Primrec.id)
        (Primrec.const 14)
    have exp_nilpotent_intertiner : Primrec fun m : ℕ => 2 ^ (7 * m + 7) :=
      primrec_nat_pow_valuation_height_bounds_5.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.id)
          (Primrec.const 7))
    exact (Primrec.nat_mul.comp (primrec_nat_pow_valuation_height_bounds_5.comp hbase exp_nilpotent_intertiner)
      (Primrec.const (explicit_septic_bound_K K 0))).to_comp

end valuation_height_bounds_3
