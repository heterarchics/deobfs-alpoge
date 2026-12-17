module

public import Proofs.diophantine_approx_bounds_2

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

private theorem nat_pow_primrec_gaussian_theta_transformations : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_of_diophantine_approximation_and_torsion_2 : Primrec₂ bound_27_pow_dH_pow_d :=
  nat_pow_primrec_gaussian_theta_transformations.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (nat_pow_primrec_gaussian_theta_transformations.comp (Primrec.const 27) (Primrec.nat_mul.comp Primrec.fst Primrec.snd)))
    Primrec.fst

private theorem primrec_of_diophantine_approximation_and_torsion_3 : Primrec₂ bound_d_times_odd_pow :=
  Primrec.nat_mul.comp Primrec.fst
    (nat_pow_primrec_gaussian_theta_transformations.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))

private theorem primrec_of_diophantine_approximation_and_torsion_4 : Primrec bound_2_pow_1800_times_k_pow_13 :=
  Primrec.nat_mul.comp (Primrec.const _) (nat_pow_primrec_gaussian_theta_transformations.comp Primrec.id (Primrec.const 13))

theorem computability_of_transformations_holds : primitive_recursive_bound := by
  refine ⟨primrec_of_diophantine_approximation_and_torsion_4.to_comp, fun A hA => ?_⟩
  have hI : Computable (linear_transform_A A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 43)
        (hA.comp Computable.id (Computable.const 3599)))
      (Computable.const 3800)
  have hH : Computable₂ (scaled_offset_computation A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 85) Computable.snd)
      (Primrec.nat_mul.to_comp.comp (hI.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
  have hC : Computable₂ (bound_27_pow_composed_with_scaled_offset A) :=
    primrec_of_diophantine_approximation_and_torsion_2.to_comp.comp Computable.fst hH
  exact ⟨hI, hH, hC, primrec_of_diophantine_approximation_and_torsion_3.to_comp.comp Computable.fst hC⟩

end valuation_height_bounds_4.diophantine_approximation_and_torsion
