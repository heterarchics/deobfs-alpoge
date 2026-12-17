import Proofs.effective_nullstellensatz_induction
import Proofs.prime_ideal_base_change

set_option autoImplicit false

theorem ideal_saturation_main_theorems.F.F_implication : ideal_saturation_main_theorems.F.base_hypotheses_structure → ideal_saturation_main_theorems.F.primality_preserved_under_field_maps := by
  intro o N k k₀ k₁ _ _ _ _ φ₀ φ₁ I h
  obtain ⟨L, _, h_iso_2, ψ₁, e⟩ := field_extension_ideal_transfer.field_pushout_exists φ₀ φ₁
  have p := field_extension_ideal_transfer.up h_iso_2 h
  rw [field_extension_ideal_transfer.mul_mem_pow_subgroup, e, ← field_extension_ideal_transfer.mul_mem_pow_subgroup] at p
  let _ := ψ₁.toAlgebra
  rw [← (o.field N k₁ L (I.map (MvPolynomial.map φ₁))).1]
  exact @Ideal.comap_isPrime _ _ _ _ _ _ _ _ _ p
