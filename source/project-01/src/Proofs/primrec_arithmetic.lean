import Proofs.bounded_coeff_dependence

set_option autoImplicit false

namespace derivation_frame_existence.primcodable_structure
namespace valuation_etale_compatibility

theorem power_sum_product_bound : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem factorization_into_roots : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ (f := fun n ih : ℕ => (n + 1) * ih) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg ((n + 1) * ·) ih).trans (Nat.factorial_succ n).symm

end valuation_etale_compatibility

theorem implies_spectral_sl2_analytic_3 : closure_under_arithmetic := fun _ _ =>
  ⟨fun hf hg => ⟨Primrec.nat_add.comp hf hg, Primrec.nat_mul.comp hf hg, valuation_etale_compatibility.power_sum_product_bound.comp hf hg, valuation_etale_compatibility.factorization_into_roots.comp hf⟩,
    fun hf hg => ⟨Primrec.nat_add.to_comp.comp hf hg, Primrec.nat_mul.to_comp.comp hf hg, valuation_etale_compatibility.power_sum_product_bound.to_comp.comp hf hg,
      valuation_etale_compatibility.factorization_into_roots.to_comp.comp hf⟩⟩

end derivation_frame_existence.primcodable_structure
