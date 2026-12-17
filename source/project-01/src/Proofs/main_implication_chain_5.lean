import Proofs.equiv_polynomial_axioms
import Proofs.homogeneous_ideal_span
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E
open MvPolynomial
theorem main_implication_chain_four_terms : auxiliary_data_spectral_sl2_analytic → environment_bundle → homogeneous_ideal_nullstellensatz → homogeneous_generation_property_main_implication_chain_5 := by
  intro _ e _
  have c := fun f g a b => (e.closure_under_arithmetic_2 f g).2 a b
  have i : Computable fun σ : ℕ => σ := Computable.id
  have o : Computable fun _ : ℕ => 1 := Computable.const 1
  refine ⟨fun σ => σ * (σ * (σ + 1) + 1) ^ σ + 1, (c _ _ (c _ _ i (c _ _ (c _ _ (c _ _ i (c _ _ i o).1).2.1 o).1 i).2.2.1).2.1 o).1, fun σ N hN k J _ _ G d hG hz m hm f hf => ?_⟩
  refine height_bound_implications.main_conclusion G d (fun j => ⟨(hG j).1, (hG j).2.trans σ.le_succ⟩) σ.succ_pos (fun x x0 h => hz _ (algebraMap k _) x ⟨x0, fun g hg => ?_⟩)
    (fun P => e.prop_holds N _ _ P σ.succ_pos) (lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.mul_le_mul hN ?_)) hm) f hf
  · exact (Ideal.span_le (I := RingHom.ker (aeval (R := k) x))).2 (Set.range_subset_iff.2 h) hg
  · exact (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ hN)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hN)
end ideal_saturation_main_theorems.E
