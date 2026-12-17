import Proofs.equiv_polynomial_axioms
import Proofs.polynomial_coeff_bound
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E
open MvPolynomial

theorem theorem_implication_2 : auxiliary_data_spectral_sl2_analytic → environment_bundle → e_ideal_enumeration_bound := by
  classical
  intro _ e N d K _ _ B symmetry_condition
  obtain ⟨T, t1, t2⟩ := e.h_height_bounds K B symmetry_condition
  obtain ⟨S, s1, s2⟩ := coefficient_bound_arithmetic_2.fiber_card N d T (t2 0 (Height.logHeight₁_zero.le.trans (zero_le_one.trans symmetry_condition)))
  refine ⟨(S.image saturation_2).filter fun J => ∃ G : Set (exponential_map_posdef N K), (∀ f, f ∈ J ↔ truncation_cone_approximation (Ideal.span G) f) ∧
    ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B, ?_, fun J => Finset.mem_filter.trans (and_iff_right_of_imp fun ⟨G, g1, g2⟩ =>
      Finset.mem_image.2 ⟨_, s2 G fun f m => ⟨(g2 f m).1, fun α => t2 _ ((g2 f m).2 α)⟩, Ideal.ext fun f => (g1 f).symm⟩)⟩
  refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_image_le.trans s1))).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end ideal_saturation_main_theorems.E
