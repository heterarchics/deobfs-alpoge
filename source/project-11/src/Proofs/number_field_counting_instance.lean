import Proofs.number_field_counting_bounds_3
import Proofs.class_group_torsion_generators

section

noncomputable section
open NumberField Module malle_conjecture_number_field_counting

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2

theorem main_theorem_instance_number_field_counting_bounds_2 : prop_number_field_counting_bounds_2_6 := by
  intro C hC d l g hl K _ _ hd
  classical
  have hm : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hbound := hC d l g hl K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (valuation_radical_condition.galois_discriminant_divisibility.class_group_torsion_generators.gen l c)) hd hm
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using valuation_radical_condition.galois_discriminant_divisibility.class_group_torsion_generators.gen_l_nonzero l c,
        valuation_radical_condition.galois_discriminant_divisibility.class_group_torsion_generators.gen_l_satisfies_predicate _ l c⟩)
    (fun i j h => valuation_radical_condition.galois_discriminant_divisibility.class_group_torsion_generators.gen_l_ratio_lth_power_implies_equal l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
