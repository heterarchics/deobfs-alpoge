module
public import Proofs.gowers_sphere_energy_bounds

@[expose] public section

namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

private lemma ite_le_of_implies {P Q : Prop} [Decidable P] [Decidable Q] {t : ℝ} (ht : 0 ≤ t) (h : P → Q) :
    (if P then t else 0) ≤ if Q then t else 0 := by
  split_ifs with hP hQ
  · exact le_rfl
  · exact absurd (h hP) hQ
  · exact ht
  · exact le_rfl

private lemma ite_or_le_sum {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} {_ : Decidable (P ∨ Q)} {t : ℝ} (ht : 0 ≤ t) :
    (if P ∨ Q then t else 0) ≤ (if P then t else 0) + if Q then t else 0 := by
  split_ifs <;> simp_all

theorem gowers_count_monotonicity_subadditivity_main : gowers_count_monotonicity_and_subadditivity := by
  classical
  intro d n R S a
  refine ⟨fun h => ?_, ?_, ?_⟩
  · unfold quadruple_sum_with_relation
    refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun x₃ _ =>
      Finset.sum_le_sum fun x₄ _ => ite_le_of_implies (by positivity) (h x₁ x₂ x₃ x₄)
  · unfold quadruple_sum_with_relation
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun x₃ _ =>
      Finset.sum_le_sum fun x₄ _ => ite_or_le_sum (by positivity)
  · unfold quadruple_sum_with_relation
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
    rw [mul_right_comm (‖a x₁‖) (‖a x₃‖) (‖a x₂‖)]

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
