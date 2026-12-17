module

public import Proofs.step_function_copair_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L}

theorem integral_of_bottom_zero_eq_eval {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : degree_integral_orthogonal_pair_lattice_steps χ (is_unit_of_is_unit_submodule S) = χ S := by
  have pos : ∫ a in Ioi (0 : ℝ), χ ((is_unit_of_is_unit_submodule S).step a) = ∫ _ in Ioc (0 : ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · rw [scaling_step_eq_bot_gt_one S (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
    · rw [scaling_step_eq_self_unit S ha.1 ha.2]
  have neg : ∫ a in Iic (0 : ℝ), (χ ((is_unit_of_is_unit_submodule S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [scaling_step_eq_top_nonpos S ha, sub_self]
  rw [degree_integral_orthogonal_pair_lattice_steps, pos, neg]
  simp

theorem integral_map_compat {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (χ : L' → ℝ) (x : step_function_structure_entropy_decomposition_determinant L) : degree_integral_orthogonal_pair_lattice_steps χ (ball_map f boolean_component_weight ht x) = degree_integral_orthogonal_pair_lattice_steps (fun S => χ (f S)) x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, map_step_eq_apply, ht]

theorem integral_finite_step_preserved {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (hx : (range x.step).Finite) : (range (ball_map f boolean_component_weight ht x).step).Finite :=
  (hx.image f).subset (range_subset_iff.2 fun a => mem_image_of_mem f (mem_range_self a))

variable (hx : (range x.step).Finite)
include hx

theorem integrable_on_finite_measure_set (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  classical
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset, (x.step ⁻¹' {S}).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a) (fun S _ hS => indicator_of_notMem (fun h => hS h.symm) _) (by simp),
      indicator_of_mem (by exact rfl)]
  rw [split]
  exact integrable_finsetSum _ fun S _ => (integrableOn_const hs).indicator
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrable_on_positive_reals_orthogonal_pair_lattice_steps_3 {χ : L → ℝ} (h₀ : χ ⊥ = 0) : IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := exists_bounded_radius hx
  refine (integrable_on_finite_measure_set hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun a ha => ?_
  rw [hR.high a (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]

theorem integrable_on_negative_reals (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := exists_bounded_radius hx
  refine (integrable_on_finite_measure_set hx (fun S => χ S - χ ⊤) (s := Ioc (-(R : ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ha => ?_
  rw [hR.low a (not_lt.1 fun h => ha.2 ⟨h, ha.1⟩), sub_self]

theorem integral_sub_orthogonal_pair_lattice_steps_2 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    degree_integral_orthogonal_pair_lattice_steps (fun S => χ S - ψ S) x = degree_integral_orthogonal_pair_lattice_steps χ x - degree_integral_orthogonal_pair_lattice_steps ψ x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, sub_sub_sub_comm (χ _) (ψ _) (χ ⊤)]
  rw [integral_sub (integrable_on_positive_reals_orthogonal_pair_lattice_steps_3 hx h₀) (integrable_on_positive_reals_orthogonal_pair_lattice_steps_3 hx h₀'),
    integral_sub (integrable_on_negative_reals hx χ) (integrable_on_negative_reals hx ψ)]
  ring

theorem integral_finset_sum_orthogonal_pair_lattice_steps_2 {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    degree_integral_orthogonal_pair_lattice_steps (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, degree_integral_orthogonal_pair_lattice_steps (χ i) x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => integrable_on_positive_reals_orthogonal_pair_lattice_steps_3 hx (h₀ i),
    integral_finsetSum _ fun i _ => integrable_on_negative_reals hx (χ i)]

theorem integral_eq_lebesgue_integral {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) : degree_integral_orthogonal_pair_lattice_steps χ x = ∫ a, χ (x.step a) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (step_function_integrable_orthogonal_pair_lattice_steps_2 hx χ h₀ h₁), compl_Ioi, degree_integral_orthogonal_pair_lattice_steps]
  simp only [h₁, sub_zero]

theorem integral_monotonicity_orthogonal_pair_lattice_steps {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : degree_integral_orthogonal_pair_lattice_steps χ x ≤ degree_integral_orthogonal_pair_lattice_steps ψ x := by
  rw [← sub_nonneg, ← integral_sub_orthogonal_pair_lattice_steps_2 hx h₀' h₀, integral_eq_lebesgue_integral hx (by rw [h₀, h₀', sub_zero]) (by rw [h₁, sub_self])]
  exact integral_nonneg fun a => sub_nonneg.2 (le a)

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
