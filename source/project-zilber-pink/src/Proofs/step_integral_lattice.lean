module

public import Proofs.step_function_integration_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L}

theorem step_integral_eq_f {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : degree_integral_orthogonal_pair_lattice_steps χ (lift_equiv S) = χ S := by
  have e1 : EqOn (fun a => χ ((lift_equiv S).step a)) ((Ioc 0 1).indicator fun _ => χ S) (Ioi 0) :=
    fun a (ha : 0 < a) => by by_cases h : a ≤ 1 <;> simp [indicator_step_value, indicator, ha, ha.not_ge, h, h₀]
  have e2 : ∫ a in Iic (0:ℝ), (χ ((lift_equiv S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [step_eq_top_when_a_nonpos S ha, sub_self]
  rw [degree_integral_orthogonal_pair_lattice_steps, e2, setIntegral_congr_fun measurableSet_Ioi e1,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
  simp

theorem step_integral_map_commute {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (χ : L' → ℝ) (x : step_function_structure_entropy_decomposition_determinant L) :
    degree_integral_orthogonal_pair_lattice_steps χ (map_step_function f boolean_component_weight ht x) = degree_integral_orthogonal_pair_lattice_steps (fun S => χ (f S)) x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, map_step_eq_apply, ht]

theorem step_range_finite_preserved {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (hx : (range x.step).Finite) : (range (map_step_function f boolean_component_weight ht x).step).Finite :=
  (hx.image f).subset <| range_subset_iff.2 fun a =>
    ⟨_, mem_range_self a, (map_step_eq_apply f boolean_component_weight ht x a).symm⟩

variable (hx : (range x.step).Finite)
include hx

private theorem composition_of_step_function_is_measurable (χ : L → ℝ) : Measurable fun a => χ (x.step a) := by
  intro t _
  have e : (fun a => χ (x.step a)) ⁻¹' t = ⋃ v ∈ {v ∈ range x.step | χ v ∈ t}, x.step ⁻¹' {v} := by
    ext a
    simp
  exact e ▸ (hx.subset (sep_subset _ _)).measurableSet_biUnion fun v _ =>
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem step_composition_integrable_on_finite_set (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  obtain ⟨M, hM⟩ := (hx.image fun v => ‖χ v‖).bddAbove
  exact Measure.integrableOn_of_bounded hs (composition_of_step_function_is_measurable hx χ).aestronglyMeasurable
    (M := M) (Eventually.of_forall fun a => hM ⟨_, mem_range_self a, rfl⟩)

theorem step_composition_integrable_on_positive_ray {χ : L → ℝ} (h₀ : χ ⊥ = 0) :
    IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := finite_range_step_has_bounded_variation hx
  exact (step_composition_integrable_on_finite_set hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun a ⟨ha, h⟩ => by
      rw [hR.high a (not_le.1 fun h' => h ⟨ha, h'⟩), h₀]

theorem integrable_on_step_minus_top (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := finite_range_step_has_bounded_variation hx
  exact (step_composition_integrable_on_finite_set hx (fun S => χ S - χ ⊤) (s := Ioc (-(R:ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ⟨ha, h⟩ => by
      rw [hR.low a (not_lt.1 fun h' => h ⟨h', ha⟩), sub_self]

private theorem integral_add_orthogonal_pair_lattice_steps {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    degree_integral_orthogonal_pair_lattice_steps (fun S => χ S + ψ S) x = degree_integral_orthogonal_pair_lattice_steps χ x + degree_integral_orthogonal_pair_lattice_steps ψ x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, add_sub_add_comm]
  rw [integral_add (step_composition_integrable_on_positive_ray hx h₀) (step_composition_integrable_on_positive_ray hx h₀'),
    integral_add (integrable_on_step_minus_top hx χ) (integrable_on_step_minus_top hx ψ)]
  ring

theorem integral_sub_orthogonal_pair_lattice_steps_3 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    degree_integral_orthogonal_pair_lattice_steps (fun S => χ S - ψ S) x = degree_integral_orthogonal_pair_lattice_steps χ x - degree_integral_orthogonal_pair_lattice_steps ψ x := by
  rw [eq_sub_iff_add_eq, ← integral_add_orthogonal_pair_lattice_steps hx (by simp [h₀, h₀']) h₀']
  simp

theorem integral_finset_sum_orthogonal_pair_lattice_steps_3 {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    degree_integral_orthogonal_pair_lattice_steps (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, degree_integral_orthogonal_pair_lattice_steps (χ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degree_integral_orthogonal_pair_lattice_steps]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    exact integral_add_orthogonal_pair_lattice_steps hx (h₀ i) (by simp [h₀])

theorem integral_eq_integral_step {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    degree_integral_orthogonal_pair_lattice_steps χ x = ∫ a, χ (x.step a) := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, h₁, sub_zero]
  rw [add_comm]
  exact intervalIntegral.integral_Iic_add_Ioi (by simpa [h₁] using integrable_on_step_minus_top hx χ)
    (step_composition_integrable_on_positive_ray hx h₀)

theorem integral_mono_orthogonal_pair_lattice_steps {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : degree_integral_orthogonal_pair_lattice_steps χ x ≤ degree_integral_orthogonal_pair_lattice_steps ψ x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, ← h₁]
  exact add_le_add
    (setIntegral_mono (step_composition_integrable_on_positive_ray hx h₀) (step_composition_integrable_on_positive_ray hx h₀') le)
    (setIntegral_mono (integrable_on_step_minus_top hx χ) (h₁ ▸ integrable_on_step_minus_top hx ψ)
      fun a => sub_le_sub_right (le a) _)

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
