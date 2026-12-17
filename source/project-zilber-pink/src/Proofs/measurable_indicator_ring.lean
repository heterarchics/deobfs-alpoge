module

public import Proofs.measurable_function_basics

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.periodic_function_ring
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def setRingFromFunctions {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem span_closed_under_mul_periodic_function_ring_3 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    {f g : X → K} (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) :
    f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  exact Submodule.span_mono (Set.mul_subset_iff.2 mul) h

theorem generated_set_is_ring {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (setRingFromFunctions S) := by
  classical
  refine ⟨?_, fun E F hE hF => ?_, fun E F hE hF => ?_⟩
  · simp only [setRingFromFunctions, Set.mem_setOf_eq, Set.indicator_empty]
    exact zero_mem _
  · have h : (E ∪ F).indicator (1 : X → K) =
        E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext a; by_cases ha : a ∈ E <;> by_cases hb : a ∈ F <;> simp [ha, hb]
    simp only [setRingFromFunctions, Set.mem_setOf_eq] at hE hF ⊢
    rw [h]
    exact sub_mem (add_mem hE hF) (span_closed_under_mul_periodic_function_ring_3 mul hE hF)
  · have h : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext a; by_cases ha : a ∈ E <;> by_cases hb : a ∈ F <;> simp [ha, hb]
    simp only [setRingFromFunctions, Set.mem_setOf_eq] at hE hF ⊢
    rw [h]
    exact sub_mem hE (span_closed_under_mul_periodic_function_ring_3 mul hE hF)

variable {C : measure_cell_structure X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem span_preserves_properties {S : Set (X → K)} (simp : ∀ f ∈ S, countably_valued_measurable f)
    (sh : ∀ f ∈ S, good_shift_structure (simple_func_integral C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : countably_valued_measurable f ∧ good_shift_structure (simple_func_integral C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h : simple_func_integral C (0 : X → K) = 0 := by
      simpa using simple_func_integral_smul_module_map_teichmuller_3 (C := C) (0 : K) (countably_valued_measurable.const (X := X) (0 : K))
    exact ⟨.const 0, h ▸ good_shift_structure.integrable_zero_2⟩
  | add f g _ _ hf hg =>
    exact ⟨hf.1.map₂ hg.1 (· + ·), (integral_add_module_map_teichmuller hf.1 hg.1).symm ▸ hf.2.add hg.2⟩
  | smul a f _ hf => exact ⟨hf.1.map (a * ·), (simple_func_integral_smul_module_map_teichmuller_3 a hf.1).symm ▸ hf.2.smul a⟩

theorem measurable_composition_property {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, countably_valued_measurable f) (sh : ∀ f ∈ S, good_shift_structure (simple_func_integral C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (setRingFromFunctions S)] r) {g : Y → K} (hg : countably_valued_measurable g) :
    good_shift_structure (simple_func_integral C (g ∘ r)) x y c := by
  refine approximation_by_set_ring (generated_set_is_ring mul) ?_ (fun E hE => ?_)
    (fun E hE => (span_preserves_properties simp sh hE).2) (hg.finsupp_of_tuple.mono (Set.range_comp_subset_range r g))
    fun k => hr (hg.measurable_coe_x k)
  · simp only [setRingFromFunctions, Set.mem_setOf_eq, Set.indicator_univ]
    exact Submodule.subset_span one
  · convert (span_preserves_properties simp sh hE).1.measurable_coe_x 1 using 1
    ext a; by_cases ha : a ∈ E <;> simp [ha]

theorem measurable_from_indicators {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) :
    Measurable[.generateFrom (setRingFromFunctions S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem unit_inverse_lift {f : X → Kˣ} (hf : countably_valued_measurable f) {u : (weighted_family M)ˣ} (hu : u.1 = simple_func_integral C fun a => f a) :
    u⁻¹.1 = simple_func_integral C fun a => ((f a)⁻¹ : Kˣ) :=
  Units.inv_eq_of_mul_eq_one_right <| by
    rw [hu, ← integral_mul_module_map_teichmuller (hf.map Units.val) (hf.map fun k : Kˣ => ((k⁻¹ : Kˣ) : K))]
    exact (congrArg (simple_func_integral C) (funext fun a => (f a).mul_inv)).trans integral_one_module_map_teichmuller

theorem floor_function_measurable (p D : ℕ) : Measurable (floor_scaled_power_filtration_pair_tov_chain p D) := (measurable_id.mul_const _).floor

theorem is_simple_periodic_function_ring (p D : ℕ) : countably_valued_measurable (floor_scaled_power_filtration_pair_tov_chain p D) := .measurable_int_valued (floor_function_measurable p D)

theorem shift_by_one {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    floor_scaled_power_filtration_pair_tov_chain p D (a + 1 / (p : ℝ) ^ D) = floor_scaled_power_filtration_pair_tov_chain p D a + 1 := by
  unfold floor_scaled_power_filtration_pair_tov_chain
  rw [add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def truncated_composition_in_kernel (p D : ℕ) (a : ℝ) : ℝ := a - floor_scaled_power_filtration_pair_tov_chain p D a * (1 / (p : ℝ) ^ D)

theorem measurable_periodic_function_ring (p D : ℕ) : Measurable (truncated_composition_in_kernel p D) :=
  measurable_id.sub
    (((measurable_of_countable ((↑) : ℤ → ℝ)).comp (floor_function_measurable p D)).mul_const _)

theorem periodic_x (p D : ℕ) : Function.Periodic (truncated_composition_in_kernel p D) (1 / (p : ℝ) ^ D) := fun a => by
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · simp only [truncated_composition_in_kernel, shift_by_one hp]
    push_cast
    ring

theorem periodic_f_invariant_under {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D))
    (a : ℝ) : f (truncated_composition_in_kernel p D a) = f a :=
  hf.sub_int_mul_eq _

end entropy_decomposition_determinant.module_map_teichmuller.periodic_function_ring
