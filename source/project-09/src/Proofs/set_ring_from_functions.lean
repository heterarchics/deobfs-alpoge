module

public import Proofs.simple_func_measurable

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.periodic_function_ring
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def setRingFromFunctions {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem span_closed_under_mul_periodic_function_ring_2 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) {f g : X → K}
    (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) : f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul a ha b hb

theorem setRingFromFunctions_is_set_ring {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (setRingFromFunctions S) where
  empty_mem := by
    show _ ∈ Submodule.span K S
    rw [Set.indicator_empty]
    exact Submodule.zero_mem _
  union_mem := by
    intro E F hE hF
    have e : (E ∪ F).indicator (1 : X → K) = E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hE hF) (span_closed_under_mul_periodic_function_ring_2 mul hE hF)
  sdiff_mem := by
    intro E F hE hF
    have e : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ hE (span_closed_under_mul_periodic_function_ring_2 mul hE hF)

variable {C : measure_cell_structure X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem simpson_and_support_from_span {S : Set (X → K)} (simp : ∀ f ∈ S, countably_valued_measurable f) (sh : ∀ f ∈ S, good_shift_structure (simple_func_integral C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : countably_valued_measurable f ∧ good_shift_structure (simple_func_integral C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h0 : countably_valued_measurable (0 : X → K) := countably_valued_measurable.const 0
    refine ⟨h0, ?_⟩
    have : simple_func_integral C (0 : X → K) = 0 := by simpa using simple_func_integral_smul_module_map_teichmuller_2 (C := C) (0 : K) h0
    rw [this]
    exact good_shift_structure.zero_2
  | add f g _ _ hf hg =>
    refine ⟨hf.1.map₂ hg.1 (· + ·), ?_⟩
    rw [simple_func_integral_add hf.1 hg.1]
    exact hf.2.add hg.2
  | smul a f _ hf =>
    refine ⟨hf.1.map (a • ·), ?_⟩
    rw [simple_func_integral_smul_module_map_teichmuller_2 a hf.1]
    exact hf.2.smul a

theorem simpson_and_support_composition {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, countably_valued_measurable f) (sh : ∀ f ∈ S, good_shift_structure (simple_func_integral C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (setRingFromFunctions S)] r) {g : Y → K} (hg : countably_valued_measurable g) :
    good_shift_structure (simple_func_integral C (g ∘ r)) x y c := by
  refine relation_extend_from_ring (setRingFromFunctions_is_set_ring mul) ?_ ?_ ?_ ?_ fun k => hr (hg.lp_element_measurable k)
  · show _ ∈ Submodule.span K S
    rw [Set.indicator_univ]
    exact Submodule.subset_span one
  · intro E hE
    have h := (simpson_and_support_from_span simp sh hE).1.lp_element_measurable 1
    convert h using 1
    ext a
    by_cases ha : a ∈ E <;> simp [ha]
  · exact fun E hE => (simpson_and_support_from_span simp sh hE).2
  · exact hg.complexity_card_filter.mono (Set.range_comp_subset_range r g)

theorem measurable_from_indicator_condition {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) : Measurable[.generateFrom (setRingFromFunctions S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem unit_inverse_coefficient {f : X → Kˣ} (hf : countably_valued_measurable f) {u : (weighted_family M)ˣ} (hu : u.1 = simple_func_integral C fun a => f a) :
    u⁻¹.1 = simple_func_integral C fun a => ((f a)⁻¹ : Kˣ) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, ← simple_func_integral_mul (hf.map Units.val) (hf.map fun t => ((t⁻¹ : Kˣ) : K)), ← simple_func_integral_one (C := C)]
  congr 1
  funext a
  simp

theorem floor_function_measurable (p D : ℕ) : Measurable (floor_scaled_power_filtration_pair_tov_chain p D) := (measurable_id.mul_const _).floor

theorem floor_function_is_simple (p D : ℕ) : countably_valued_measurable (floor_scaled_power_filtration_pair_tov_chain p D) := countably_valued_measurable.simple_func_int_valued (floor_function_measurable p D)

theorem floor_function_shift {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    floor_scaled_power_filtration_pair_tov_chain p D (a + 1 / (p : ℝ) ^ D) = floor_scaled_power_filtration_pair_tov_chain p D a + 1 := by
  rw [floor_scaled_power_filtration_pair_tov_chain, floor_scaled_power_filtration_pair_tov_chain, add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def submodule_transfer_map (p D : ℕ) (a : ℝ) : ℝ := a - floor_scaled_power_filtration_pair_tov_chain p D a * (1 / (p : ℝ) ^ D)

theorem fractional_part_measurable (p D : ℕ) : Measurable (submodule_transfer_map p D) :=
  measurable_id.sub (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (floor_function_measurable p D)).mul_const _)

theorem fractional_part_periodic (p D : ℕ) : Function.Periodic (submodule_transfer_map p D) (1 / (p : ℝ) ^ D) := by
  intro a
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · rw [submodule_transfer_map, submodule_transfer_map, floor_function_shift hp]
    push_cast
    ring

theorem periodic_function_invariant_under_fractional_part {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D)) (a : ℝ) :
    f (submodule_transfer_map p D a) = f a := hf.sub_int_mul_eq _

end entropy_decomposition_determinant.module_map_teichmuller.periodic_function_ring
