module

public import Proofs.coupling_construction
public import Proofs.flat_span_lattice_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
open Set step_function_structure_entropy_decomposition_determinant.Flat

def clamped_floor (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem clamped_floor_le_iff {R : ℕ} {x : ℝ} {k : ℤ} : k ≤ clamped_floor R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [clamped_floor, Int.le_floor, le_max_iff, le_min_iff]

theorem clamped_floor_bounded (R : ℕ) (x : ℝ) : clamped_floor R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨clamped_floor_le_iff.2 (.inl (by simp)), ?_⟩
  rw [clamped_floor, ← Int.floor_natCast (R := ℝ) R]
  exact Int.floor_mono (max_le (neg_le_self R.cast_nonneg) (min_le_left _ _))

theorem clamped_floor_eq_floor {R : ℕ} {x : ℝ} (h : |x| ≤ R) : clamped_floor R x = ⌊x⌋ := by
  rw [clamped_floor, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem clamped_floor_measurable (R : ℕ) : Measurable fun x => (clamped_floor R x : ℝ) :=
  (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : step_function_structure_entropy_decomposition_determinant.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

private theorem clamped_floor_memLp (hf : Measurable f) (R : ℕ) : MemLp (fun ω => (clamped_floor R (f ω) : ℝ)) 2 ν := by
  refine MemLp.of_bound ((clamped_floor_measurable R).comp hf).aestronglyMeasurable R (ae_of_all _ fun ω => ?_)
  have := Finset.mem_Icc.1 (clamped_floor_bounded R (f ω))
  rw [Real.norm_eq_abs, abs_le]
  exact_mod_cast this

theorem rep_scaled_shift_preserves_representability {x : M.F} (hx : Φ.Rep f x) (R : ℕ) : Φ.Rep (fun ω => clamped_floor R (f ω)) (step_function_truncate R x) := by
  refine rep_from_level_sets ((clamped_floor_measurable R).comp (Φ.lp_element_measurable hx)) (clamped_floor_memLp (Φ.lp_element_measurable hx) R) fun a => ?_
  have mem : ∀ ω, ω ∈ (fun ω => (clamped_floor R (f ω) : ℝ)) ⁻¹' Ici a ↔
      (⌈a⌉ : ℝ) ≤ -R ∨ (⌈a⌉ : ℝ) ≤ R ∧ ⌈a⌉ ≤ f ω := fun ω => by
    rw [mem_preimage, mem_Ici, ← Int.ceil_le, clamped_floor_le_iff]
  rw [step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  simp only [sub_zero, div_one, one_mul, zero_add, NNReal.coe_natCast]
  split_ifs with h₁ h₂
  · exact Φ.flat_span_univ_is_top.congr (eq_univ_of_forall fun ω => (mem ω).2 (.inl h₁)).symm
  · exact (flat_step_preimage_Ici hx _).congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
  · exact Φ.flat_span_empty_is_bot.congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)

structure filtration_pair (Φ : step_function_structure_entropy_decomposition_determinant.Flat (M.Sub Unit) ν) (c : matrix_step_filtration_foundations.pair_with_step_bound M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.set_indicator_representation {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.set_indicator_representation {ω | t ≤ -μ ω} (c.z'.step t)

theorem coupling_condition.fin_prod_embedding {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : matrix_step_filtration_foundations.pair_with_step_bound M} (h : coupling_condition n n' κ θ R c) (hn : Φ.Rep f n)
    (hn' : Φ.Rep (fun ω => -f ω) n') : filtration_pair Φ c fun ω => clamped_floor R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => clamped_floor R (κ * f ω + θ)) c.z := h.z ▸ rep_scaled_shift_preserves_representability (bounded_shift (Φ.smul κ hn) θ) R
  obtain ⟨y, hy⟩ := Φ.ex (Φ.lp_element_measurable hz).neg (Φ.memLp hz).neg
  exact ⟨flat_step_preimage_Ici hz, h.component_equality_from_relation (step_function_structure_entropy_decomposition_determinant.Flat.H_dominates_image hz hy) (step_function_structure_entropy_decomposition_determinant.Flat.step_bound_transfer hn hn' hy) ▸ flat_step_preimage_Ici hy⟩

variable {e c c' : matrix_step_filtration_foundations.pair_with_step_bound M} {μ φ ψ : Ω → ℤ}
theorem filtration_pair.meet_step_sub (h : filtration_pair Φ e μ) (m : ℤ) : Φ.set_indicator_representation {ω | μ ω = m} (meet_step_sub e m) :=
  ((h.z m).combine_x (h.z' (-m))).congr (Set.ext fun ω => by simp [le_antisymm_iff, and_comm])

omit [IsFiniteMeasure ν] in
theorem filtration_pair.shift (h : filtration_pair Φ c φ) (k : ℤ) : filtration_pair Φ (shift_by_integer_probabilistic_independence_bounds c k) fun ω => φ ω + k :=
  ⟨fun t => (h.z (t - k)).congr (Set.ext fun ω => by simp),
    fun t => (h.z' (t - -k)).congr (Set.ext fun ω => by simp only [mem_ofPred_eq, Int.cast_add]; constructor <;>
      (intro; linarith))⟩

theorem compatible_triple.fin_prod_embedding {cs : ℤ → matrix_step_filtration_foundations.pair_with_step_bound M} (h : compatible_triple e c cs) (he : filtration_pair Φ e μ) (hμ : ∀ ω, μ ω ∈ integer_interval_from_radius e) {φ : ℤ → Ω → ℤ}
    (hcs : ∀ m, filtration_pair Φ (cs m) (φ m)) : filtration_pair Φ c fun ω => φ (μ ω) ω := by
  have glue : ∀ {S : M.Sub Unit} {T : ℤ → M.Sub Unit} {E : ℤ → Set Ω}, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S →
      (∀ m, S ⊓ meet_step_sub e m = T m ⊓ meet_step_sub e m) → (∀ m, Φ.set_indicator_representation (E m) (T m)) → Φ.set_indicator_representation {ω | ω ∈ E (μ ω)} S :=
    fun {S T E} hS eq hE => by
      rw [decompose_supported_element hS]
      simp only [eq]
      refine (set_indicator_representation.covered_sup _ fun m _ => (hE m).combine_x (he.meet_step_sub m)).congr (Set.ext fun ω => ?_)
      simp [hμ]
  exact ⟨fun t => glue (h.step_bound_transfer.1 t) (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => glue (h.step_bound_transfer.2 t) (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem filtration_pair.filtration_pair_step_bound [Infinite K] {Λ : chain_threshold_structure K} (h : filtration_pair Φ c φ) (h' : filtration_pair Φ c' ψ) {B : Set Ω} (hB : MeasurableSet B)
    (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) (j : ℕ) (s : OnePoint K) (a : ℝ) :
    valued_lattice.join_meet_val_diff ((ξ.proj_map_x j s c).step a) ((ξ.proj_map_x j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.flat_step_exists hB
  obtain ⟨T, hT⟩ := Φ.flat_step_exists hB.compl
  have split : ∀ {E U}, Φ.set_indicator_representation E U → displacement_control_property T S U := fun hU => (hS.split hT hU).trans (sup_comm _ _)
  rw [← hS.basic_pair_val_eq_real]
  refine ξ.distance_bound_four_B j s c c' (hS.ker_range_is_compl hT).symm
    (fun a => ⟨split (h.z a), split (h.z' a), split (h'.z a), split (h'.z' a)⟩) (fun a => ⟨?_, ?_⟩) a
  · refine ((h.z a).combine_x hT).unique_2 (((h'.z a).combine_x hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
  · refine ((h.z' a).combine_x hT).unique_2 (((h'.z' a).combine_x hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]

end entropy_decomposition_determinant.probabilistic_independence_bounds
