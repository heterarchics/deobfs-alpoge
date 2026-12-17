module
public import Proofs.sign_function_integral
public import Proofs.modular_lattice_metric_2

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory Set
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

theorem step_function_integral_bounds {𝔏 : Type} [valued_complete_lattice 𝔏] (u : step_function_structure_entropy_decomposition_determinant 𝔏) {lo hi : ℝ} (h_lo_nonneg_2 : 0 ≤ lo) (h_bound_70 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule B) u - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule A) u ∧
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule B) u - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule A) u ≤ hi * (val B - val A) := by
  set D := val B - val A
  set g : ℝ → ℝ := fun a =>
    (val (B ⊓ u.step a) - if a ≤ 0 then val B else 0) - (val (A ⊓ u.step a) - if a ≤ 0 then val A else 0)
  have hint : Integrable g := (step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable B u).sub (step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable A u)
  have heq : inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule B) u - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule A) u = ∫ a, g a := by
    rw [step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set, step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set,
      ← integral_sub (step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable B u) (step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable A u)]
  have htop : ∀ a, a ≤ lo → u.step a = ⊤ := fun a ha => top_unique (hlo ▸ u.anti ha)
  have hmono : ∀ a, 0 ≤ val (B ⊓ u.step a) - val (A ⊓ u.step a) := fun a =>
    sub_nonneg.2 (step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf_right _ hAB))
  have hle : ∀ a, val (B ⊓ u.step a) - val (A ⊓ u.step a) ≤ D := fun a => by
    have := valued_lattice.meet_val_difference_bound (u.step a) hAB
    rw [inf_comm (u.step a) B, inf_comm (u.step a) A] at this
    exact this
  have hind : ∀ c : ℝ, Integrable ((Ioc (0 : ℝ) c).indicator fun _ => D) := fun c =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have complex_sign_to_zmod2 : ∀ c : ℝ, 0 ≤ c → ∫ a, (Ioc (0 : ℝ) c).indicator (fun _ => D) a = c * D := fun c hc => by
    rw [integral_indicator_const _ measurableSet_Ioc]
    simp [Real.volume_real_Ioc, hc]
  refine ⟨?_, ?_⟩
  · rw [heq, ← complex_sign_to_zmod2 lo h_lo_nonneg_2]
    refine integral_mono (hind lo) hint fun a => ?_
    by_cases h0 : a ≤ 0
    · have hs := htop a (h0.trans h_lo_nonneg_2)
      have hmem : a ∉ Ioc (0 : ℝ) lo := fun h => absurd h.1 (not_lt.2 h0)
      rw [indicator_of_notMem hmem]
      simp [g, h0, hs]
    · by_cases h1 : a ≤ lo
      · have hs := htop a h1
        have hmem : a ∈ Ioc (0 : ℝ) lo := ⟨lt_of_not_ge h0, h1⟩
        simp [g, indicator_of_mem hmem, h0, hs, D]
      · have hmem : a ∉ Ioc (0 : ℝ) lo := fun h => h1 h.2
        rw [indicator_of_notMem hmem]
        simp only [g, h0, if_false, sub_zero]
        exact hmono a
  · rw [heq, ← complex_sign_to_zmod2 hi (h_lo_nonneg_2.trans h_bound_70)]
    refine integral_mono hint (hind hi) fun a => ?_
    by_cases h0 : a ≤ 0
    · have hs := htop a (h0.trans h_lo_nonneg_2)
      have hmem : a ∉ Ioc (0 : ℝ) hi := fun h => absurd h.1 (not_lt.2 h0)
      rw [indicator_of_notMem hmem]
      simp [g, h0, hs]
    · by_cases h1 : a ≤ hi
      · have hmem : a ∈ Ioc (0 : ℝ) hi := ⟨lt_of_not_ge h0, h1⟩
        rw [indicator_of_mem hmem]
        simp only [g, h0, if_false, sub_zero]
        exact hle a
      · have hmem : a ∉ Ioc (0 : ℝ) hi := fun h => h1 h.2
        have hs := hhi a (lt_of_not_ge h1)
        rw [indicator_of_notMem hmem]
        simp [g, h0, hs]

end additive_combinatorics_sieve.Field
