module

public import Proofs.height_function_structure
public import Proofs.sup_convolution_approximation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field
open scoped NNReal NumberField

theorem trunc_satisfies_truncation_predicate {𝔏 : Type*} [valued_complete_lattice 𝔏] (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant 𝔏) : step_function_threshold_probabilistic_independence_bounds (x.is_rat_trunc A) A := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, if_pos le_rfl]
  · have hA : (0 : ℝ) ≤ A := NNReal.coe_nonneg A
    have h1 : ¬ a ≤ -(A : ℝ) := fun h => by linarith
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, if_neg h1, if_neg (not_le.2 ha)]

namespace measure_ae_abs_bound

open MeasureTheory

theorem max_abs_minus_bound_squared_le_shift {A s t : ℝ} (ht : |t| ≤ A) : (max (|s| - A) 0) ^ 2 ≤ (s - t) ^ 2 := by
  have h1 : max (|s| - A) 0 ≤ |s - t| :=
    max_le (by have := abs_sub_abs_le_abs_sub s t; linarith) (abs_nonneg _)
  have h2 : 0 ≤ max (|s| - A) 0 := le_max_right _ _
  calc (max (|s| - A) 0) ^ 2 ≤ |s - t| ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = (s - t) ^ 2 := sq_abs _

theorem bounded_support_ae {𝔏 : Type*} [valued_complete_lattice 𝔏] {A : ℝ≥0} {z : step_function_structure_entropy_decomposition_determinant 𝔏} (hz : step_function_threshold_probabilistic_independence_bounds z A) :
    ∀ᵐ t ∂z.pushforward_measure, |t| ≤ (A : ℝ) := by
  have ideal_restriction_norm_bound : z.pushforward_measure (Set.Iio (-(A : ℝ))) = 0 := by
    have h := step_function_structure_entropy_decomposition_determinant.real_iio_eq_total_minus_step z (-(A : ℝ))
    rw [hz.1] at h
    have h0 : z.pushforward_measure.real (Set.Iio (-(A : ℝ))) = 0 := by rw [h]; simp [top_val]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have h_pow_bound_20 : z.pushforward_measure (Set.Ioi (A : ℝ)) = 0 := by
    have hU : Set.Ioi (A : ℝ) = ⋃ n : ℕ, Set.Ici ((A : ℝ) + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    refine measure_iUnion_null fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step z ((A : ℝ) + 1 / ((n : ℝ) + 1))
    rw [hz.2 _ (by linarith), valued_complete_lattice.val_bot] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have h_ideal_membership_2 : z.pushforward_measure (Set.Iio (-(A : ℝ)) ∪ Set.Ioi (A : ℝ)) = 0 := measure_union_null ideal_restriction_norm_bound h_pow_bound_20
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht => ?_) h_ideal_membership_2
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h | h
  · exact Or.inr h
  · exact Or.inl (by simp only [Set.mem_Iio]; linarith)

end measure_ae_abs_bound

open measure_ae_abs_bound MeasureTheory in
theorem gaussian_quantile_distance_bound {𝔏 : Type*} [valued_complete_lattice 𝔏] (A : ℝ≥0) (x z : step_function_structure_entropy_decomposition_determinant 𝔏) (hz : step_function_threshold_probabilistic_independence_bounds z A) :
    dist x (x.is_rat_trunc A) ≤ dist x z := by
  have hae : ∀ᵐ p ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure x z, |p.2| ≤ (A : ℝ) := by
    have h := bounded_support_ae hz
    rw [← step_function_structure_entropy_decomposition_determinant.product_measure_snd_eq_second x z] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (step_function_structure_entropy_decomposition_determinant.joint_step_measure x z) :=
    ((step_function_structure_entropy_decomposition_determinant.fst_memLp_two_product_measure x z).sub (step_function_structure_entropy_decomposition_determinant.snd_memLp_two_product_measure x z)).integrable_sq
  have hc : Continuous fun a : ℝ => (max (|a| - (A : ℝ)) 0) ^ 2 := by fun_prop
  have key : dist x (x.is_rat_trunc A) ^ 2 ≤ dist x z ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared A x, step_function_structure_entropy_decomposition_determinant.dist_squared_integral x z, ← step_function_structure_entropy_decomposition_determinant.joint_measure_fst_marginal_eq x z,
      integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
    refine integral_mono_ae ?_ hint (hae.mono fun p hp => max_abs_minus_bound_squared_le_shift hp)
    refine hint.mono' (hc.comp continuous_fst).aestronglyMeasurable (hae.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact max_abs_minus_bound_squared_le_shift hp
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 key

theorem truncation_preserves_support {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {I : Finset pair_index_type_entropy_decomposition_determinant}
    {x : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) (A : ℝ≥0) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (x.is_rat_trunc A) := by
  intro g I' hg hd
  have h1 := hx g I' hg hd
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at h1 ⊢
  unfold admissible_structure_entropy_decomposition_determinant.cyclic_permutation at h1 ⊢
  rw [finite_strict_complete_distance.isometry_commutes_with, h1]

end spectral_character_approximation.matroid_extension
