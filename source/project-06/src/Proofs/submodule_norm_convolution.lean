import Proofs.convolution_index_submodularity

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace norm_convolution_properties
variable {A : masking_structure} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}

theorem lattice_map_inf (S S' : A.M.Sub Unit) : A.B.map_stab ℓ (S ⊓ S') = A.B.map_stab ℓ S ⊓ A.B.map_stab ℓ S' := by
  have h := A.B.index_map_matrix ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : matrix_map_int_to_ring A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one] using h

theorem lattice_map_bot_is_bot : A.B.map_stab ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.uniform_avg_eq_2, (A.prime_subgroup ℓ).lattice_map_bot_is_bot]

theorem conv_sub_bot_is_bot : delta_object (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => lattice_map_bot_is_bot ℓ)

theorem conv_sub_monotone : Monotone (delta_object : A.M.Sub Unit → product_lattice_type A) := fun _ _ h => ⟨h, fun ℓ => (A.B.map_stab ℓ).mono h⟩

theorem conv_sub_of_supported_family {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : ideal_norm_height_bounds.antitone_bounded_sequence r Y) :
    ideal_norm_height_bounds.antitone_bounded_sequence r fun j => delta_object (Y j) :=
  ⟨conv_sub_monotone.comp_antitone hY.anti, fun j => conv_sub_monotone (hY.top j), fun j hj => by rw [hY.bot j hj, conv_sub_bot_is_bot]⟩

theorem conv_sub_conv_fst {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (conv_sub_convolution r Y Z i).1 = ideal_norm_height_bounds.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : product_lattice_type A => a.1) (fun _ _ => rfl) rfl

theorem conv_sub_conv_snd {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (conv_sub_convolution r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.map_stab ℓ (Y j ⊓ Z (i - j)) := by
  simp only [lattice_map_inf]
  exact Finset.apply_sup_eq_sup_comp (fun a : product_lattice_type A => a.2 ℓ) (fun _ _ => rfl) rfl

def convolution_step_bound (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.B.map_stab ℓ (y.step a ⊓ z.step (c - a)))

theorem eq_integral_of_step_function (y z : A.M.F) : A.B.mod_index ℓ y z = ∫ c, (convolution_step_bound ℓ y z c).toReal := rfl

theorem discrete_approximation (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) (c : ℝ) : convolution_step_bound ℓ y z c =
    (conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [convolution_step_bound, product_lattice_type.index, conv_sub_conv_fst, ← hy.convolution_via_discrete_convolution hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.prime_subgroup ℓ).T.rel_antimono_right _ (Finset.sup_le fun a _ => ?_))
  · simp only [conv_sub_conv_snd, Finset.sup_image, Function.comp_def, hz.step_function_shift_invariance_step_function_discretization hδ, le_refl]
  · refine ((A.B.map_stab ℓ).mono (hy.convolution_step_discretization_bound hδ c a)).trans ?_
    rw [hz.step_function_shift_invariance_step_function_discretization hδ, lattice_map_inf]
    exact (ideal_norm_height_bounds.conv_ge_term (conv_sub_of_supported_family (hy.step_function_finite_support_bound_step_function_discretization_2 hδ le_rfl).1) (conv_sub_of_supported_family (hz.step_function_finite_support_bound_step_function_discretization_2 hδ le_rfl).1).anti _ _).2 ℓ

end norm_convolution_properties

open norm_convolution_properties in
theorem bilinear_form_index_expansion_modular_lattice_convolution_2 : norm_convolution_properties := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.step_function_finite_support_bound_step_function_discretization_2 hδ le_rfl
  obtain ⟨morphism_evaluation_at_points, hz'⟩ := hz.step_function_finite_support_bound_step_function_discretization_2 hδ le_rfl
  simp only [eq_integral_of_step_function, discrete_approximation ℓ hδ hy hz]
  refine integral_of_ceiling_step_function hδ (fun i => ((conv_sub_convolution _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((ideal_norm_height_bounds.conv_ge_term (conv_sub_of_supported_family hY) (conv_sub_of_supported_family morphism_evaluation_at_points).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.map_stab ℓ).mono (le_top.trans hy'.ge))
      ((A.B.map_stab ℓ).mono (le_top.trans (hz'.ge.trans (morphism_evaluation_at_points.anti (by omega)))))
  · rw [conv_sub_conv_fst, ideal_norm_height_bounds.conv_vanishes_beyond_range morphism_evaluation_at_points (not_le.1 h), lattice_map_bot_is_bot]
    exact bot_le

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
