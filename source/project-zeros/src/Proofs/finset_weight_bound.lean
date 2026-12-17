module

public import Proofs.truncated_weight_matrix
public import Proofs.cone_measurable_lipschitz
public import Proofs.inverse_measure_finiteness
public import Proofs.spectral_coefficient_integral_bounds

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


theorem one_point_finset_inequality (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (delta_witness : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) :
    cone_pairing_sum p n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) ≤
      ∑ v ∈ N, (cone_pairing_sum p n (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b) (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) +
          cone_pairing_sum_reversed p n (weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e)) -
        δ * weighted_cone_sum_cone_evaluation_bounds_3 p n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) := by
  classical
  haveI : IsFiniteMeasure (inverse_measure_on_Ico p) := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) := additive_combinatorics_sieve.Cone.cone_functional_analysis.cone_set_measurable
  set kl := indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e with h_kl_def
  have h_kl_measurable : ∀ i j, Measurable (kl i j) := fun i j => spectral_coefficient_integral_bounds.spectral_coefficient_measurable L hB.1 r e i j
  have h_spectral_bounded : ∀ i j, ∃ C : ℝ, ∀ μ ∈ open_interval_one_to_p p, (kl i j μ : ℝ) ≤ C := fun i j => spectral_coefficient_integral_bounds.spectral_coefficient_bounded L r e i j
  have valuation_bound_estimate_discriminant_solution_decomposition := fun v => lattice_construction_multi_property L hB hrp he (e - c v)
  have integrality_result : ∀ v i j, Measurable (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j) := fun v i j => ((valuation_bound_estimate_discriminant_solution_decomposition v).1 i).1 j
  have h_c_exists : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ open_interval_one_to_p p, (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (valuation_bound_estimate_discriminant_solution_decomposition v).1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have weight_matrix_measurable : ∀ v i j, Measurable ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j) := fun v i j => ((valuation_bound_estimate_discriminant_solution_decomposition v).2.1 i).1 j
  have h_weight_matrix_bounded : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ open_interval_one_to_p p, ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (valuation_bound_estimate_discriminant_solution_decomposition v).2.1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have hμm : Measurable fun μ : ℝ => μ.toNNReal := measurable_id.real_toNNReal
  have hμC : ∀ μ ∈ open_interval_one_to_p p, ((μ.toNNReal : ℝ≥0) : ℝ) ≤ p := fun μ hμ => by
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    rw [Real.coe_toNNReal _ (by linarith [hμ'.1])]
    exact hμ'.2.le
  have hIm : ∀ (f g : ℝ → ℝ≥0), Measurable f → Measurable g → (∃ C : ℝ, ∀ μ ∈ open_interval_one_to_p p, (f μ : ℝ) ≤ C) →
      (∃ C : ℝ, ∀ μ ∈ open_interval_one_to_p p, (g μ : ℝ) ≤ C) → Integrable (fun μ => (f μ : ℝ) * g μ) ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) :=
    fun f g hf hg ⟨galois_orbit_finiteness_2, hCf⟩ ⟨analytic_group_data, strong_kernel_prop⟩ => spectral_coefficient_integral_bounds.product_integrability_spectral_coefficient_integral_bounds hf hg hCf strong_kernel_prop
  have e1 := spectral_coefficient_integral_bounds.bilinear_form_integral_expansion (n := n) kl kl h_kl_measurable h_kl_measurable h_spectral_bounded h_spectral_bounded
  have e2 : ∀ v, cone_pairing_sum p n (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b) kl = ∑ j ∈ Finset.range n,
      ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ ∂inverse_measure_on_Ico p := fun v =>
    spectral_coefficient_integral_bounds.bilinear_form_integral_expansion _ _ (integrality_result v) h_kl_measurable (h_c_exists v) h_spectral_bounded
  have eval_rename_sum_inr_eq_aeval_map : ∀ v, cone_pairing_sum_reversed p n ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c)) kl = ∑ j ∈ Finset.range n,
      ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ ∂inverse_measure_on_Ico p := fun v =>
    spectral_coefficient_integral_bounds.bilinear_form_integral_expansion _ (kl ∘ Fin.rev) (weight_matrix_measurable v) (fun i j => h_kl_measurable _ j) (h_weight_matrix_bounded v) (fun i j => h_spectral_bounded _ j)
  have bounded_rational_projection_from_linear_map : weighted_cone_sum_cone_evaluation_bounds_3 p n kl = ∑ j ∈ Finset.range n,
      ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), 2 * density_x r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)) ∂inverse_measure_on_Ico p := by
    unfold weighted_cone_sum_cone_evaluation_bounds_3
    simp only [spectral_coefficient_integral_bounds.inner_product_integral_identity]
    calc 2 * ∑ i : Fin (r + 1), density_x r i * ∑ j ∈ Finset.range n,
          ∫ μ in open_interval_one_to_p p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂inverse_measure_on_Ico p
        = ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n,
            2 * density_x r i * ∫ μ in open_interval_one_to_p p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂inverse_measure_on_Ico p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
            2 * density_x r i * ∫ μ in open_interval_one_to_p p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂inverse_measure_on_Ico p := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun i _ => (hIm _ _ (h_kl_measurable i j) hμm (h_spectral_bounded i j) ⟨p, hμC⟩).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
  rw [e1, bounded_rational_projection_from_linear_map]
  simp only [e2, eval_rename_sum_inr_eq_aeval_map]
  have hR : ∀ (X Y : OnePoint (ZMod p) → ℕ → ℝ) (D : ℕ → ℝ),
      ∑ v ∈ N, (∑ j ∈ Finset.range n, X v j + ∑ j ∈ Finset.range n, Y v j) - (δ : ℝ) * ∑ j ∈ Finset.range n, D j =
        ∑ j ∈ Finset.range n, (∑ v ∈ N, (X v j + Y v j) - δ * D j) := by
    intro X Y D
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_add_distrib.symm
  rw [hR]
  refine Finset.sum_le_sum fun j _ => ?_
  have image_submonoid : Integrable (fun μ => ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ) ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) :=
    integrable_finset_sum _ fun i _ => hIm _ _ (h_kl_measurable i j) (h_kl_measurable i j) (h_spectral_bounded i j) (h_spectral_bounded i j)
  have ideal_sheaf_data : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (integrality_result v i j) (h_kl_measurable i j) (h_c_exists v i j) (h_spectral_bounded i j)
  have integrable_sum_2 : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)
      ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (weight_matrix_measurable v i j) (h_kl_measurable _ j) (h_weight_matrix_bounded v i j) (h_spectral_bounded _ j)
  have has_nontrivial_orbit : Integrable (fun μ => ∑ i : Fin (r + 1), 2 * density_x r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))
      ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) :=
    integrable_finset_sum _ fun i _ => (hIm _ _ (h_kl_measurable i j) hμm (h_spectral_bounded i j) ⟨p, hμC⟩).const_mul _
  have measurable_predicate : Integrable (fun μ => ∑ v ∈ N, ((∑ i : Fin (r + 1),
      (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + ∑ i : Fin (r + 1),
      ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ))
      ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) :=
    integrable_finset_sum _ fun v _ => (ideal_sheaf_data v).add (integrable_sum_2 v)
  have h1 : ∫ μ in open_interval_one_to_p p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂inverse_measure_on_Ico p =
      ∑ v ∈ N, ∫ μ in open_interval_one_to_p p, ((∑ i : Fin (r + 1), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂inverse_measure_on_Ico p :=
    integral_finset_sum N fun v _ => (ideal_sheaf_data v).add (integrable_sum_2 v)
  have h2 : ∀ v, ∫ μ in open_interval_one_to_p p, ((∑ i : Fin (r + 1), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂inverse_measure_on_Ico p =
      (∫ μ in open_interval_one_to_p p, (∑ i : Fin (r + 1), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂inverse_measure_on_Ico p) + ∫ μ in open_interval_one_to_p p, (∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂inverse_measure_on_Ico p := fun v => integral_add (ideal_sheaf_data v) (integrable_sum_2 v)
  have h3 : ∫ μ in open_interval_one_to_p p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * density_x r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂inverse_measure_on_Ico p =
      (∫ μ in open_interval_one_to_p p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂inverse_measure_on_Ico p) - ∫ μ in open_interval_one_to_p p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * density_x r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂inverse_measure_on_Ico p :=
    integral_sub measurable_predicate (has_nontrivial_orbit.const_mul _)
  have h4 : ∫ μ in open_interval_one_to_p p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * density_x r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂inverse_measure_on_Ico p = (δ : ℝ) * ∫ μ in open_interval_one_to_p p, (∑ i : Fin (r + 1), 2 * density_x r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂inverse_measure_on_Ico p :=
    integral_const_mul _ _
  have h_algebra_map_eq : ∑ v ∈ N, ((∫ μ in open_interval_one_to_p p, (∑ i : Fin (r + 1), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂inverse_measure_on_Ico p) + ∫ μ in open_interval_one_to_p p, (∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂inverse_measure_on_Ico p) -
      (δ : ℝ) * ∫ μ in open_interval_one_to_p p, (∑ i : Fin (r + 1), 2 * density_x r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂inverse_measure_on_Ico p =
      ∫ μ in open_interval_one_to_p p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * density_x r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂inverse_measure_on_Ico p := by
    rw [h3, h4, h1]
    congr 1
    exact Finset.sum_congr rfl fun v _ => (h2 v).symm
  rw [h_algebra_map_eq]
  refine integral_mono_ae image_submonoid (measurable_predicate.sub (has_nontrivial_orbit.const_mul _)) (ae_restrict_of_forall_mem complex_structure_sq fun μ hμ => ?_)
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
  have h := spectral_coefficient_integral_bounds.spectral_sum_bound_spectral_coefficient_integral_bounds L hB he N hN c δ delta_witness j hμ (r := r)
  have h_degree_bound_28 : ∀ v, ∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) i j μ : ℝ) *
      kl (Fin.rev i) j μ = ∑ i : Fin (r + 1), ((weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) (Fin.rev i) j μ : ℝ) *
      kl i j μ := fun v => by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hsq : ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ = ∑ i : Fin (r + 1), (kl i j μ : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  simp only [h_degree_bound_28, hsq, Real.coe_toNNReal _ hμ0]
  exact h

end spectral_character_approximation.lattice_approximation_constructions
