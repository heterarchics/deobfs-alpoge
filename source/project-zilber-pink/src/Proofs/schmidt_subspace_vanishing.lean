module
public import Proofs.weighted_degree_components
public import Auxiliary.rename_total_degree_bound
import Proofs.witt_vector_filtration

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

theorem schmidt_subspace_vanishing (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ) → Q = 0 :=
  paulson_type_abbreviation.scaled_product_sum d n M

theorem exists_comb_extension (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
        Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) (coefficients_small_mod_p T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval z (Ξ l)) (coefficients_small_mod_p T) θ' := by
  obtain ⟨B, hB⟩ := paulson_type_abbreviation.scaled_product_sum d n M
  refine ⟨B, fun p _ d_pow_d_pos K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_stabilizer_15 hθ hN hQ hω z =>
    mem_weighted_ideal_iff_coeff_vanishing.2 fun I hI => ?_⟩
  have hT : ∀ l, coefficients_small_mod_p T l ≤ (1 : ι → ℝ) l := fun l => by unfold coefficients_small_mod_p; split_ifs <;> norm_num
  have hR : D p K I Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N := mem_closed_sublevel_iff.2 fun a ha => by
    have := mem_closed_sublevel_iff.1 (mem_set_div_grade I hQ) a ha
    linarith [weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) I]
  have h_integral_adjoin : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      D p K I Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => by
    refine mem_weighted_ideal_iff_coeff_vanishing.2 fun J left_kernel_of_one_minus_eps => ?_
    refine mem_weighted_ideal_iff_coeff_vanishing.1 (derivative_weighted_ideal_bound I (hω ω h)) J ?_
    linarith [valuation_ring_monotone_in_bound (p := p) hT J]
  have h0 := hB p d_pow_d_pos K (e₀ * N) θ _ hθ hN (paulson_type_abbreviation.ev_filtration_bound hn h_stabilizer_15 hR)
    fun ω h => paulson_type_abbreviation.ev_ball_membership hn ω (h_integral_adjoin ω h)
  rw [← paulson_type_abbreviation.ev_compose_integer_eval hn z, h0, map_zero]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
