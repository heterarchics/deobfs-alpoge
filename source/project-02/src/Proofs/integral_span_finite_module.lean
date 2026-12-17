import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace integral_span_finite_module

variable {L : Type} [Field L]

theorem span_of_integral_family_is_finite_module {S : galois_frame_structure L} (hC : conjecture_bundle_reduced_basis_valuation) (E : ∀ i, divisor_data L (S.K i))
    (A : Set (∀ i, S.K i)) (hA : ∀ q ∈ A, ∀ i, q i ∈ bounded_element_submodule L (E i)) :
    Module.Finite L (Submodule.span L A) := by
  have : ∀ i, FiniteDimensional L (bounded_element_submodule L (E i)) := fun i => hC.h_finite_dim_7 L (S.K i) (E i)
  let f : (∀ i, bounded_element_submodule L (E i)) →ₗ[L] (∀ i, S.K i) :=
    LinearMap.pi fun i => (bounded_element_submodule L (E i)).subtype ∘ₗ LinearMap.proj i
  have hle : Submodule.span L A ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro q hq
    exact ⟨fun i => ⟨q i, hA q hq i⟩, by ext i; rfl⟩
  exact Submodule.finiteDimensional_of_le hle

end integral_span_finite_module

theorem integral_span_finite_module : is_additive_surjective_map_prop := by
  intro k ha_witness h_identity_fixes_period algebraic_input hMul L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG h_indicator_sum
  obtain ⟨-, h_extra_hypothesis_2, h_last_hypothesis, h_main_result_10, -, -⟩ := h_identity_fixes_period L Ω F t ht X b S M hM G hG
  have hK : M.tovaluation_reduction_data_reduced_basis_valuation.main_prop_structure b.1 := k.to_fiber_data ht hM
  have hC := k.def_X
  have hMod : full_reduction_structure_axioms X b.1 M := k.int_valuation ht X hM
  have hV := hM.tocompatible_valuation_axioms
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, ∃ c : Ω, b.1 c = gauss_valuation_supremum M G i := by
    intro i
    have := hC.infinitely_many_valuations_2 L (S.K i)
    obtain ⟨P⟩ := Infinite.nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i))
    obtain ⟨c, hc⟩ := hMod.group i (G ⟨i, P⟩)
    exact ⟨c, by rw [← hc]; exact ((h_extra_hypothesis_2 ⟨i, P⟩).2.2.1).symm⟩
  choose s hs using log_height_upper_bound_height_bounds_and_monotonicity
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => h_last_hypothesis i (by rw [← hs i, h0, map_zero])
  obtain ⟨sF, hsF⟩ : ∃ sF : S.ι → F, ∀ i, sF i = algebraMap Ω F (s i) := ⟨_, fun _ => rfl⟩
  have h_max_ideal_fg : ∀ i, sF i ≠ 0 := fun i => by rw [hsF]; exact (map_ne_zero _).mpr (hs0 i)
  have hvs : ∀ i, M.v i (sF i) = gauss_valuation_supremum M G i := fun i => by rw [hsF, hV.ext, hs]
  have h_valuation_scaling : ∀ i (f : F), M.v i (f * (sF i)⁻¹) = M.v i f / gauss_valuation_supremum M G i := fun i f => by
    rw [map_mul, map_inv₀, hvs, div_eq_mul_inv]
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ i (f : F), (s i)⁻¹ • f = f * (sF i)⁻¹ := fun i f => by
    rw [Algebra.smul_def, map_inv₀, ← hsF, mul_comm]
  have h_v_maps_to_a : ∀ β γ : S.dependent_pair_type, (γ = β ∨ γ = S.H_dominates_image β) → M.v β.1 (G γ) = gauss_valuation_supremum M G β.1 := by
    rintro β γ (rfl | rfl)
    · exact ((h_extra_hypothesis_2 _).2.2.1).symm
    · have h := (h_extra_hypothesis_2 (S.H_dominates_image β)).2.2.2
      rw [S.involution_is_identity] at h
      exact h.symm
  have h_forall_k_j : ∀ β γ : S.dependent_pair_type, (γ = β ∨ γ = S.H_dominates_image β) → gauss_valuation_on_field_extension M G β.1 β.2 = -M.lift_to_pair_construction Ω β (G γ) := by
    rintro β γ (rfl | rfl)
    · exact (h_extra_hypothesis_2 _).1
    · have h := (h_extra_hypothesis_2 (S.H_dominates_image β)).2.1
      rw [S.involution_is_identity] at h
      exact h
  have hu : ∀ β γ : S.dependent_pair_type, (γ = β ∨ γ = S.H_dominates_image β) → M.v β.1 (G γ * (sF β.1)⁻¹) = 1 := by
    intro β γ hγ
    rw [map_mul, map_inv₀, h_v_maps_to_a β γ hγ, hvs, mul_inv_cancel₀ (h_last_hypothesis _)]
  have h_transfer_zero : ∀ i (f : F), M.v i f = 1 → M.red i f ≠ 0 := fun i f hf h0 => by
    have := (hV.extend_valuation_zero i f hf.le).mp h0
    rw [hf] at this
    exact lt_irrefl _ this
  have add_order_eq_n : ∀ β γ : S.dependent_pair_type, (γ = β ∨ γ = S.H_dominates_image β) →
      β.2.to_fin_conversion (M.red β.1 (G γ * (sF β.1)⁻¹)) = -gauss_valuation_on_field_extension M G β.1 β.2 := by
    intro β γ hγ
    have h1 : M.v β.1 ((s β.1)⁻¹ • G γ) = 1 := by rw [aeval_homogeneous_scaling_span_integrality_transcendence]; exact hu β γ hγ
    rw [h_forall_k_j β γ hγ, neg_neg, hK.eq_adjoined_ideal_of_homogeneous_agreement β (G γ) _ h1, aeval_homogeneous_scaling_span_integrality_transcendence]
  have h_reg_cond : ∀ i (f : F), (∀ P, M.v i (f / G ⟨i, P⟩) ≤ 1 ∧ P.upper_tail_sup 0 (M.red i (f / G ⟨i, P⟩))) →
      M.v i (f * (sF i)⁻¹) ≤ 1 ∧ M.red i (f * (sF i)⁻¹) ∈ bounded_element_submodule L (gauss_valuation_on_field_extension M G i) := by
    intro i f hf
    have e : ∀ P, f * (sF i)⁻¹ = f / G ⟨i, P⟩ * (G ⟨i, P⟩ * (sF i)⁻¹) := fun P => by
      simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (hG.ne _)]
    have := hC.infinitely_many_valuations_2 L (S.K i)
    obtain ⟨P0⟩ := Infinite.nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i))
    refine ⟨?_, (hC.valuation_ring_membership L (S.K i) _ _).mpr fun P => ?_⟩
    · rw [e P0, map_mul, hu ⟨i, P0⟩ _ (Or.inl rfl), mul_one]
      exact (hf P0).1
    · rw [e P, hV.cast_zmod_mul i _ _ (hf P).1 (hu ⟨i, P⟩ _ (Or.inl rfl)).le]
      have h2 : P.upper_tail_sup (-gauss_valuation_on_field_extension M G i P) (M.red i (G ⟨i, P⟩ * (sF i)⁻¹)) :=
        Or.inr (add_order_eq_n ⟨i, P⟩ _ (Or.inl rfl)).ge
      have := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (hf P).2 h2
      rwa [zero_add] at this
  have h_phi_set_membership : ∀ q ∈ bounded_element_submodule Ω (gauss_valuation_on_polynomials M G), (∀ i, M.v i (q * (sF i)⁻¹) ≤ 1) → q ∈ phi_set_membership M G := by
    intro q hq frame_derivative_formula
    refine (h_main_result_10 q).mpr ⟨hq, ?_⟩
    unfold max_normalized_valuation_ratio
    refine Finset.sup_le fun i _ => ?_
    rw [← h_valuation_scaling]
    exact frame_derivative_formula i
  let : LinearOrder S.dependent_pair_type := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨σ, hσ, h_sigma_result⟩ : ∃ σ : S.dependent_pair_type → S.dependent_pair_type, (∀ β, σ β = β ∨ σ β = S.H_dominates_image β) ∧
      ∀ β, σ (S.H_dominates_image β) = σ β :=
    ⟨fun β => min β (S.H_dominates_image β), fun β => min_choice _ _, fun β => by
      show min (S.H_dominates_image β) (S.H_dominates_image (S.H_dominates_image β)) = min β (S.H_dominates_image β)
      rw [S.involution_is_identity, min_comm]⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ∀ β : S.dependent_pair_type, S.K β.1, ∀ β, γ' β = M.red β.1 (sF β.1 / G (σ β)) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : ∀ β : S.dependent_pair_type, M.v β.1 (sF β.1 / G (σ β)) = 1 := fun β => by
    rw [map_div₀, hvs, h_v_maps_to_a β _ (hσ β), div_self (h_last_hypothesis _)]
  have v_le_bound_expr : ∀ β : S.dependent_pair_type, ∀ f : F, M.v β.1 (f * (sF β.1)⁻¹) ≤ 1 →
      M.red β.1 (f * (sF β.1)⁻¹) * γ' β = M.red β.1 (f / G (σ β)) := by
    intro β f hf
    rw [hγ', ← hV.cast_zmod_mul β.1 _ _ hf (hv1 β).le]
    congr 1
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (h_max_ideal_fg _)]
  have h_diag_bound : ∀ β, γ' β ≠ 0 ∧ β.2.to_fin_conversion (γ' β) = gauss_valuation_on_field_extension M G β.1 β.2 := by
    intro β
    have e : sF β.1 / G (σ β) = (G (σ β) * (sF β.1)⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    have h1 := hu β (σ β) (hσ β)
    have hn := h_transfer_zero _ _ h1
    rw [hγ', e, hK.inv β.1 _ h1]
    exact ⟨inv_ne_zero hn, by rw [β.2.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hn, add_order_eq_n β _ (hσ β), neg_neg]⟩
  have hgl : ∀ f : S.ι → F, (∀ i, M.v i (f i * (sF i)⁻¹) ≤ 1 ∧
        M.red i (f i * (sF i)⁻¹) ∈ bounded_element_submodule L (gauss_valuation_on_field_extension M G i)) →
      (∀ β ∈ S.count_in_N, M.ev β (f β.1 / G (σ β)) = M.ev (S.H_dominates_image β) (f (S.H_dominates_image β).1 / G (σ β))) →
      (fun i => M.red i (f i * (sF i)⁻¹)) ∈ S.affine_line_cover_data 1 (gauss_valuation_on_field_extension M G) γ' := by
    intro f hf homogeneous_form_eval_diophantine_approximation_main_2
    refine ⟨fun i => (hf i).2, fun β hβ => ?_⟩
    show β.2.val (M.red β.1 (f β.1 * (sF β.1)⁻¹) * γ' β) =
      1 * (S.H_dominates_image β).2.val (M.red (S.H_dominates_image β).1 (f (S.H_dominates_image β).1 * (sF (S.H_dominates_image β).1)⁻¹) * γ' (S.H_dominates_image β))
    rw [v_le_bound_expr β _ (hf β.1).1, v_le_bound_expr (S.H_dominates_image β) _ (hf _).1, h_sigma_result, one_mul]
    exact homogeneous_form_eval_diophantine_approximation_main_2 β hβ
  obtain ⟨U, hU⟩ : ∃ U : Submodule L (∀ i, S.K i), U = Submodule.span L (S.affine_line_cover_data 1 (gauss_valuation_on_field_extension M G) γ') :=
    ⟨_, rfl⟩
  have h_finite_union_2 : Module.Finite L U := by
    rw [hU]
    exact integral_span_finite_module.span_of_integral_family_is_finite_module hC (gauss_valuation_on_field_extension M G) _ fun q hq => hq.1
  have h_finite_subset : FiniteDimensional Ω (bounded_element_submodule Ω (gauss_valuation_on_polynomials M G)) := hC.h_finite_dim_7 Ω F _
  have hfin : FiniteDimensional Ω (bounded_element_submodule Ω (X.K - gauss_valuation_on_polynomials M G)) := hC.h_finite_dim_7 Ω F _
  have h_triangle_ineq := k.form.dimension_formula L S 1 (gauss_valuation_on_field_extension M G) γ' T (one_mul 1) (fun β _ => h_diag_bound β) h_indicator_sum.1 h_indicator_sum.2.1
    h_indicator_sum.2.2
  rw [← hU] at h_triangle_ineq
  have h_main_bound_4 : ∀ q ∈ bounded_element_submodule Ω (gauss_valuation_on_polynomials M G), (∀ i, M.v i (q * (fun i => (sF i)⁻¹) i) ≤ 1) →
      (fun i => M.red i (q * (fun i => (sF i)⁻¹) i)) ∈ U := by
    intro q hq frame_derivative_formula
    have hms := h_phi_set_membership q hq frame_derivative_formula
    have h_sub_add_cancel : ∀ β, q / G β ∈ M.computable_with_exp_bound β := hms
    rw [hU]
    refine Submodule.subset_span (hgl (fun _ => q) (fun i => h_reg_cond i q fun P =>
      ⟨(h_sub_add_cancel ⟨i, P⟩).2.1, (hMod.value ⟨i, P⟩ _ (h_sub_add_cancel ⟨i, P⟩)).1⟩) fun β hβ => ?_)
    have hO : q / G (σ β) ∈ M.computable_with_exp_bound β := by
      rcases hσ β with e | e <;> rw [e]
      · exact h_sub_add_cancel β
      · rw [← M.module_map_invariance]
        exact h_sub_add_cancel _
    exact hMod.red_residue_map_compat (fun c hc => b.b_algebraMap_ne_zero hc) hO
  have hsne : (fun i => (sF i)⁻¹) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := S.pos
    exact inv_ne_zero (h_max_ideal_fg i) (congrFun h0 i)
  have hR := k.form.reduce L Ω F t ht X b S M hM (fun i => (sF i)⁻¹) (bounded_element_submodule Ω (gauss_valuation_on_polynomials M G)) U hsne
    inferInstance h_finite_union_2 h_main_bound_4
  have h_matrix_eq := hC.linear_dim_growth Ω F X (gauss_valuation_on_polynomials M G)
  have total_coeff_degree := (algebraic_input L Ω F t ht X b S M hM G hG).1
  have hd := k.model.degree L Ω F t ht X b S M hM
  have hsum : ∑ i, (2 * (gauss_valuation_on_field_extension M G i).degree_2 - S.d i) =
      2 * (gauss_valuation_on_polynomials M G).degree_2 - (2 * (genus_2 Ω F : ℤ) - 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, total_coeff_degree]
    rfl
  rw [hsum] at h_triangle_ineq
  have h1 := hR.1
  have hK0 : finrank Ω (bounded_element_submodule Ω (X.K - gauss_valuation_on_polynomials M G)) = 0 := by omega
  have hUW : finrank L U ≤ finrank Ω (bounded_element_submodule Ω (gauss_valuation_on_polynomials M G)) := by omega
  refine ⟨Submodule.finrank_eq_zero.mp hK0, fun h hh homogeneous_form_eval_diophantine_approximation_main_2 => ?_⟩
  have h_star_proj : ∀ i, M.v i (h i * (sF i)⁻¹) ≤ 1 ∧ M.red i (h i * (sF i)⁻¹) ∈ bounded_element_submodule L (gauss_valuation_on_field_extension M G i) :=
    fun i => h_reg_cond i (h i) fun P =>
      (((ha_witness L Ω F t ht X b S M hM).2 ⟨i, P⟩).1 (h i / G ⟨i, P⟩)).mp (hh ⟨i, P⟩)
  have hy : (fun i => M.red i (h i * (sF i)⁻¹)) ∈ U := by
    rw [hU]
    refine Submodule.subset_span (hgl h h_star_proj fun β hβ => ?_)
    rcases hσ β with e | e <;> rw [e]
    · exact homogeneous_form_eval_diophantine_approximation_main_2 β hβ
    · have := homogeneous_form_eval_diophantine_approximation_main_2 (S.H_dominates_image β) (S.action_membership_equiv.mpr hβ)
      rw [S.involution_is_identity] at this
      exact this.symm
  obtain ⟨q, hqW, hq⟩ := hR.2 hUW _ hy
  have hq' : ∀ i, M.v i (q * (sF i)⁻¹) ≤ 1 ∧ M.red i (q * (sF i)⁻¹) = M.red i (h i * (sF i)⁻¹) :=
    hq
  refine ⟨q, h_phi_set_membership q hqW fun i => (hq' i).1, fun i => ?_⟩
  have hr : M.red i ((q - h i) * (sF i)⁻¹) = 0 := by
    rw [sub_mul, hV.red_sub (hq' i).1 (h_star_proj i).1, (hq' i).2, sub_self]
  have hle : M.v i ((q - h i) * (sF i)⁻¹) ≤ 1 := by
    rw [sub_mul]
    exact Valuation.map_sub_le _ (hq' i).1 (h_star_proj i).1
  have hlt := (hV.extend_valuation_zero i _ hle).mp hr
  rw [h_valuation_scaling] at hlt
  exact (div_lt_one (pos_iff_ne_zero.mpr (h_last_hypothesis i))).mp hlt

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
