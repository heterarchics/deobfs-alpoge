import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem poly_from_subset_coefficients : prop_imp_chain_b := by
  intro hc hK hSK main_implication_20 k F _ _ _ _ X hg Q
  have hM := hc.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hc.multiplicative_to_additive_valuation
  have hC := hc.trivial_on_base
  have hV := hc.val_residue_approx
  have hK0 : ∀ P', Q.list_not_in_image P' → Q.Y.K P' = 0 := fun P' hm => ((hSK k F X hg Q).2 P' hm).1
  have uniq : ∀ Δ₁ Δ₂ : valuation_subring_data_reduced_basis_valuation Q.Φ Q.G, Q.equivariance_condition_scaled_gamma_and_measure_construction Δ₁ → Q.equivariance_condition_scaled_gamma_and_measure_construction Δ₂ → Δ₁ = Δ₂ := by
    intro Δ₁ Δ₂ h₁ h₂
    by_contra kernel_nonzero
    have hm₁ : ∀ f, Δ₁.upper_tail_sup 0 (Q.j f) := h₁.1
    have hm₂ : ∀ f, Δ₂.upper_tail_sup 0 (Q.j f) := h₂.1
    obtain ⟨E, hE⟩ : ∃ E : divisor_data Q.Φ Q.G, E = (3 : ℤ) • Q.Y.K - Finsupp.single Δ₂ 1 := ⟨_, rfl⟩
    have hg' : (2 : ℤ) ≤ genus_2 Q.Φ Q.G := by rw [Q.v_rank_eq_g]; exact_mod_cast hg
    have total_coeff_degree : 2 * (genus_2 Q.Φ Q.G : ℤ) ≤ E.degree_2 := by
      rw [hE, degree_sub, degree_smul, witt_vector_single_valuation, hc.rank_formula_3 _ _ Q.Y]
      linarith
    obtain ⟨q, h_q_exists_10, zero_character_bounded_denominator, h_valuation_nonneg_2⟩ := ((hK Q.Φ Q.G Q.Y).2 E).2.2.2.2.1 total_coeff_degree Δ₁
    have h_prob_indep_bound : E Δ₂ = -1 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₂ h₂.1, Finsupp.single_eq_same]
      norm_num
    have h_approx_condition : E Δ₁ = 0 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₁ h₁.1, Finsupp.single_eq_of_ne kernel_nonzero]
      norm_num
    have hq3 : q ∈ Q.Y.R 3 0 := by
      refine frame_rank_monotone hc.valuation_ring_membership ?_ h_q_exists_10
      rw [Finsupp.le_def]
      intro P
      have h0 : (0 : ℤ) ≤ Finsupp.single Δ₂ 1 P := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      rw [hE, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero]
      linarith
    rw [(main_implication_20 k F X hg Q).2.2 3 (by norm_num)] at hq3
    have F_a_relation : ∀ g ∈ Submodule.span Q.Φ (Q.j '' X.R 3 0), Δ₁.upper_tail_sup 0 g ∧ Δ₂.upper_tail_sup 0 g ∧ Δ₁.val g = Δ₂.val g := by
      intro g hgs
      induction hgs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, -, rfl⟩ := hx
        exact ⟨hm₁ f, hm₂ f, by rw [h₁.2 f, h₂.2 f]⟩
      | zero =>
        have e₁ := Δ₁.val_algebraMap_eq_id hM hA hC hV 0
        have e₂ := Δ₂.val_algebraMap_eq_id hM hA hC hV 0
        rw [map_zero] at e₁ e₂
        exact ⟨Δ₁.zero_base_valuation_arithmetic_laurent_series 0, Δ₂.zero_base_valuation_arithmetic_laurent_series 0, by rw [e₁, e₂]⟩
      | add x y _ _ hx hy =>
        exact ⟨hA _ _ Δ₁ 0 _ _ hx.1 hy.1, hA _ _ Δ₂ 0 _ _ hx.2.1 hy.2.1, by
          rw [Δ₁.val_add_height_bound_valuation_framework hM hA hC hV hx.1 hy.1, Δ₂.val_add_height_bound_valuation_framework hM hA hC hV hx.2.1 hy.2.1, hx.2.2, hy.2.2]⟩
      | smul c x _ hx =>
        rw [Algebra.smul_def]
        have g₁ := Δ₁.zero_algebraMap hC c
        have g₂ := Δ₂.zero_algebraMap hC c
        refine ⟨by simpa using Δ₁.field_valuation_mul hM g₁ hx.1, by simpa using Δ₂.field_valuation_mul hM g₂ hx.2.1, ?_⟩
        rw [Δ₁.valuation_val_mul hM hA hC hV g₁ hx.1, Δ₂.valuation_val_mul hM hA hC hV g₂ hx.2.1, Δ₁.val_algebraMap_eq_id hM hA hC hV,
          Δ₂.val_algebraMap_eq_id hM hA hC hV, hx.2.2]
    have key := F_a_relation q hq3
    have independent_on_Z := (hc.valuation_ring_membership _ _ E q).1 h_q_exists_10
    have h2 : Δ₂.upper_tail_sup 1 q := by have := independent_on_Z Δ₂; rwa [h_prob_indep_bound, neg_neg] at this
    have global_presentation_existence_conjecture_trivial : Δ₂.val q = 0 := Δ₂.val_one_eq hM hA hC hV (by rwa [map_zero, sub_zero])
    have h1 := Δ₁.val_residue_exists hV key.1
    rw [key.2.2, global_presentation_existence_conjecture_trivial, map_zero, sub_zero, Δ₁.iff_le_valuation zero_character_bounded_denominator] at h1
    rw [h_approx_condition, add_zero] at h_valuation_nonneg_2
    omega
  let φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
  let ev := Algebra.TensorProduct.productMap (AlgHom.id k Q.Φ) Q.i
  let ψ := AlgEquiv.ofInjective φ Q.inj
  let eval2_vanishing_specialized : φ.range.toSubring →+* Q.Φ := ev.toRingHom.comp (ψ.symm : φ.range →+* Q.Φ ⊗[k] F)
  have hφ : ∀ (c : Q.Φ) (f : F), φ (c ⊗ₜ f) = algebraMap Q.Φ Q.G c * Q.j f := fun c f => by
    simp [φ, Algebra.TensorProduct.productMap_apply_tmul]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (c : Q.Φ) (f : F), ev (c ⊗ₜ f) = c * Q.i f := fun c f => by
    simp [ev, Algebra.TensorProduct.productMap_apply_tmul]
  have hI : RingHom.ker eval2_vanishing_specialized ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have mem_adjoin : ∀ x, φ x ∈ φ.range.toSubring := fun x => AlgHom.mem_range_self φ x
  have hdiff : ∀ f : F, Q.j f - algebraMap Q.Φ Q.G (Q.i f) ∈ B.nonunits := by
    intro f
    refine hIB ⟨ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1), ?_, ?_⟩
    · show ev (ψ.symm (ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1))) = 0
      rw [AlgEquiv.symm_apply_apply, map_sub, homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2, one_mul, map_one, mul_one, sub_self]
    · show ((ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1) : φ.range) : Q.G) = _
      rw [AlgEquiv.ofInjective_apply, map_sub, hφ, hφ, map_one, one_mul, map_one, mul_one]
  have h_valuation_bound_11 : ∀ f : F, Q.j f ∈ B := fun f => by
    have := hAB (mem_adjoin (1 ⊗ₜ f))
    rwa [hφ, map_one, one_mul] at this
  have h_nonvanishing_14 : ∀ c : Q.Φ, algebraMap Q.Φ Q.G c ∈ B := fun c => by
    have := hAB (mem_adjoin (c ⊗ₜ 1))
    rwa [hφ, map_one, mul_one] at this
  have kernel_nonzero : B ≠ ⊤ := by
    intro htop
    have h := (B.mem_nonunits_iff_or).1 (hdiff X.x)
    rw [htop] at h
    rcases h with h | h
    · have := congrArg Q.Y.D h
      rw [map_sub, ← Q.frame.1, Q.Y.hD, Derivation.map_algebraMap, sub_zero, map_zero] at this
      exact one_ne_zero this
    · exact h (ValuationSubring.mem_top _)
  let Δ : valuation_subring_data_reduced_basis_valuation Q.Φ Q.G := ⟨B, h_nonvanishing_14, kernel_nonzero⟩
  have h_upper_tail_sup_4 : ∀ x ∈ B.nonunits, Δ.upper_tail_sup 1 x := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    have hxB : x ∈ B := (B.valuation_le_one_iff x).1 ((B.mem_nonunits_iff.1 hx).le)
    have hinv : x⁻¹ ∉ B := ((B.mem_nonunits_iff_or).1 hx).resolve_left hx0
    have h0 : 0 ≤ Δ.to_fin_conversion x := (Δ.iff_le_valuation hx0).1 ((hc.valuation_ring_char _ _ Δ x).1 hxB)
    right
    by_contra hlt
    have hx1 : Δ.to_fin_conversion x⁻¹ = 0 := by rw [Δ.valuation_inv_negates hM hx0]; omega
    exact hinv ((hc.valuation_ring_char _ _ Δ x⁻¹).2 (Or.inr hx1.symm.le))
  have hΔ : Q.equivariance_condition_scaled_gamma_and_measure_construction Δ := by
    refine ⟨fun f => (hc.valuation_ring_char _ _ Δ (Q.j f)).1 (h_valuation_bound_11 f), fun f => Δ.val_one_eq hM hA hC hV (h_upper_tail_sup_4 _ (hdiff f))⟩
  exact ⟨Δ, hΔ, fun Δ' h' => uniq Δ' Δ h' hΔ⟩

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
