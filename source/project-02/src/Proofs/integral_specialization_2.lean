import Proofs.scaled_span_lattice
import Proofs.scaled_pair_decomposition

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem main_result_prop_b_integral_section_main : prop_a_degree_injection_implies_specialization_condition := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d hF hc hd
  have hpre := hP.model.pre
  set τ : Ω := t - algebraMap L Ω c with tau_def_proof
  obtain ⟨one_then_delta, hdt, hdc, hlift⟩ := hE.lift
  have h_gen_diff_eq_one : one_then_delta τ = 1 := by simp [tau_def_proof, hdt, hdc]
  have g_nonzero_tau : τ ≠ 0 := fun h => by simp [h] at h_gen_diff_eq_one
  have w_taylor_bound : algebraMap Ω F τ ≠ 0 := by simpa using g_nonzero_tau
  have a_tau_in_set : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, h_gen_diff_eq_one, map_one]
  have h_dual_deriv_2 : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have h_lifted_eq : ratio_pair E.a E.X.D (algebraMap Ω F τ) = ((algebraMap Ω F τ)⁻¹, 0) := by
    simp [ratio_pair, a_tau_in_set, h_dual_deriv_2]
  obtain ⟨⟨hK0, -, -⟩, -⟩ := o.valuation_extension_property_via_adjoin.m_condition_existence_2 L Ω F t hB E.X b S M hpre
  have h_c0 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have co_intertwining := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.cond_reduced_basis_2 L Ω F t hB E.X b S M hpre
  have hbase : ratio_pair E.a E.X.D (algebraMap Ω F τ) ∈ log_derivative_set E d := by
    obtain ⟨i, hi, hiφ⟩ := hd.base
    exact ⟨i, hi, by rw [hiφ]⟩
  refine ⟨fun β hβ => ?_, fun β V hV => ⟨h_lifted_eq ▸ hbase, ?_⟩⟩
  · have hn : β ∈ S.count_in_N := hP.sub hβ
    have h_dominates_image_2 : S.H_dominates_image β ∈ S.count_in_N := by
      simp only [galois_frame_structure.count_in_N, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.involution_is_identity] at hn ⊢
      exact fun e => hn e.symm
    have hgx : M.gen E.X β = M.par β / E.X.D (M.par β) := by simp [reduction_problem_data.gen, hn]
    have hgy : M.gen E.X (S.H_dominates_image β) = M.par (S.H_dominates_image β) / E.X.D (M.par (S.H_dominates_image β)) := by simp [reduction_problem_data.gen, h_dominates_image_2]
    have h_gen_bound := (hg1 β hn).1
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 hn
    have hx0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have hy0 : M.par (S.H_dominates_image β) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have rep_zero_witness : E.X.D (M.par β) ≠ 0 := fun h => h_c0 β (by rw [hgx, h, div_zero])
    have h_d_eq_eval : E.X.D (M.par (S.H_dominates_image β)) ≠ 0 := fun h => h_c0 (S.H_dominates_image β) (by rw [hgy, h, div_zero])
    have hrel : M.par β * E.X.D (M.par (S.H_dominates_image β)) + M.par (S.H_dominates_image β) * E.X.D (M.par β) = 0 := by
      have := congrArg E.X.D hw
      rw [Derivation.leibniz, E.X.D.map_algebraMap] at this
      simpa [smul_eq_mul] using this
    have hA' : ∑ j, E.κ j • lam (S.H_dominates_image β) j =
        ∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.H_dominates_image β))) := by
      simp only [hF.iterated_99_composition β, smul_add, Finset.sum_add_distrib]
      congr 1
      simp [hβ, smul_ite]
    have complexification_tensor_lift := hc.lift β
    have hL2 := hc.lift (S.H_dominates_image β)
    have h_key_input : M.par (S.H_dominates_image β) ∈ M.computable_with_exp_bound β := M.module_map_invariance β ▸ (hpre.par (S.H_dominates_image β)).1
    have hK := hc.keep β _ h_key_input
    rw [hA', h_gen_bound] at hL2
    have v1 := complexification_tensor_lift.2.2
    have v2 := hL2.2.1
    have vK := hK.2.2
    have valuation_span_power_height_bound : M.v (S.H_dominates_image β).1 (M.par (S.H_dominates_image β)) = 1 := (co_intertwining (S.H_dominates_image β)).2.2.1
    have fiber_product_construction : algebraMap Ω F (τ * E.κ (io β)) =
        -(M.par β * M.par (S.H_dominates_image β)) * (τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) /
          M.gen E.X β + τ • (∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.H_dominates_image β))) -
            E.a (M.par (S.H_dominates_image β)) / E.X.D (M.par (S.H_dominates_image β))) / -M.gen E.X β) -
          M.par β * τ • (E.a (M.par (S.H_dominates_image β)) - E.a (M.par β) / E.X.D (M.par β) * E.X.D (M.par (S.H_dominates_image β))) := by
      simp only [Algebra.smul_def, map_mul, hgx]
      linear_combination (norm := skip) (-(algebraMap Ω F τ) * (E.a (M.par β) / E.X.D (M.par β) -
        E.a (M.par (S.H_dominates_image β)) / E.X.D (M.par (S.H_dominates_image β)))) * hrel
      field_simp
      ring
    rw [← hpre.ext (S.H_dominates_image β).1, fiber_product_construction]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, map_mul, valuation_span_power_height_bound, mul_one]
      exact mul_le_of_le_one_right zero_le ((Valuation.map_add _ _ _).trans (max_le v1 v2))
    · rw [map_mul]
      exact mul_le_of_le_one_right zero_le vK
  · set p := M.par β with hp
    set q := E.a p / E.X.D p with hq
    set g := M.gen E.X β with hgd
    set A : F := ∑ j, E.κ j • lam β j with normalized_cross_term
    have hg0 : g ≠ 0 := h_c0 β
    set T : Submodule V (F × F) := Submodule.span V (log_derivative_set E d) with hT
    have lifted_element_in_t : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, z • ratio_pair E.a E.X.D φ ∈ T := by
      rintro φ ⟨j, hj, rfl⟩ z hz
      exact T.smul_mem (⟨z, hz⟩ : V) (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hcst : ∀ z ∈ V, (z / algebraMap Ω F τ, (0 : F)) ∈ T := by
      intro z hz
      obtain ⟨j, hj, h_base_result⟩ := hd.base
      have := lifted_element_in_t _ ⟨j, hj, h_base_result⟩ z hz
      convert this using 1
      rw [h_lifted_eq]
      simp [div_eq_mul_inv]
    have hw0 := hV _ (hc.lift β)
    have hX : (A / g, 1 / g) ∈ T := by
      have hsplit : (A / g, 1 / g) = (q / g, 1 / g) + ((τ • (A - q) / g) / algebraMap Ω F τ, 0) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Algebra.smul_def]
          field_simp
          ring
        · simp
      rw [hsplit]
      refine T.add_mem ?_ (hcst _ hw0)
      by_cases hn : β ∈ S.count_in_N
      · have hgen : g = p / E.X.D p := by simp [hgd, reduction_problem_data.gen, hn, hp]
        rcases scaled_pair_decomposition_2.quotient_pair_dichotomy E.a E.X.D   p q hq with h | h
        · rw [hgen, h]
          obtain ⟨j, hj, h_base_result⟩ := hd.node β hn
          simpa using lifted_element_in_t _ ⟨j, hj, h_base_result⟩ 1 V.one_mem
        · rw [hgen, h]
          exact T.zero_mem
      · obtain ⟨j, hj, phi_in_o, h_d, -, hinv⟩ := hd.smooth β hn
        have hk := hV _ (hc.keep β j.φ phi_in_o)
        have phi_bound : j.φ ≠ 0 := fun h => h_d (by simp [h])
        rw [scaled_pair_decomposition_2.scaled_pair_decomposition E.a E.X.D j.φ q g (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) w_taylor_bound phi_bound h_d
          (Algebra.smul_def _ _)]
        refine T.sub_mem (lifted_element_in_t _ ⟨j, hj, rfl⟩ _ (mul_mem (hV _ phi_in_o) (hV _ hinv))) ?_
        exact hcst _ (mul_mem hk (hV _ hinv))
    have h_preservation_2 : valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ (lam β, 1) = g • (A / g, 1 / g) := by
      simp only [valuation_subring_ring_hom_quadratic_adjoin_valuation, Prod.smul_mk, smul_eq_mul]
      refine Prod.ext ?_ ?_
      · simp only [normalized_cross_term]
        field_simp
      · field_simp
    rw [h_preservation_2]
    exact smul_span_membership g (fun s hs => smul_mem_scaled_span g hs) hX

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
