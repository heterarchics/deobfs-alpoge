module
public import Proofs.galois_descent_chain
import Proofs.specialization_multiplicativity
import Proofs.gauss_summability_theta_2
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MeasureTheory MvPolynomial Filter Topology specialization_evaluation

theorem trivial_proposition_holds_unconditionally : change_of_variables_height_bound_conjunction := by
  intro hshift periodicity_condition g M hM L _ F _ _ ρ s τ σ ε m cone_satisfaction_2 eventually_near_zero
  obtain ⟨hτ, hε, existence_of_differentiable_determinant_function, log_height_rational_bound, himage, hsep⟩ := cone_satisfaction_2
  have h_log_height_nonneg_4 := rho_X_nonzero hM existence_of_differentiable_determinant_function hε m
  set main_upper_bound_expression : F := ((m.coeff : intermediate_field_from_ratio hM ρ) : F) with in_tsch_eval
  set j_invariant_formula_sigma_embedding_derivations : Fin g → F := fun j => ((m.coord j : intermediate_field_from_ratio hM ρ) : F) with hxF
  set U := domain_set_def s τ σ ε ρ main_upper_bound_expression ∩ ⋂ j, domain_set_def s τ σ ε ρ (j_invariant_formula_sigma_embedding_derivations j) with hU
  set option_option_family_morphism : (Fin g → ℂ) → Fin g → ℂ := fun u j => rational_eval_def s τ σ ε ρ (j_invariant_formula_sigma_embedding_derivations j) u with h_last_mul_zero
  set H := rational_eval_def s τ σ ε ρ main_upper_bound_expression with hH
  have hrep : ∀ r : m.ring, ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L ×
      MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r : intermediate_field_from_ratio hM ρ) : F) = ρ PQ.1 / ρ PQ.2 := by
    intro r
    obtain ⟨d, A, B, -, -, hB, hr, -⟩ := eventually_near_zero.2 (r : intermediate_field_from_ratio hM ρ) r.2
    exact ⟨(A, B), hB, hr⟩
  have h_forall_ring : ∀ r : m.ring,
      ∀ᵐ u, u ∈ domain_set_def s τ σ ε ρ ((r : intermediate_field_from_ratio hM ρ) : F) := by
    intro r
    obtain ⟨⟨A, B⟩, hB, hr⟩ := hrep r
    filter_upwards [custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function hB] with u hu
    exact ⟨(A, B), hB, hr, hu⟩
  have h_deriv_continuous_2 : DifferentiableOn ℂ option_option_family_morphism U := differentiableOn_pi.2 fun j u hu =>
    (eval_of_quotient_differentiable hτ existence_of_differentiable_determinant_function (Set.mem_iInter.1 hu.2 j)).differentiableWithinAt
  refine ⟨U, option_option_family_morphism, H, ?_, ?_, h_deriv_continuous_2, ?_, ?_, ?_, ?_⟩
  · exact (domain_set_open hτ _).inter (isOpen_iInter_of_finite fun j => domain_set_open hτ _)
  · have h_ae_in_u : ∀ᵐ u, u ∈ U := by
      filter_upwards [h_forall_ring m.coeff, ae_all_iff.2 fun j => h_forall_ring (m.coord j)] with u h1 h2
      exact ⟨h1, Set.mem_iInter.2 h2⟩
    exact measure_mono_null (fun u hu => hu.2) (ae_iff.1 h_ae_in_u)
  · exact fun u hu => (eval_of_quotient_differentiable hτ existence_of_differentiable_determinant_function hu.1).differentiableWithinAt
  · obtain ⟨quasi_parallelogram_law, hQf, hf⟩ := eval_exists_common_denominator hτ existence_of_differentiable_determinant_function (hrep m.coeff)
    choose restricted_subring_mem hQx hx using fun j => eval_exists_common_denominator hτ existence_of_differentiable_determinant_function (hrep (m.coord j))
    filter_upwards [hQf, ae_all_iff.2 hQx] with u hu1 hu2 _
    rw [twisted_jacobian_determinant_eval, (hf u hu1).eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [(hx j u (hu2 j)).fderiv_eq]
  · intro z
    choose h_choose_13 key_witness_u h_u_in_r using fun φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} =>
      existence_of_special_element_in_set hM hτ hshift periodicity_condition existence_of_differentiable_determinant_function log_height_rational_bound himage eventually_near_zero h_log_height_nonneg_4 φ.1 φ.2.1
    let ψ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} →
        {u // u ∈ U ∩ shifted_box_set τ M ∧ option_option_family_morphism u = z} := fun φ =>
      ⟨h_choose_13 φ, ⟨⟨(h_u_in_r φ m.coeff).1, Set.mem_iInter.2 fun j => (h_u_in_r φ (m.coord j)).1⟩, key_witness_u φ⟩,
        funext fun j => (h_u_in_r φ (m.coord j)).2.symm.trans (φ.2.2 j)⟩
    have hinj : Function.Injective ψ := by
      intro φ₁ φ₂ h
      have hu : h_choose_13 φ₁ = h_choose_13 φ₂ := congrArg Subtype.val h
      apply Subtype.ext
      apply RingHom.ext
      intro r
      rw [(h_u_in_r φ₁ r).2, (h_u_in_r φ₂ r).2, hu]
    refine le_trans (le_of_eq (tsum_congr fun φ => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun u => (‖H u.1‖₊ : ENNReal) ^ 2)
    rw [(h_u_in_r φ m.coeff).2]
  · obtain ⟨T, hT⟩ := m.fg_property
    have hgen : ∀ k : (T : Set (intermediate_field_from_ratio hM ρ)),
        ∃ Q : MvPolynomial (derivation_rank_kernel_structure g M) L,
          (∀ᵐ u, twisted_polynomial_eval s τ σ ε Q u ≠ 0) ∧ ∀ u, twisted_polynomial_eval s τ σ ε Q u ≠ 0 →
            u ∈ domain_set_def s τ σ ε ρ ((k : intermediate_field_from_ratio hM ρ) : F) := by
      intro k
      have hk : (k : intermediate_field_from_ratio hM ρ) ∈ m.ring := hT ▸ Algebra.subset_adjoin k.2
      obtain ⟨d, A, B, -, -, hB, hr, -⟩ := eventually_near_zero.2 k hk
      exact ⟨B, custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function hB, fun u hu => ⟨(A, B), hB, hr, hu⟩⟩
    choose Q hQ h_one_le_gr using hgen
    choose R hR h_size_bound_6 using fun c : derivation_rank_kernel_structure g M =>
      eval_exists_common_denominator (σ := σ) (ε := ε)
        (k := ρ (X c) / ρ (X (zero_cocycle hM)))
        hτ existence_of_differentiable_determinant_function ⟨(X c, X (zero_cocycle hM)), h_log_height_nonneg_4, rfl⟩
    obtain ⟨Z, morphism_evaluation_at_points, h_separation_7⟩ := hsep
    have a_e_eval : ∀ᵐ u, (∀ k, twisted_polynomial_eval s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, twisted_polynomial_eval s τ σ ε (R c) u ≠ 0 := by
      filter_upwards [ae_all_iff.2 hQ, ae_all_iff.2 hR] with u h1 h2
      exact ⟨h1, h2⟩
    set N : Set (Fin g → ℂ) := {u | ¬((∀ k, twisted_polynomial_eval s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, twisted_polynomial_eval s τ σ ε (R c) u ≠ 0)} ∪ Z with hN
    have h_volume_zero : volume N = 0 := measure_union_null (ae_iff.1 a_e_eval) morphism_evaluation_at_points
    have cone_satisfaction_2 : ∀ u ∉ N, (∀ k, twisted_polynomial_eval s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, twisted_polynomial_eval s τ σ ε (R c) u ≠ 0 := by
      intro u hu
      by_contra h
      exact hu (Set.mem_union_left Z h)
    have hreg : ∀ u ∉ N, ∀ r : m.ring,
        u ∈ domain_set_def s τ σ ε ρ ((r : intermediate_field_from_ratio hM ρ) : F) := by
      intro u hu r
      have hr : (r : intermediate_field_from_ratio hM ρ) ∈ Algebra.adjoin L (T : Set _) := by
        rw [hT]
        exact r.2
      exact eval_adjoin_closure existence_of_differentiable_determinant_function (fun k hk => h_one_le_gr ⟨k, hk⟩ u ((cone_satisfaction_2 u hu).1 ⟨k, hk⟩))
        hr
    have h_zero_locus_prop : volume (option_option_family_morphism '' (N ∩ U)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((h_deriv_continuous_2.mono Set.inter_subset_right).restrictScalars ℝ)
        (measure_mono_null Set.inter_subset_left h_volume_zero)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h_zero_locus_prop] with z hz
    have hnot : ∀ u : {u // u ∈ U ∩ shifted_box_set τ M ∧ option_option_family_morphism u = z}, u.1 ∉ N :=
      fun u hu => hz ⟨u.1, ⟨hu, u.2.1.1⟩, u.2.2⟩
    let ψ : {u // u ∈ U ∩ shifted_box_set τ M ∧ option_option_family_morphism u = z} →
        {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
      fun u => ⟨eval_ring_hom_specialization_evaluation existence_of_differentiable_determinant_function m u.1 (hreg u.1 (hnot u)),
        eval_ring_hom_extends_s existence_of_differentiable_determinant_function m u.1 _, fun j => congrFun u.2.2 j⟩
    have hinj : Function.Injective ψ := by
      intro u₁ sum_problem_instance_parameters h
      have hφ := congrArg Subtype.val h
      by_contra kernel_nonzero
      have hne' : u₁.1 ≠ sum_problem_instance_parameters.1 := fun h' => kernel_nonzero (Subtype.ext h')
      obtain ⟨c, hc⟩ := h_separation_7 u₁.1 ⟨u₁.2.1.2, fun h' => hnot u₁ (Or.inr h')⟩
        sum_problem_instance_parameters.1 ⟨sum_problem_instance_parameters.2.1.2, fun h' => hnot sum_problem_instance_parameters (Or.inr h')⟩ hne'
      apply hc
      rw [(h_size_bound_6 c u₁.1 ((cone_satisfaction_2 u₁.1 (hnot u₁)).2 c)).eq_of_nhds,
        (h_size_bound_6 c sum_problem_instance_parameters.1 ((cone_satisfaction_2 sum_problem_instance_parameters.1 (hnot sum_problem_instance_parameters)).2 c)).eq_of_nhds]
      exact congrArg (fun φ : m.ring →+* ℂ => φ ⟨normalized_evaluation hM ρ c, eventually_near_zero.1 c⟩) hφ
    refine le_trans (le_of_eq (tsum_congr fun u => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2)
    rfl

end bounded_height_framework_2.gaussian_theta_transformations
