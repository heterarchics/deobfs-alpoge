import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds
import Proofs.symplectic_mobius_action
import Proofs.symplectic_quadratic_bounds
import Proofs.homogeneous_norm_relation

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex

variable {g : ℕ}

private theorem action_mul (γ δ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one (γ * δ).1 τ = H_det_one γ.1 (H_det_one δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := helper_lemma g
  have hmul : int_to_rat_matrix (γ * δ).1 = int_to_rat_matrix γ.1 * int_to_rat_matrix δ.1 := by
    exact Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, hmul, ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1]

private theorem mulVec_one_x (τ : valuation_ring_structure g) : H_det_one (1 : multiplicative_submultiplicative g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := helper_lemma g
  have house_one_le_one_house_function_and_theta_polynomials : int_to_rat_matrix (1 : multiplicative_submultiplicative g).1 = 1 := by simp [int_to_rat_matrix]
  rw [h1, house_one_le_one_house_function_and_theta_polynomials, (h3 τ).1]

private theorem action_closure (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) : H_det_one γ.1 τ ∈ symm_implies g := by
  obtain ⟨h1, h2, -, h4⟩ := helper_lemma g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem action_continuous_on_domain (γ : multiplicative_submultiplicative g) : ContinuousOn (H_det_one γ.1) (symm_implies g) := by
  obtain ⟨h1, h2, -, h4⟩ := helper_lemma g
  have : H_det_one γ.1 = mobius_transform_matrix_quadratic_form_bounds (int_to_rat_matrix γ.1) := funext fun τ => h1 γ.1 τ
  rw [this]
  exact (h4 _ (h2 γ).1).1

private theorem norm_inequality_under_permutation {M : ℕ} {σ τ : valuation_ring_structure g} (π : extended_index_type_sieve_bilinear_intersection_axioms g M ≃ extended_index_type_sieve_bilinear_intersection_axioms g M) (ζ : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (s : ℂ) (h : ∀ i, rational_theta_series M σ (π i) = s * ζ i * rational_theta_series M τ i)
    (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) :
    ‖rational_theta_series M σ‖ ≤ ‖s‖ * ‖rational_theta_series M τ‖ ∧
      ‖chi_extended M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ T.card * ‖chi_extended M T τ‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [← π.apply_symm_apply j, h, norm_mul, norm_mul, hζ, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  · simp only [chi_extended, Finset.prod_map, Equiv.coe_toEmbedding, h, norm_prod, norm_mul, hζ,
      Finset.prod_mul_distrib, Finset.prod_const, norm_pow, one_pow, mul_one]

theorem opaque_proposition_trivial_proof : hypothesis_b_height_bound_dynamical_systems := by
  intro g M 𝒯 hL ε hε
  obtain ⟨-, hnormal, hfin, -⟩ := index_type_option_holds g M 𝒯 hL
  obtain ⟨hM, -, c, c', -, hc', hcc, -, h_main_bound_3, -, hB⟩ := hL
  obtain ⟨-, h_equiv, h_compact_2, -, -⟩ := main_finiteness_implies_coordinate_dependence_bound g
  obtain ⟨C, δ, hδ, h_frobenius_defect_eq⟩ := hB.decay
  set R : ℝ := -Real.log (ε * δ ^ 4 ^ g / C) / δ with hR
  set K₀ : Set (valuation_ring_structure g) := {σ | hermite_reduction_conditions c' σ ∧ sum_of_diagonal_imaginary_parts σ ≤ R}
  have symm_implies_g : K₀ ⊆ symm_implies g := fun σ hσ => hσ.1.1
  set reps : Set (multiplicative_submultiplicative g) := Set.range fun q : multiplicative_submultiplicative g ⧸ stab_u g M => q.out
  have reps_finite : reps.Finite := Set.finite_range _
  refine ⟨⋃ r ∈ reps, H_det_one r.1 '' K₀, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun r _ => Set.image_subset_iff.2 fun σ hσ => action_closure r (symm_implies_g hσ)
  · exact reps_finite.isCompact_biUnion fun r _ =>
      (h_compact_2 c' R hc').image_of_continuousOn ((action_continuous_on_domain r).mono symm_implies_g)
  intro T hT τ hτ hineq
  obtain ⟨γ, hγ⟩ := h_main_bound_3 τ hτ
  have hσ : hermite_reduction_conditions c' (H_det_one γ.1 τ) := h_equiv c c' _ hc' hcc hγ
  obtain ⟨π, ζ, hζ, h_finset_property, hs⟩ := hB.mono γ
  obtain ⟨s, -, hsi⟩ := hs τ hτ
  have zeta_norm_one : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))
  obtain ⟨hnorm, h_eval_product⟩ := norm_inequality_under_permutation π ζ zeta_norm_one s hsi T
  rw [hB.card T hT] at h_eval_product
  have h_ratio_in_oval : ε * ‖rational_theta_series M (H_det_one γ.1 τ)‖ ^ 4 ^ g ≤ ‖chi_extended M (T.map π.toEmbedding) (H_det_one γ.1 τ)‖ := by
    rw [h_eval_product]
    calc ε * ‖rational_theta_series M (H_det_one γ.1 τ)‖ ^ 4 ^ g ≤ ε * (‖s‖ * ‖rational_theta_series M τ‖) ^ 4 ^ g := by gcongr
      _ = ‖s‖ ^ 4 ^ g * (ε * ‖rational_theta_series M τ‖ ^ 4 ^ g) := by ring
      _ ≤ ‖s‖ ^ 4 ^ g * ‖chi_extended M T τ‖ := by gcongr
  obtain ⟨⟨i, hi⟩, -, index_component⟩ := h_frobenius_defect_eq _ hσ
  have ideal_restriction_norm_bound : ε * δ ^ 4 ^ g ≤ C * Real.exp (-(δ * sum_of_diagonal_imaginary_parts (H_det_one γ.1 τ))) := by
    calc ε * δ ^ 4 ^ g ≤ ε * ‖rational_theta_series M (H_det_one γ.1 τ)‖ ^ 4 ^ g := by
          gcongr
          exact hi.trans (norm_le_pi_norm _ i)
      _ ≤ _ := h_ratio_in_oval
      _ ≤ _ := index_component _ (h_finset_property T hT)
  have hpos : 0 < ε * δ ^ 4 ^ g := by positivity
  have hC : 0 < C := by
    by_contra hC
    have : C * Real.exp (-(δ * sum_of_diagonal_imaginary_parts (H_det_one γ.1 τ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.exp_pos _).le
    linarith
  have pred_trace : sum_of_diagonal_imaginary_parts (H_det_one γ.1 τ) ≤ R := by
    have h1 : ε * δ ^ 4 ^ g / C ≤ Real.exp (-(δ * sum_of_diagonal_imaginary_parts (H_det_one γ.1 τ))) := by
      rw [div_le_iff₀ hC]; linarith
    have h2 := Real.log_le_log (div_pos hpos hC) h1
    rw [Real.log_exp] at h2
    rw [hR, le_div_iff₀ hδ]
    linarith
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (stab_u g M) γ⁻¹
  set r : multiplicative_submultiplicative g := (QuotientGroup.mk γ⁻¹ : multiplicative_submultiplicative g ⧸ stab_u g M).out
  refine ⟨r * h⁻¹ * r⁻¹, hnormal.conj_mem _ (inv_mem h.2) r, H_det_one r.1 (H_det_one γ.1 τ),
    Set.mem_biUnion ⟨_, rfl⟩ ⟨_, ⟨hσ, pred_trace⟩, rfl⟩, ?_⟩
  have bounded_dependence_5 : H_det_one γ.1 τ ∈ symm_implies g := hσ.1
  rw [← action_mul _ _ bounded_dependence_5, ← action_mul _ _ hτ]
  have : r * h⁻¹ * r⁻¹ * r * γ = 1 := by rw [hh, Subgroup.coe_inv]; group
  rw [this, mulVec_one_x]

end matrix_quadratic_form_bounds
