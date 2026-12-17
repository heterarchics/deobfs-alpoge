import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.group_action_height_bounds
variable {g : ℕ}

private theorem action_preserves_set_membership (hL2 : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one γ.1 τ ∈ symm_implies g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem action_multiplicative_compatibility (hL2 : inductive_hypothesis) (a b : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one (a * b).1 τ = H_det_one a.1 (H_det_one b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hq : int_to_rat_matrix (a * b).1 = int_to_rat_matrix a.1 * int_to_rat_matrix b.1 := by
    show (a.1 * b.1).map (Int.castRingHom ℚ) = a.1.map (Int.castRingHom ℚ) * b.1.map (Int.castRingHom ℚ)
    exact Matrix.map_mul
  rw [h1, h1, h1, hq, ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1]

private theorem group_action_identity_group_action_lie_algebra_2 (hL2 : inductive_hypothesis) (τ : valuation_ring_structure g) : H_det_one (1 : multiplicative_submultiplicative g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have hq : int_to_rat_matrix (1 : multiplicative_submultiplicative g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h1, hq, (h3 τ).1]

private theorem action_image_invariant_under_subgroup (hL2 : inductive_hypothesis) {Γ : Subgroup (multiplicative_submultiplicative g)} {δ : multiplicative_submultiplicative g} (hδ : δ ∈ Γ)
    {D : Set (valuation_ring_structure g)} (hD : D ⊆ symm_implies g) : H_det_one δ.1 '' orbit_action Γ D = orbit_action Γ D := by
  ext x
  constructor
  · rintro ⟨_, ⟨η, hη, y, hy, rfl⟩, rfl⟩
    exact ⟨δ * η, Γ.mul_mem hδ hη, y, hy, (action_multiplicative_compatibility hL2 δ η (hD hy)).symm⟩
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨H_det_one (δ⁻¹ * η).1 y, ⟨δ⁻¹ * η, Γ.mul_mem (Γ.inv_mem hδ) hη, y, hy, rfl⟩, ?_⟩
    rw [← action_multiplicative_compatibility hL2 _ _ (hD hy), mul_inv_cancel_left]

private theorem orbit_conjugation_identity (hL2 : inductive_hypothesis) {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Γ.Normal) (γ : multiplicative_submultiplicative g)
    {D : Set (valuation_ring_structure g)} (hD : D ⊆ symm_implies g) : orbit_action Γ D = H_det_one γ⁻¹.1 '' orbit_action Γ (H_det_one γ.1 '' D) := by
  ext x
  constructor
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨H_det_one (γ * η * γ⁻¹).1 (H_det_one γ.1 y),
      ⟨γ * η * γ⁻¹, hΓ.conj_mem η hη γ, H_det_one γ.1 y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [← action_multiplicative_compatibility hL2 _ _ (hD hy), ← action_multiplicative_compatibility hL2 _ _ (hD hy)]
    congr 2
    group
  · rintro ⟨_, ⟨η, hη, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨γ⁻¹ * η * γ, by simpa using hΓ.conj_mem η hη γ⁻¹, y, hy, ?_⟩
    rw [← action_multiplicative_compatibility hL2 _ _ (hD hy), ← action_multiplicative_compatibility hL2 _ _ (hD hy), mul_assoc]

private theorem orbit_well_defined_on_cosets (hL2 : inductive_hypothesis) {Γ : Subgroup (multiplicative_submultiplicative g)} {ρ ρ' : multiplicative_submultiplicative g}
    (h : (QuotientGroup.mk ρ : multiplicative_submultiplicative g ⧸ Γ) = QuotientGroup.mk ρ') {D : Set (valuation_ring_structure g)} (hD : D ⊆ symm_implies g) :
    H_det_one ρ.1 '' orbit_action Γ D = H_det_one ρ'.1 '' orbit_action Γ D := by
  have hδ : ρ⁻¹ * ρ' ∈ Γ := QuotientGroup.eq.1 h
  have hO : orbit_action Γ D ⊆ symm_implies g := by
    rintro _ ⟨η, -, y, hy, rfl⟩
    exact action_preserves_set_membership hL2 η (hD hy)
  calc H_det_one ρ.1 '' orbit_action Γ D = H_det_one ρ.1 '' (H_det_one (ρ⁻¹ * ρ').1 '' orbit_action Γ D) := by
        rw [action_image_invariant_under_subgroup hL2 hδ hD]
    _ = H_det_one (ρ * (ρ⁻¹ * ρ')).1 '' orbit_action Γ D := by
        rw [Set.image_image]
        exact Set.image_congr fun x hx => (action_multiplicative_compatibility hL2 _ _ (hO hx)).symm
    _ = H_det_one ρ'.1 '' orbit_action Γ D := by rw [mul_inv_cancel_left]

private theorem mv_polynomial_eval_continuous_on_domain {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))}
    (hB : Base g M c 𝒯) (P : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ) :
    ContinuousOn (fun τ : valuation_ring_structure g => eval (rational_theta_series M τ) P) (symm_implies g) := by
  have h : ContinuousOn (fun τ : valuation_ring_structure g => rational_theta_series M τ) (symm_implies g) :=
    continuousOn_pi.2 fun i => (hB.c_prime_is_valid i).continuousOn
  exact (MvPolynomial.continuous_eval P).comp_continuousOn h

end matrix_quadratic_form_bounds.group_action_height_bounds

open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.group_action_height_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_result_from_hypotheses : matrix_quadratic_form_bounds.inverse_sq_list → matrix_quadratic_form_bounds.inductive_hypothesis → matrix_quadratic_form_bounds.galois_gl_finite_fiber → matrix_quadratic_form_bounds.axiom_dimension_formula → matrix_quadratic_form_bounds.axiom_equivariance → matrix_quadratic_form_bounds.special_element_in_closure → matrix_quadratic_form_bounds.axiom_finite_centers_finite → matrix_quadratic_form_bounds.index_type_option → matrix_quadratic_form_bounds.primality_on_support → matrix_quadratic_form_bounds.F.base_case_prop → matrix_quadratic_form_bounds.lie_lattice_transfer_property_matrix_quadratic_form_bounds → matrix_quadratic_form_bounds.spec_condition_a → matrix_quadratic_form_bounds.spec_condition_b → matrix_quadratic_form_bounds.spec_condition_c := by
  intro complexification_tensor_lift_2 hL2 _ lie_decomp axiom_equivariance_3 h_intro_145 h_bound_98 hA2 h_bound_103 h_one_le_pow lie_lattice_transfer valuation_subring_integral f_3 g M 𝒯 hl h_extra_63
  obtain ⟨hM, -, c, c', -, hc', hcc, -, h_main_bound_3, -, hB⟩ := id hl
  obtain ⟨hstab, hnormal, h_third, kernel_nonzero, -, h_stability, -, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have h_omega_subset : ∀ 𝔥 : Lie g, h_omega_set 𝔥 ⊆ symm_implies g := fun _ _ hx => hx.1
  have h_ih_result_6 : ∀ 𝔥 : Lie g, F.homogeneous_span_condition (rational_theta_series M) F.algebraic_closure_Q_galois_stabilizer_arithmetic (orbit_action (stab_u g M) (h_omega_set 𝔥)) := by
    intro 𝔥
    refine (h_one_le_pow (valuation_ring_structure g) (extended_index_type_sieve_bilinear_intersection_axioms g M) (symm_implies g) (rational_theta_series M)).2 F.algebraic_closure_Q_galois_stabilizer_arithmetic _ {x ∈ orbit_action (stab_u g M) (h_omega_set 𝔥) | trivial_ad_span_condition x}
      (fun x hx => hx.1) (fun x hx => ⟨kernel_nonzero x hx.2.1, fun c₀ c => (valuation_subring_integral g M hM h_extra_63).2 x hx.2 c₀ c⟩) ?_
    rintro f ⟨k, P, -, -, rfl⟩ hf _ ⟨γ, hγ, τ', hτ', rfl⟩
    obtain ⟨h_exists_dom, h_sieve_bound_4, hdom⟩ := (lie_decomp g τ').1 𝔥 hτ'
    have h_forall_i_4 := h_intro_145 g h_exists_dom τ' h_sieve_bound_4
    rw [hdom] at h_forall_i_4
    have hact : H_det_one γ.1 = mobius_transform_matrix_quadratic_form_bounds (int_to_rat_matrix γ.1) := funext (h1 γ.1)
    have hcont : ContinuousOn (fun x => eval (rational_theta_series M (H_det_one γ.1 x)) P) (symm_implies g) := by
      rw [hact]
      exact (matrix_quadratic_form_bounds.group_action_height_bounds.mv_polynomial_eval_continuous_on_domain hB P).comp ((h4 _ (h2 γ).1).1)
        fun x hx => ((h4 _ (h2 γ).1).2 x hx).1
    have morphism_evaluation_at_points : {x ∈ h_omega_set 𝔥 | trivial_ad_span_condition x} ⊆ symm_implies g := fun x hx => hx.1.1
    have hmem := ContinuousWithinAt.mem_closure_image ((hcont τ' (h_omega_subset 𝔥 hτ')).mono morphism_evaluation_at_points) h_forall_i_4
    have hsub : (fun x => eval (rational_theta_series M (H_det_one γ.1 x)) P) '' {x ∈ h_omega_set 𝔥 | trivial_ad_span_condition x} ⊆ {0} := by
      rintro _ ⟨x, ⟨hx, h_mem_cond⟩, rfl⟩
      refine hf (H_det_one γ.1 x) ⟨⟨γ, hγ, x, hx, rfl⟩, ?_⟩
      rw [hact]
      exact ((axiom_equivariance_3 g _ (h2 γ).1).2.1 x hx.1).2.2 h_mem_cond
    have h0 := closure_mono hsub hmem
    rw [closure_singleton] at h0
    exact h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨τ₀, h_tau0_nonneg⟩ := ((complexification_tensor_lift_2 g).2.2.2 : (symm_implies g).Nonempty)
    obtain ⟨𝔰, -, hdom, -⟩ := ((lie_decomp g τ₀).2.2.2 h_tau0_nonneg).2.2
    refine ⟨𝔰, hdom ▸ ⟨τ₀, h_tau0_nonneg⟩, ?_⟩
    rw [hdom]
    exact (h_stability _ ⟨∅, Set.empty_subset _, by ext τ; simp⟩).symm
  · rintro _ ⟨𝔥, ⟨τ₀, h_tau0_nonneg⟩, rfl⟩
    refine ⟨?_, h_ih_result_6 𝔥⟩
    obtain ⟨witness_lie, h_sieve_bound_4, hdom⟩ := (lie_decomp g τ₀).1 𝔥 h_tau0_nonneg
    obtain ⟨h_ws_obtained, hws, -⟩ := (lie_decomp g τ₀).2.1 witness_lie h_sieve_bound_4
    have h := ((h_bound_103 g M 𝒯 hl).1 witness_lie τ₀ h_ws_obtained).1
    rw [← hws, hdom] at h
    exact h
  · exact fun p hp => ((f_3 g M 𝒯 hl).2.2 p hp).1
  · intro σ hσ p hp
    obtain ⟨p', u, hp_prime_exists, hconj⟩ := (valuation_subring_integral g M hM h_extra_63).1 σ hσ p hp
    refine ⟨p', hconj, ?_⟩
    show dim (unrestricted_homogeneous_eval_set M) (neighborhood_set_construction M p') = dim (unrestricted_homogeneous_eval_set M) (neighborhood_set_construction M p)
    rw [((f_3 g M 𝒯 hl).2.2 p' hp_prime_exists.tgt).2.1, ((f_3 g M 𝒯 hl).2.2 p hp).2.1]
    exact (lie_lattice_transfer g σ p p' u hp_prime_exists).1
  · intro N
    have hc : 0 < c := lt_of_lt_of_le hc' hcc
    have := h_third
    let T : Lie g → multiplicative_submultiplicative g ⧸ stab_u g M → Set (Set (valuation_ring_structure g)) := fun 𝔩 q =>
      {S | ∃ ρ : multiplicative_submultiplicative g, (QuotientGroup.mk ρ : multiplicative_submultiplicative g ⧸ stab_u g M) = q ∧ S = H_det_one ρ.1 '' orbit_action (stab_u g M) (h_omega_set 𝔩)}
    have hT : ∀ 𝔩 q, (T 𝔩 q).Finite := by
      refine fun 𝔩 q => Set.Subsingleton.finite ?_
      rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨ρ', h_one_le_rho, rfl⟩
      exact matrix_quadratic_form_bounds.group_action_height_bounds.orbit_well_defined_on_cosets hL2 (hρ.trans h_one_le_rho.symm) (h_omega_subset 𝔩)
    refine ((h_bound_98 g c N hc).biUnion fun 𝔩 _ => Set.finite_iUnion fun q => hT 𝔩 q).subset ?_
    rintro _ ⟨-, 𝔥, τ, h_sieve_bound_4, h_aeval_nonzero, rfl⟩
    obtain ⟨γ, hγ⟩ := h_main_bound_3 τ h_sieve_bound_4.1
    have hα := (h2 γ).1
    obtain ⟨witness_lie, h_exists_12⟩ := (axiom_equivariance_3 g _ hα).1 𝔥
    obtain ⟨-, h_partition_3, hτ⟩ := (axiom_equivariance_3 g _ hα).2.2 𝔥 witness_lie h_exists_12
    obtain ⟨-, -, h_tau_result, gaussian_theta_hyp, -⟩ := hτ τ h_sieve_bound_4.1
    have h_tau_result := h_tau_result h_sieve_bound_4
    obtain ⟨h_exists_17, h_coset_eq, -⟩ := (lie_decomp g _).2.1 witness_lie h_tau_result
    have hws := ((lie_decomp g τ).2.1 𝔥 h_sieve_bound_4).2.1
    have hact : H_det_one γ.1 = mobius_transform_matrix_quadratic_form_bounds (int_to_rat_matrix γ.1) := funext (h1 γ.1)
    have comm_condition : h_omega_set witness_lie = H_det_one γ.1 '' h_omega_set 𝔥 := by rw [h_coset_eq, ← gaussian_theta_hyp, hws, hact]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨witness_lie, ⟨h_partition_3 γ rfl N h_aeval_nonzero, _, by rw [← h1]; exact hγ, h_exists_17⟩, _, γ⁻¹, rfl, ?_⟩
    rw [comm_condition]
    exact matrix_quadratic_form_bounds.group_action_height_bounds.orbit_conjugation_identity hL2 hnormal γ (h_omega_subset 𝔥)
