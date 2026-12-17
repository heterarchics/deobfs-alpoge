import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace group_action_height_bounds

private theorem action_multiplicative_compatibility (hL2 : inductive_hypothesis) (γ δ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one (γ * δ).1 τ = H_det_one γ.1 (H_det_one δ.1 τ) ∧ H_det_one δ.1 τ ∈ symm_implies g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : int_to_rat_matrix (γ * δ).1 = int_to_rat_matrix γ.1 * int_to_rat_matrix δ.1 := by
    ext i j
    simp [int_to_rat_matrix, Matrix.mul_apply]
  obtain ⟨h_comp_witness, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact h_comp_witness⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

private theorem group_action_identity_group_action_lie_algebra_2 (hL2 : inductive_hypothesis) (τ : valuation_ring_structure g) : H_det_one (1 : multiplicative_submultiplicative g).1 τ = τ := by
  have house_one_le_one_house_function_and_theta_polynomials : int_to_rat_matrix (1 : multiplicative_submultiplicative g).1 = 1 := by
    ext i j
    simp [int_to_rat_matrix, Matrix.one_apply]
  rw [(hL2 g).1, house_one_le_one_house_function_and_theta_polynomials, ((hL2 g).2.2.1 τ).1]

private theorem action_inverse_cancels_orbit_closure_filter (hL2 : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one γ⁻¹.1 (H_det_one γ.1 τ) = τ := by
  rw [← (action_multiplicative_compatibility hL2 _ _ hτ).1, inv_mul_cancel, group_action_identity_group_action_lie_algebra_2 hL2]

private theorem group_action_image_invariance (hL2 : inductive_hypothesis) {M : ℕ} {V : Set (valuation_ring_structure g)} (hV : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) V)
    (hinv : orbit_action (stab_u g M) V = V) (γ h : multiplicative_submultiplicative g) (hh : h ∈ stab_u g M) :
    H_det_one (γ * h).1 '' V = H_det_one γ.1 '' V := by
  have hVs : V ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ stab_u g M, ∀ τ ∈ V, H_det_one k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨H_det_one h.1 τ, hmem h hh τ hτ, ((action_multiplicative_compatibility hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨H_det_one h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (action_multiplicative_compatibility hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

private theorem transport_lie_algebra_structure (hL2 : inductive_hypothesis) (axiom_equivariance_3 : axiom_equivariance) (γ : multiplicative_submultiplicative g) {p : valuation_ring_structure g} (hp : p ∈ symm_implies g)
    {𝔥 : Lie g} {N : ℕ} (hA : good_sequence_properties 𝔥 p) (h_half_dim : ex_mem_degree_sum 𝔥 p = sd p) (hD : is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N) :
    ∃ witness_lie : Lie g, good_sequence_properties witness_lie (H_det_one γ.1 p) ∧ ex_mem_degree_sum witness_lie (H_det_one γ.1 p) = sd (H_det_one γ.1 p) ∧ is_dense_orbit_condition (witness_lie : Set (real_matrix g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, existence_special_eigenvector, h_prod_bound⟩ := axiom_equivariance_3 g _ hα
  obtain ⟨witness_lie, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_prod_bound 𝔥 witness_lie h'
  obtain ⟨-, -, hadm, -, h_tau_last⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨witness_lie, hadm hA, by rw [h_tau_last, h_half_dim, (existence_special_eigenvector p hp).2.1], hden γ rfl N hD⟩

private theorem sd_invariant_under_group_action_group_action_lie_algebra (hL2 : inductive_hypothesis) (axiom_equivariance_3 : axiom_equivariance) (γ : multiplicative_submultiplicative g) {p : valuation_ring_structure g} (hp : p ∈ symm_implies g) :
    sd (H_det_one γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((axiom_equivariance_3 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

private theorem sd_equal_implies_lie_properties (galois_gl_finite_fiber_4 : galois_gl_finite_fiber) (lie_decomp : axiom_dimension_formula) (h_integrality_lie : integrality_implies_lie_condition_matrix_quadratic_form_bounds_2) {𝔥 : Lie g} {N : ℕ} {v : indexed_function g ℤ}
    {p q : valuation_ring_structure g} (hA : good_sequence_properties 𝔥 p) (h_half_dim : ex_mem_degree_sum 𝔥 p = sd p) (ratio_le_sum_cross : projection_structure_step_filtration_projection 𝔥 N v) (hq : q ∈ symm_implies g)
    (hk : good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : good_sequence_properties 𝔥 q ∧ ex_mem_degree_sum 𝔥 q = sd q := by
  obtain ⟨h_dom, hdom, hdn, hda, -⟩ := (lie_decomp g p).2.1 𝔥 hA
  have hnq : compatible_tau_lie 𝔥 q := (h_integrality_lie g 𝔥 N v p h_dom ratio_le_sum_cross q hq).1 hk
  have h_q_in_omega_set : q ∈ h_omega_set 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 h_q_in_omega_set, ?_⟩
  rw [((galois_gl_finite_fiber_4 g 𝔥 p h_dom).2.1 q (hdom ▸ h_q_in_omega_set)).2.2, h_half_dim, hs]

private theorem projection_exists (lie_decomp : axiom_dimension_formula) (h_integrality_lie : integrality_implies_lie_condition_matrix_quadratic_form_bounds_2) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, hermite_reduction_conditions c τ → compatible_tau_lie 𝔩 τ →
      is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N → ∃ v : indexed_function g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : real_matrix g ℤ, int_to_rat_matrix (primrec_fst_of_tuple v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix (primrec_fst_of_tuple v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : valuation_ring_structure g} (hτ : hermite_reduction_conditions c τ) {𝔥 : Lie g} {N : ℕ} (h_meet_step : N ≤ T)
    (hA : good_sequence_properties 𝔥 τ) (hD : is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N) :
    ∃ v : indexed_function g ℤ, projection_structure_step_filtration_projection 𝔥 N v ∧ good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have h_dom : compatible_tau_lie 𝔥 τ := ((lie_decomp g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, ratio_le_sum_cross⟩ := hC 𝔥 τ N hτ h_dom hD
  have hp : projection_structure_step_filtration_projection 𝔥 N v := ⟨hD.1, ratio_le_sum_cross⟩
  refine ⟨v, hp, (h_integrality_lie g 𝔥 N v τ h_dom hp τ hA.1).2 h_dom, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast h_meet_step
  have valuation_bound_submodule : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

end group_action_height_bounds

end matrix_quadratic_form_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_composite_hypothesis_bundle : matrix_quadratic_form_bounds.inductive_hypothesis → matrix_quadratic_form_bounds.galois_gl_finite_fiber → matrix_quadratic_form_bounds.axiom_dimension_formula → matrix_quadratic_form_bounds.axiom_equivariance → matrix_quadratic_form_bounds.integrality_implies_lie_condition_matrix_quadratic_form_bounds_2 → matrix_quadratic_form_bounds.def_integral_approximation_bound → matrix_quadratic_form_bounds.index_type_option → matrix_quadratic_form_bounds.spec_condition_b → matrix_quadratic_form_bounds.iterated_tower_bounds → matrix_quadratic_form_bounds.approximation_hypotheses_valuation_definitions → matrix_quadratic_form_bounds.diophantine_approximation_and_covering := by
  intro hL2 galois_gl_finite_fiber_4 lie_decomp axiom_equivariance_3 h_integrality_lie bounded_lie_approx_2 hA2 f_3 iterated_tower_bounds_3 implies_chain_step g M 𝒯 c hl analytic_bound hc h_main_bound_3 h_factorization_13 V hV ε hε
  classical
  obtain ⟨hstab, -, hfin, -, hclosed, h_stability, -, -⟩ := hA2 g M 𝒯 hl
  have hVs : V ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := multiplicative_submultiplicative g ⧸ stab_u g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hε2 : 0 < ε / 2 := half_pos hε
  choose low_rank_decomposition_circuit_complexity_encoding_3 hc_quotient using fun x : Q => h_factorization_13 (H_det_one (Quotient.out x).1 '' V) (ε / 2) (hclosed _ V hV) hε2
  obtain ⟨is_good_system, hCS⟩ := bounded_lie_approx_2 g c hc
  set K : ℝ := max is_good_system 1 with h_k_def_2
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set B : ℝ := ∑ x, max (low_rank_decomposition_circuit_complexity_encoding_3 x) 0 with b_def
  refine ⟨(Fintype.card Q : ℝ) * B * K ^ (ε / 2), ?_⟩
  intro r T S hT hS embed_extended_into_augmented hcard
  have hγ : ∀ τ, ∃ γ : multiplicative_submultiplicative g, τ ∈ symm_implies g → hermite_reduction_conditions c (H_det_one γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ symm_implies g
    · obtain ⟨γ, hγ⟩ := h_main_bound_3 τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose h_gamma_witness_2 h_gamma_witness using hγ
  let cls : valuation_ring_structure g → Q := fun p => (h_gamma_witness_2 p : Q)
  have hout : ∀ p, H_det_one (Quotient.out (cls p)).1 '' V = H_det_one (h_gamma_witness_2 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (stab_u g M) (h_gamma_witness_2 p)
    change H_det_one (Quotient.out (QuotientGroup.mk (h_gamma_witness_2 p) : Q)).1 '' V = _
    rw [hh]
    exact group_action_height_bounds.group_action_image_invariance hL2 hV (h_stability V hV) _ _ h.2
  have h_symplectic_invariance : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have house_pow_le_pow_house : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set pushforward_3 := S.filter fun p => cls p = x with filtered_set_2
  have h_mem_filter_3 : ∀ p ∈ pushforward_3, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have h_sequence_prop : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, good_sequence_properties 𝔥 (H_det_one (h_gamma_witness_2 p).1 p) ∧
      ex_mem_degree_sum 𝔥 (H_det_one (h_gamma_witness_2 p).1 p) = sd (H_det_one (h_gamma_witness_2 p).1 p) ∧ is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, h_meet_step, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (f_3 g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, h_half_dim, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨witness_lie, h'⟩ := group_action_height_bounds.transport_lie_algebra_structure hL2 axiom_equivariance_3 (h_gamma_witness_2 p) hps hA h_half_dim hD
    exact ⟨witness_lie, N, h_meet_step, h'⟩
  have ratio_le_sum_cross : ∀ τ : valuation_ring_structure g, ∃ v : indexed_function g ℤ, (∃ p ∈ S, τ = H_det_one (h_gamma_witness_2 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      good_sequence_properties 𝔥 τ ∧ ex_mem_degree_sum 𝔥 τ = sd τ ∧ projection_structure_step_filtration_projection 𝔥 N v ∧ good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = H_det_one (h_gamma_witness_2 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, h_meet_step, hA, h_half_dim, hD⟩ := h_sequence_prop p hp
      obtain ⟨v, hv1, global_presentation_existence_conjecture_trivial, h_projection_2⟩ := group_action_height_bounds.projection_exists lie_decomp h_integrality_lie hCS (le_max_left _ _) hK0
        (h_gamma_witness p (hVs (hS p hp).1)) h_meet_step hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, h_half_dim, hv1, global_presentation_existence_conjecture_trivial, h_projection_2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose valuation_bound_polynomial_eval_matrix_transcendence hvf using ratio_le_sum_cross
  set S' := pushforward_3.image fun p => H_det_one (h_gamma_witness_2 p).1 p with hS'
  have hinj : Set.InjOn (fun p => H_det_one (h_gamma_witness_2 p).1 p) pushforward_3 := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := h_mem_filter_3 p hp
    obtain ⟨q_in_set, q_pair⟩ := h_mem_filter_3 q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q q_in_set).1
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ((h_gamma_witness_2 p)⁻¹ * h_gamma_witness_2 q) ∈ stab_u g M := QuotientGroup.eq.1 (hpx.trans q_pair.symm)
    have hpq' : p = H_det_one ((h_gamma_witness_2 p)⁻¹ * h_gamma_witness_2 q).1 q := by
      rw [(group_action_height_bounds.action_multiplicative_compatibility hL2 _ _ hqs).1, ← show H_det_one (h_gamma_witness_2 p).1 p = H_det_one (h_gamma_witness_2 q).1 q from hpq,
        group_action_height_bounds.action_inverse_cancels_orbit_closure_filter hL2 _ hps]
    have := (hstab _).1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat q hqs
    rw [← hpq'] at this
    exact (embed_extended_into_augmented q q_in_set p hpS this).symm
  have h_card_eq_2 : S'.card = pushforward_3.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, h_min_bound_2, minimal_bound_result, g_nonzero_tau, hw0, hrk, h_bound_96⟩ := hc_quotient x (K * (T : ℝ) ^ 2) S' valuation_bound_polynomial_eval_matrix_transcendence
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := h_mem_filter_3 p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, h_gamma_witness p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [h_card_eq_2]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← house_pow_le_pow_house]
      have h1 : low_rank_decomposition_circuit_complexity_encoding_3 x ≤ B := (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun y => max (low_rank_decomposition_circuit_complexity_encoding_3 y) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ x))
      have h2 : 0 ≤ K ^ (ε / 2) * (T : ℝ) ^ ε := by positivity
      nlinarith)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨q_in_set, q_pair⟩ := h_mem_filter_3 q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨h_exists_19, -⟩ := h_mem_filter_3 q' hq'
  have hqs := hVs (hS q q_in_set).1
  obtain ⟨𝔥, N, hA, h_half_dim, h_vf_bound, -, -⟩ := hvf _ ⟨q', h_exists_19, rfl⟩
  have transition_matrix_existence : good_matrix_predicate ((valuation_bound_polynomial_eval_matrix_transcendence (H_det_one (h_gamma_witness_2 q').1 q')).map (Int.cast : ℤ → ℂ)) (H_det_one (h_gamma_witness_2 q).1 q) := by
    have := (h_bound_96 0 (Metric.mem_ball_self one_pos)).2
    rwa [g_nonzero_tau, hw0] at this
  have theorem_aux : sd (H_det_one (h_gamma_witness_2 q).1 q) = sd (H_det_one (h_gamma_witness_2 q').1 q') := by
    rw [group_action_height_bounds.sd_invariant_under_group_action_group_action_lie_algebra hL2 axiom_equivariance_3 _ hqs, group_action_height_bounds.sd_invariant_under_group_action_group_action_lie_algebra hL2 axiom_equivariance_3 _ (hVs (hS q' h_exists_19).1), (h_sequence_prop q q_in_set).1,
      (h_sequence_prop q' h_exists_19).1]
  obtain ⟨hA₁, h_lie_property⟩ := group_action_height_bounds.sd_equal_implies_lie_properties galois_gl_finite_fiber_4 lie_decomp h_integrality_lie hA h_half_dim h_vf_bound
    (group_action_height_bounds.action_multiplicative_compatibility hL2 1 (h_gamma_witness_2 q) hqs).2 transition_matrix_existence theorem_aux
  have hA₀ : good_sequence_properties 𝔥 (τ 0) := by rw [g_nonzero_tau]; exact hA₁
  have half_dim_eq_sd : ex_mem_degree_sum 𝔥 (τ 0) = sd (τ 0) := by rw [g_nonzero_tau]; exact h_lie_property
  have left_kernel_of_one_minus_eps := iterated_tower_bounds_3 g M 𝒯 hl analytic_bound (H_det_one (Quotient.out x).1 '' V) 𝔥 N (valuation_bound_polynomial_eval_matrix_transcendence (H_det_one (h_gamma_witness_2 q').1 q')) τ w
    (hclosed _ V hV) h_min_bound_2 minimal_bound_result hrk hw0 h_vf_bound hA₀ half_dim_eq_sd h_bound_96
  have hVx : H_det_one (Quotient.out x).1 '' V = H_det_one (h_gamma_witness_2 q).1 '' V := by rw [← q_pair]; exact hout q
  rw [g_nonzero_tau, hVx] at left_kernel_of_one_minus_eps
  exact ⟨q, q_in_set, implies_chain_step g M 𝒯 hl (h_gamma_witness_2 q) V q hVs hqs left_kernel_of_one_minus_eps⟩
