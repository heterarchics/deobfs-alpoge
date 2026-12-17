import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds
import Proofs.symplectic_mobius_action
import Proofs.lie_cone_orbit_closure
import Proofs.group_action_orbit_finiteness_2
import Proofs.homogeneous_norm_relation
import Proofs.matrix_differentiability_2
import Proofs.bounded_poly_coefficients
import Proofs.symmetric_perturbation_chain
import Proofs.group_action_laws

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.variety_local_parametrization
open Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem weight_function_is_bounded {M : ℕ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (hL : filtration_pair g M 𝒯) (j : extended_index_type_sieve_bilinear_intersection_axioms g M) :
    bounded_homogeneous_function_structure M 1 (fun τ => rational_theta_series M τ j) := by
  simpa [eval_X] using (index_type_option_holds g M 𝒯 hL).2.2.2.2.2.2.2 1 (X j) (isHomogeneous_X ℂ j)

private theorem action_inverse_cancels_orbit_closure_filter (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) : H_det_one (γ⁻¹).1 (H_det_one γ.1 τ) = τ := by
  obtain ⟨h1, h2, h3, h4⟩ := helper_lemma g
  have hmul : int_to_rat_matrix (γ⁻¹).1 * int_to_rat_matrix γ.1 = 1 := by
    have h : (γ⁻¹).1 * γ.1 = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]
      rfl
    have hm := Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℚ)
    simp only [Int.coe_castRingHom] at hm
    unfold int_to_rat_matrix
    rw [← hm, h, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [h1, h1, ← ((h4 _ (h2 γ).1).2 τ hτ).2.2 _ (h2 γ⁻¹).1, hmul, (h3 τ).1]

private theorem closure_membership_on_nonvanishing_set {M : ℕ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (hL : filtration_pair g M 𝒯)
    {𝔩 : Lie g} {τ₀ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ₀) {κ : Type} [Fintype κ] (B : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → ℕ)
    (U : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → valuation_ring_structure g → ℂ) (hU : ∀ i, bounded_homogeneous_function_structure M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (extension_defect : ∀ j τ, U (.inl j) τ = rational_theta_series M τ j) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) (hT : T ∈ 𝒯)
    (x : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → ℂ) (hx : x ∈ closure (span_set B U (shifted_set 𝔩 τ₀)))
    (h_prod_ne_zero : ∏ i ∈ T, x (.inl i) ≠ 0) : x ∈ span_set B U (shifted_set 𝔩 τ₀) := by
  obtain ⟨hstab, -, -, hnz, -, -, -, -⟩ := index_type_option_holds g M 𝒯 hL
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hb⟩ := hL
    exact hb.card T hT
  have type_nonempty : T.Nonempty := Finset.card_pos.1 (by rw [hcard]; positivity)
  set N := 4 ^ g
  set p : ℝ := ‖∏ i ∈ T, x (.inl i)‖
  set ε : ℝ := p / (2 * (‖fun j => x (.inl j)‖ ^ N + 1))
  have hp : 0 < p := norm_pos_iff.2 h_prod_ne_zero
  have hε : 0 < ε := by positivity
  obtain ⟨K, hKs, hK, opaque_proposition_trivial_proof_2⟩ := opaque_proposition_trivial_proof g M 𝒯 hL ε hε
  obtain ⟨xs, seq_limit_witness, hxs⟩ := mem_closure_iff_seq_limit.1 hx
  choose s hs τ hτ h_choose_witness_4 using seq_limit_witness
  let F : (extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → ℂ) → ℝ := fun z => ‖∏ i ∈ T, z (.inl i)‖ - ε * ‖fun j => z (.inl j)‖ ^ N
  have hFc : Continuous F := by fun_prop
  have h_nonzero_9 : 0 < F x := by
    have hq : 0 ≤ ‖fun j => x (.inl j)‖ ^ N := by positivity
    have h2 : ε * ‖fun j => x (.inl j)‖ ^ N ≤ p / 2 := by
      rw [show ε * ‖fun j => x (.inl j)‖ ^ N =
          p / 2 * (‖fun j => x (.inl j)‖ ^ N / (‖fun j => x (.inl j)‖ ^ N + 1)) by
        simp only [ε]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    show 0 < p - ε * _
    linarith
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ n in atTop, 0 < F (xs n) := (hFc.tendsto x |>.comp hxs).eventually_const_lt h_nonzero_9
  have hloc : ∀ n, 0 < F (xs n) → ∃ γ ∈ stab_u g M, ∃ τ' ∈ K, τ n = H_det_one γ.1 τ' := by
    intro n hn
    have height_bound_bilinear : (fun j => xs n (.inl j)) = s n • rational_theta_series M (τ n) := by
      funext j
      simp [h_choose_witness_4 n (.inl j), hB, extension_defect]
    have H_product_rule : ∏ i ∈ T, xs n (.inl i) = s n ^ N * chi_extended M T (τ n) := by
      simp only [h_choose_witness_4, hB, extension_defect, pow_one, chi_extended]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hsn : 0 < ‖s n‖ ^ N := by
      have := hs n
      positivity
    have hF : F (xs n) = ‖s n‖ ^ N * (‖chi_extended M T (τ n)‖ - ε * ‖rational_theta_series M (τ n)‖ ^ N) := by
      show ‖∏ i ∈ T, xs n (.inl i)‖ - ε * ‖fun j => xs n (.inl j)‖ ^ N = _
      rw [H_product_rule, height_bound_bilinear, norm_smul, norm_mul, norm_pow, mul_pow]
      ring
    have := pos_of_mul_pos_right (hF ▸ hn) hsn.le
    exact opaque_proposition_trivial_proof_2 T hT (τ n) (hτ n).1 (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 aeval_homogeneous_scaling_independence_valuation
  choose γ hγ τ' tau_bound hττ' using fun n => hloc (n + N₀) (hN₀ _ (Nat.le_add_left _ _))
  have : FirstCountableTopology (valuation_ring_structure g) := UniformSpace.firstCountableTopology (Fin g → Fin g → ℂ)
  obtain ⟨τ'', h_tendsto_5, φ, hφ, hlim⟩ := hK.tendsto_subseq tau_bound
  have hks_result := hKs h_tendsto_5
  have embed_extended_into_augmented : ∀ n, ∃ c : ℂ, c ≠ 0 ∧ rational_theta_series M (τ (n + N₀)) = c • rational_theta_series M (τ' n) := by
    intro n
    rw [hττ' n]
    exact (hstab (γ n)).1 (hγ n) (τ' n) (hKs (tau_bound n))
  choose c hc embed_augmented using embed_extended_into_augmented
  set t : ℕ → ℂ := fun n => s (n + N₀) * c n
  have hrep : ∀ n i, xs (n + N₀) i = t n ^ B i * U i (τ' n) := by
    intro n i
    rw [h_choose_witness_4, (hU i).inv (τ' n) (hKs (tau_bound n)) (τ (n + N₀)) (hτ _).1 (c n) (embed_augmented n), mul_pow]
    ring
  have h_tendsto_2 : ∀ i, Tendsto (fun n => U i (τ' (φ n))) atTop (𝓝 (U i τ'')) := fun i =>
    ((hU i).c_prime_is_valid.continuousOn τ'' hks_result).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKs (tau_bound _)⟩)
  have hxs' : Tendsto (fun n => xs (φ n + N₀)) atTop (𝓝 x) :=
    hxs.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hnz τ'' hks_result)
  have hden : Tendsto (fun n => rational_theta_series M (τ' (φ n)) j) atTop (𝓝 (rational_theta_series M τ'' j)) := by
    simpa [extension_defect] using h_tendsto_2 (.inl j)
  have ht : Tendsto (fun n => t (φ n)) atTop (𝓝 (x (.inl j) / rational_theta_series M τ'' j)) := by
    refine ((tendsto_pi_nhds.1 hxs' (.inl j)).div hden hj).congr' ?_
    filter_upwards [hden.eventually_ne hj] with n hn
    show xs (φ n + N₀) (.inl j) / rational_theta_series M (τ' (φ n)) j = t (φ n)
    rw [hrep, hB, extension_defect, pow_one, mul_div_assoc, div_self hn, mul_one]
  set σ := x (.inl j) / rational_theta_series M τ'' j
  have h_x_decomposition : ∀ i, x i = σ ^ B i * U i τ'' := fun i =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 hxs' i)
      (((ht.pow (B i)).mul (h_tendsto_2 i)).congr fun n => (hrep (φ n) i).symm)
  have hσ : σ ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := type_nonempty
    exact h_prod_ne_zero (Finset.prod_eq_zero hi (by rw [h_x_decomposition, h0, hB]; simp))
  have hmem : ∀ n, τ' n ∈ orbit_action (stab_u g M) (shifted_set 𝔩 τ₀) := fun n =>
    ⟨(γ n)⁻¹, inv_mem (hγ n), τ (n + N₀), hτ _, by rw [hττ' n, action_inverse_cancels_orbit_closure_filter _ (hKs (tau_bound n))]⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : τ'' ∈ closure (orbit_action (stab_u g M) (shifted_set 𝔩 τ₀)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hmem (φ n))
  obtain ⟨δ, hδ, ρ, hρ, h_factorization_4⟩ := ((center_loci_compact_finiteness_and_factorization g 𝔩 τ₀ hN).2 (stab_u g M)).1 τ'' hks_result nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨d, hd, stab_result⟩ := (hstab δ).1 hδ ρ hρ.1
  refine ⟨σ * d, mul_ne_zero hσ hd, ρ, hρ, fun i => ?_⟩
  rw [h_x_decomposition i, h_factorization_4, (hU i).inv ρ hρ.1 (H_det_one δ.1 ρ) (h_factorization_4 ▸ hks_result) d stab_result, mul_pow, mul_assoc]

private theorem ideal_element_has_regular_function_rep {M : ℕ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (hL : filtration_pair g M 𝒯)
    {𝔩 : Lie g} {τ₀ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ₀) {κ : Type} [Fintype κ] (B : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → ℕ)
    (U : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → valuation_ring_structure g → ℂ) (hU : ∀ i, bounded_homogeneous_function_structure M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (extension_defect : ∀ j τ, U (.inl j) τ = rational_theta_series M τ j) (x : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → ℂ)
    (hx : x ∈ span_set B U (shifted_set 𝔩 τ₀)) :
    ∃ (Φ : (Fin (ex_mem_degree_sum 𝔩 τ₀ + 1) → ℂ) → extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin (ex_mem_degree_sum 𝔩 τ₀ + 1) → ℂ) r, Φ w ∈ span_set B U (shifted_set 𝔩 τ₀) := by
  obtain ⟨s, hs, τ, hτ, h_decomposition_11⟩ := hx
  obtain ⟨-, galois_gl_finite_fiber_4, -⟩ := slice_set_lattice_properties_result g 𝔩 τ₀ hN
  obtain ⟨h_witness_105, hws, h_half_dim⟩ := galois_gl_finite_fiber_4 τ hτ
  have eventually_near_zero := main_result_14 g 𝔩 τ h_witness_105
  rw [hws, h_half_dim] at eventually_near_zero
  obtain ⟨D, Φ, hC⟩ := eventually_near_zero
  obtain ⟨non_splitting_chain_2, hinj⟩ := non_splitting_chain_holds g M 𝒯 hL (shifted_set 𝔩 τ₀) τ (ex_mem_degree_sum 𝔩 τ₀) D Φ (fun _ h => h.1) hC
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hC.op 0 hC.zero
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  set r := min r₁ ‖s‖ with hr
  have hr0 : 0 < r := lt_min hr₁ hs0
  set Ψ : (Fin (ex_mem_degree_sum 𝔩 τ₀ + 1) → ℂ) → extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → ℂ :=
    fun w i => (s + w 0) ^ B i * U i (Φ (Fin.tail w)) with hΨ
  have htail : ∀ w ∈ Metric.ball (0 : Fin (ex_mem_degree_sum 𝔩 τ₀ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hball
    rw [mem_ball_zero_iff] at hw ⊢
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_)
      (lt_of_lt_of_le hw (min_le_left _ _))
    exact norm_le_pi_norm w i.succ
  have ball_nonzero : ∀ w ∈ Metric.ball (0 : Fin (ex_mem_degree_sum 𝔩 τ₀ + 1) → ℂ) r, s + w 0 ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff] at hw
    have h0 : w 0 = -s := by linear_combination h
    have : ‖w 0‖ < ‖s‖ := lt_of_le_of_lt (norm_le_pi_norm w 0) (lt_of_lt_of_le hw (min_le_right _ _))
    rw [h0, norm_neg] at this
    exact lt_irrefl _ this
  have hdiff : DifferentiableOn ℂ Ψ (Metric.ball 0 r) := by
    have hT : Differentiable ℂ (fun w : Fin (ex_mem_degree_sum 𝔩 τ₀ + 1) → ℂ => Fin.tail w) :=
      differentiable_pi.2 fun j => differentiable_apply j.succ
    refine differentiableOn_pi.2 fun i => ?_
    refine (((differentiable_const s).add (differentiable_apply 0)).pow (B i)).differentiableOn.mul ?_
    exact (non_splitting_chain_2 (U i) (hU i).c_prime_is_valid).comp hT.differentiableOn htail
  refine ⟨Ψ, r, hr0, ?_, hdiff, ?_, ?_⟩
  · funext i
    have h0 : Fin.tail (0 : Fin (ex_mem_degree_sum 𝔩 τ₀ + 1) → ℂ) = 0 := rfl
    simp only [hΨ, h0, hC.val, h_decomposition_11, Pi.zero_apply, add_zero]
  · let π : (extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → ℂ) →L[ℂ] (extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have hcomp : (fun w : Fin (ex_mem_degree_sum 𝔩 τ₀ + 1) → ℂ => (s + w 0) • rational_theta_series M (Φ (Fin.tail w))) = π ∘ Ψ := by
      funext w j
      simp [π, hΨ, hB, extension_defect, smul_eq_mul]
    have has_fderiv_at : HasFDerivAt Ψ (fderiv ℂ Ψ 0) 0 :=
      (hdiff.differentiableAt (Metric.ball_mem_nhds 0 hr0)).hasFDerivAt
    have h := hinj s hs
    rw [hcomp, (π.hasFDerivAt.comp 0 has_fderiv_at).fderiv, ContinuousLinearMap.coe_comp] at h
    exact h.of_comp
  · intro w hw
    refine ⟨s + w 0, ball_nonzero w hw, Φ (Fin.tail w), ?_, fun i => rfl⟩
    rw [← hC.mapped_sub]
    exact ⟨_, htail w hw, rfl⟩

theorem main_result_variety_local_parametrization (hF : analytic_zariski_dense_extension) : master_hypothesis := by
  intro g M 𝒯 hL 𝔩 τ₀ hN κ _ b u hu
  dsimp only
  intro x hx ⟨T, hT, h_prod_ne_zero⟩
  set B : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → ℕ := Sum.elim (fun _ => 1) b
  set U : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → valuation_ring_structure g → ℂ := Sum.elim (fun i τ => rational_theta_series M τ i) u
  have hU : ∀ i, bounded_homogeneous_function_structure M (B i) (U i) := by
    rintro (j | i)
    exacts [weight_function_is_bounded hL j, hu i]
  have hB : ∀ j, B (.inl j) = 1 := fun _ => rfl
  have extension_defect : ∀ j τ, U (.inl j) τ = rational_theta_series M τ j := fun _ _ => rfl
  have h_indep_3 := linear_independent_existence_from_card_bound_matrix_quadratic_form_bounds g M 𝒯 hL 𝔩 τ₀ hN (extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ) B U hU
  have hh : ∀ y : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ → ℂ, eval y (∏ i ∈ T, X (.inl i)) = ∏ i ∈ T, y (.inl i) := by
    intro y
    simp [map_prod]
  refine hF (extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ κ) _ (∏ i ∈ T, X (.inl i)) (ex_mem_degree_sum 𝔩 τ₀ + 1) (span_set B U (shifted_set 𝔩 τ₀)) h_indep_3.1 rfl
    h_indep_3.2 ?_ ?_ x hx (by rwa [hh])
  · intro y hy hyT
    rw [hh] at hyT
    exact closure_membership_on_nonvanishing_set hL hN B U hU hB extension_defect T hT y hy hyT
  · intro y hy _
    exact ideal_element_has_regular_function_rep hL hN B U hU hB extension_defect y hy

end matrix_quadratic_form_bounds.variety_local_parametrization
