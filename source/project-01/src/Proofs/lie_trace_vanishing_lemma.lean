import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_linear_map_lift
import Proofs.lie_algebra_pos_def
import Proofs.hermitian_matrix_properties
import Proofs.slice_lie_algebra
import Proofs.anticommuting_matrix_identities
import Proofs.lie_cone_orbit_closure
import Proofs.compact_lie_projection
import Proofs.trace_positive_definite_lemmas
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma limit_zero_from_nonpositive_product {G : ℝ → ℝ} {L : ℝ}
    (hG : Filter.Tendsto G (nhds 0) (nhds L)) (h : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0) : L = 0 := by
  by_contra hL
  rcases lt_or_gt_of_ne hL with hL | hL
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), G ε < 0 := hG.eventually (gt_mem_nhds hL)
    obtain ⟨ε, ⟨epsilon_minus_one_mem, hε2⟩, h_eps_cubed_le_eps⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos_of_neg_of_neg h_eps_cubed_le_eps hε2
    linarith
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), 0 < G ε := hG.eventually (lt_mem_nhds hL)
    obtain ⟨ε, ⟨epsilon_minus_one_mem, hε2⟩, h_eps_cubed_le_eps⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos h_eps_cubed_le_eps hε2
    linarith

private lemma map_smul_real {g : ℕ} (τ₀ s : valuation_ring_structure g) (ε : ℝ) :
    real_part_scaled_conjugate τ₀ ((ε : ℂ) • s) = ε • real_part_scaled_conjugate τ₀ s := by
  ext i j
  simp [real_part_scaled_conjugate, exists_measurable, Matrix.mul_smul, Matrix.smul_mul]
  ring

private lemma trace_vanishing_on_eigenspace {g : ℕ} (𝔥 : Lie g) (τ₁ : valuation_ring_structure g) (t : real_matrix g ℚ)
    (hN : compatible_tau_lie 𝔥 τ₁)
    (exists_orthogonal_nilpotent_element : ∀ᶠ τ in nhdsWithin τ₁ (shifted_set 𝔥 τ₁), -(toR t * cast_to_complex τ₁).trace ≤ -(toR t * cast_to_complex τ).trace) :
    ∀ Y ∈ real_span_lie 𝔥, Y ∈ P_monotone_decreasing τ₁ → subring_second_projection_condition Y → (toR t * cast_to_complex τ₁ * Y).trace = 0 := by
  intro Y h_exp_neg_small_2 h_decomp_14 h_exists_2
  have hs₁ : τ₁ ∈ symm_implies g := hN.1
  have reduction_coordinate_height_dichotomy := cayley_transform_continuity_main g τ₁ hs₁
  have h7 := slice_lie_algebra_structure_instance g τ₁ hs₁
  have z_sub_x_ne_zero := slice_membership_via_cayley_transform g 𝔥 τ₁ hN
  have hcx : ContinuousOn (cast_to_complex (g := g)) (symm_implies g) := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.2.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y h_decomp_14 h_exists_2
  have h_diff_on : s ∈ slice 𝔥 τ₁ := ((h7.2.2.2 𝔥 hN).1 s).2 ⟨hsym, hsY ▸ h_exp_neg_small_2⟩
  obtain ⟨O, hO, hdisc⟩ := reduction_coordinate_height_dichotomy.2.2.2.2.1
  have co_diag_zero : co τ₁ τ₁ = 0 := reduction_coordinate_height_dichotomy.2.2.1
  have h_zero_in_abbrev_poly : (0 : valuation_ring_structure g) ∈ field_sum_sq_bound τ₁ := by
    have := (reduction_coordinate_height_dichotomy.1 τ₁ hs₁).1
    rwa [co_diag_zero] at this
  have h_inv_cayley_shift : inverse_cayley_shift τ₁ 0 = τ₁ := by
    have := (reduction_coordinate_height_dichotomy.1 τ₁ hs₁).2
    rwa [co_diag_zero] at this
  set p : ℝ → valuation_ring_structure g := fun ε => (ε : ℂ) • s with hp
  have hpc : Continuous p := Complex.continuous_ofReal.smul continuous_const
  have hp0 : p 0 = 0 := by simp [hp]
  have eventually_in_poly : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ field_sum_sq_bound τ₁ := by
    have zero_in_ideal_2 : (0 : valuation_ring_structure g) ∈ O := by
      rw [hdisc] at h_zero_in_abbrev_poly
      exact h_zero_in_abbrev_poly.1
    have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ O :=
      hpc.continuousAt.preimage_mem_nhds (by rw [hp0]; exact hO.mem_nhds zero_in_ideal_2)
    filter_upwards [aeval_homogeneous_scaling_independence_valuation] with ε hε
    rw [hdisc]
    exact ⟨hε, hsym.smul _⟩
  have existence_special_eigenvector : Filter.Tendsto p (nhds 0) (nhdsWithin 0 (field_sum_sq_bound τ₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hp0] using hpc.tendsto 0, eventually_in_poly⟩
  have hγ : Filter.Tendsto (fun ε => inverse_cayley_shift τ₁ (p ε)) (nhds 0) (nhds τ₁) := by
    have := ((reduction_coordinate_height_dichotomy.2.2.2.2.2.2 0 h_zero_in_abbrev_poly).tendsto).comp existence_special_eigenvector
    rwa [h_inv_cayley_shift] at this
  have h_eventually_in_coset : ∀ᶠ ε in nhds (0 : ℝ), inverse_cayley_shift τ₁ (p ε) ∈ shifted_set 𝔥 τ₁ := by
    filter_upwards [eventually_in_poly] with ε hε
    have hsg := (reduction_coordinate_height_dichotomy.2.1 _ hε).1
    refine (z_sub_x_ne_zero _ hsg).2 ?_
    rw [(reduction_coordinate_height_dichotomy.2.1 _ hε).2.1]
    exact Submodule.smul_mem _ _ h_diff_on
  have h_eventually_in_symm : ∀ᶠ ε in nhds (0 : ℝ), inverse_cayley_shift τ₁ (p ε) ∈ symm_implies g := by
    filter_upwards [eventually_in_poly] with ε hε
    exact (reduction_coordinate_height_dichotomy.2.1 _ hε).1
  have aeval_homogeneous_scaling_independence_valuation := (tendsto_nhdsWithin_iff.2 ⟨hγ, h_eventually_in_coset⟩).eventually exists_orthogonal_nilpotent_element
  have left_kernel_of_one_minus_eps : Filter.Tendsto (fun ε => cast_to_complex (inverse_cayley_shift τ₁ (p ε))) (nhds 0) (nhds (cast_to_complex τ₁)) :=
    ((hcx τ₁ hs₁).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hγ, h_eventually_in_symm⟩)
  set G : ℝ → ℝ := fun ε => (toR t * (Y * cast_to_complex τ₁ - cast_to_complex (inverse_cayley_shift τ₁ (p ε)) * Y)).trace with h_zero
  have h_continuous_on_5 : Continuous fun M : real_matrix g ℝ => (toR t * (Y * cast_to_complex τ₁ - M * Y)).trace :=
    (continuous_const.matrix_mul (continuous_const.sub
      (continuous_id.matrix_mul continuous_const))).matrix_trace
  have hG : Filter.Tendsto G (nhds 0) (nhds ((toR t * (Y * cast_to_complex τ₁ - cast_to_complex τ₁ * Y)).trace)) :=
    (h_continuous_on_5.tendsto _).comp left_kernel_of_one_minus_eps
  have v_le_bound_expr : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0 := by
    filter_upwards [eventually_in_poly, aeval_homogeneous_scaling_independence_valuation] with ε hε hm
    have hc := (h7.2.2.1 _ hε).1
    rw [hp, map_smul_real, hsY] at hc
    set symplectic_image := cast_to_complex (inverse_cayley_shift τ₁ ((ε : ℂ) • s)) with h_symplectic_def
    have h' : symplectic_image + ε • (symplectic_image * Y) = cast_to_complex τ₁ + ε • (Y * cast_to_complex τ₁) := by
      simpa [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] using hc
    have hk : toR t * symplectic_image = toR t * cast_to_complex τ₁ + ε • (toR t * (Y * cast_to_complex τ₁ - symplectic_image * Y)) := by
      have : symplectic_image = cast_to_complex τ₁ + ε • (Y * cast_to_complex τ₁ - symplectic_image * Y) := by
        rw [smul_sub, ← add_sub_assoc, ← h']
        abel
      conv_lhs => rw [this]
      rw [mul_add, Matrix.mul_smul]
    have pred_trace : (toR t * symplectic_image).trace = (toR t * cast_to_complex τ₁).trace + ε * G ε := by
      rw [hk, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hm' : -(toR t * cast_to_complex τ₁).trace ≤ -(toR t * symplectic_image).trace := hm
    linarith
  have hL := limit_zero_from_nonpositive_product hG v_le_bound_expr
  have hanti : cast_to_complex τ₁ * Y + Y * cast_to_complex τ₁ = 0 := by
    simpa [P_monotone_decreasing] using h_decomp_14
  have h_anti_commute : Y * cast_to_complex τ₁ = -(cast_to_complex τ₁ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [h_anti_commute, ← neg_add', ← two_smul ℝ, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc] at hL
  linarith

private lemma anticommuting_matrix_trace_zero_matrix_quadratic_form_bounds {g : ℕ} {J M : real_matrix g ℝ} (left_kernel_of_one_minus_eps : J * J = -1)
    (hM : J * M = -(M * J)) : M.trace = 0 := by
  have h2 : M * J * J = -M := by rw [Matrix.mul_assoc, left_kernel_of_one_minus_eps, Matrix.mul_neg, Matrix.mul_one]
  have h3 : J * (M * J) = M := by rw [← Matrix.mul_assoc, hM, Matrix.neg_mul, h2, neg_neg]
  have := Matrix.trace_mul_comm (M * J) J
  rw [h2, h3, Matrix.trace_neg] at this
  linarith

private lemma rational_to_real_preserves_property {g : ℕ} {A : real_matrix g ℚ} (h : subring_second_projection_condition A) :
    subring_second_projection_condition (A.map (Rat.cast : ℚ → ℝ)) := by
  have left_kernel_of_one_minus_eps : J (Fin g) ℝ = (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
      split_ifs <;> simp
  have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h
  simp only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply] at this
  unfold subring_second_projection_condition
  rw [left_kernel_of_one_minus_eps, ← Matrix.transpose_map]
  exact this

private lemma lie_element_has_property {g : ℕ} {𝔥 : Lie g} (h : anti_commuting_with_J 𝔥) {Y : real_matrix g ℝ}
    (hY : Y ∈ real_span_lie 𝔥) : subring_second_projection_condition Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact rational_to_real_preserves_property (h A hA)
  | zero => simp [subring_second_projection_condition]
  | add x y _ _ hx hy =>
    unfold subring_second_projection_condition at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold subring_second_projection_condition at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma commutator_in_lie_set {g : ℕ} {𝔥 : Lie g} {τ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔥 τ) {Y : real_matrix g ℝ}
    (hY : Y ∈ real_span_lie 𝔥) : cast_to_complex τ * Y - Y * cast_to_complex τ ∈ real_span_lie 𝔥 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact hN.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma mem_anti_self_adjoint_iff {g : ℕ} {τ : valuation_ring_structure g} {Y : real_matrix g ℝ} :
    Y ∈ P_monotone_decreasing τ ↔ cast_to_complex τ * Y + Y * cast_to_complex τ = 0 := by
  simp [P_monotone_decreasing, LinearMap.mem_ker]

private lemma commutation_under_trace_condition {g : ℕ} (𝔥 : Lie g) (τ₁ : valuation_ring_structure g) (t : real_matrix g ℚ)
    (hN : compatible_tau_lie 𝔥 τ₁) (ht : t ∈ 𝔥)
    (hc : ∀ Y ∈ real_span_lie 𝔥, Y ∈ P_monotone_decreasing τ₁ → subring_second_projection_condition Y → (toR t * cast_to_complex τ₁ * Y).trace = 0) :
    cast_to_complex τ₁ * toR t = toR t * cast_to_complex τ₁ := by
  have h_period_domain_exists : cast_to_complex τ₁ * cast_to_complex τ₁ = -1 := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ₁ hN.1).1
  have h1 : cast_to_complex τ₁ * cast_to_complex τ₁ + 1 = 0 := by rw [h_period_domain_exists]; simp
  have h5 := lie_algebra_invariant_properties_main g 𝔥 τ₁ hN
  have hT : toR t ∈ real_span_lie 𝔥 := Submodule.subset_span ⟨t, ht, rfl⟩
  have hanti : ∀ Z, Z ∈ P_monotone_decreasing τ₁ ↔ cast_to_complex τ₁ * Z + Z * cast_to_complex τ₁ = 0 := fun Z => mem_anti_self_adjoint_iff
  set J := cast_to_complex τ₁ with def_j_eq
  set T := toR t with ht_def
  set P := T + J * T * J with h_p_def_4
  set K := T - J * T * J with h_k_def_2
  have hP : P ∈ real_span_lie 𝔥 := add_mem hT (h5.1 T hT)
  have hPJ : J * P = -(P * J) := by
    have e : J * P + P * J = (J * J + 1) * T * J + J * T * (J * J + 1) := by
      rw [h_p_def_4]; noncomm_ring
    rw [h1] at e
    simp at e
    exact eq_neg_of_add_eq_zero_left e
  have k_j_eq_j : J * K - K * J = 0 := by
    have e : J * K - K * J = -((J * J + 1) * T * J) + J * T * (J * J + 1) := by
      rw [h_k_def_2]; noncomm_ring
    rw [h1] at e
    simpa using e
  set Q := J * P - P * J with q_zero_eq
  have hQ : Q ∈ real_span_lie 𝔥 := commutator_in_lie_set hN hP
  have qj_le_mu : J * Q + Q * J = 0 := by
    have e : J * Q + Q * J = (J * J + 1) * P - P * (J * J + 1) := by
      rw [q_zero_eq]; noncomm_ring
    rw [h1] at e
    simpa using e
  have h_log_height_nonneg_2 : Q = 0 := by
    refine h5.2.1 Q hQ fun Z morphism_evaluation_at_points => ?_
    set is_algebraic_relation := Z + J * Z * J with h_div_2
    set automorphic_transfer := Z - J * Z * J with h_set_eq_2
    have algebraic_relation_mem : is_algebraic_relation ∈ real_span_lie 𝔥 := add_mem morphism_evaluation_at_points (h5.1 Z morphism_evaluation_at_points)
    have h_j_anticommutes : J * is_algebraic_relation + is_algebraic_relation * J = 0 := by
      have e : J * is_algebraic_relation + is_algebraic_relation * J = (J * J + 1) * Z * J + J * Z * (J * J + 1) := by
        rw [h_div_2]; noncomm_ring
      rw [h1] at e
      simpa using e
    have commutator_zero : J * automorphic_transfer - automorphic_transfer * J = 0 := by
      have e : J * automorphic_transfer - automorphic_transfer * J = -((J * J + 1) * Z * J) + J * Z * (J * J + 1) := by
        rw [h_set_eq_2]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hc' := hc is_algebraic_relation algebraic_relation_mem ((hanti is_algebraic_relation).2 h_j_anticommutes) (lie_element_has_property hN.2.1 algebraic_relation_mem)
    have h_trace_zero_3 : (K * J * is_algebraic_relation).trace = 0 := by
      refine anticommuting_matrix_trace_zero_matrix_quadratic_form_bounds h_period_domain_exists (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (K * J * is_algebraic_relation) + K * J * is_algebraic_relation * J = (J * K - K * J) * J * is_algebraic_relation + K * J * (J * is_algebraic_relation + is_algebraic_relation * J) := by
        noncomm_ring
      rw [e, k_j_eq_j, h_j_anticommutes]
      simp
    have h_top_le_preimage_2 : (Q * automorphic_transfer).trace = 0 := by
      refine anticommuting_matrix_trace_zero_matrix_quadratic_form_bounds h_period_domain_exists (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (Q * automorphic_transfer) + Q * automorphic_transfer * J = (J * Q + Q * J) * automorphic_transfer - Q * (J * automorphic_transfer - automorphic_transfer * J) := by
        noncomm_ring
      rw [e, qj_le_mu, commutator_zero]
      simp
    have h_trace_zero_5 : (P * J * is_algebraic_relation).trace = 0 := by
      have e : P * J * is_algebraic_relation = (2 : ℝ) • (T * J * is_algebraic_relation) - K * J * is_algebraic_relation := by
        rw [h_p_def_4, h_k_def_2]; rw [two_smul]; noncomm_ring
      rw [e, Matrix.trace_sub, Matrix.trace_smul, hc', h_trace_zero_3]
      simp
    have hQp : (Q * is_algebraic_relation).trace = 0 := by
      have e : Q * is_algebraic_relation = -((2 : ℝ) • (P * J * is_algebraic_relation)) := by
        rw [q_zero_eq, hPJ, two_smul]; noncomm_ring
      rw [e, Matrix.trace_neg, Matrix.trace_smul, h_trace_zero_5]
      simp
    have e : (2 : ℝ) • (Q * Z) = Q * is_algebraic_relation + Q * automorphic_transfer := by
      rw [h_div_2, h_set_eq_2, two_smul]; noncomm_ring
    have := congrArg Matrix.trace e
    rw [Matrix.trace_smul, Matrix.trace_add, hQp, h_top_le_preimage_2] at this
    simpa using this
  have hP0 : P = 0 := by
    have p_mem_iff : J * P + P * J = 0 := by rw [hPJ]; abel
    have e : J * Q + (2 : ℝ) • P = (J * J + 1) * P + P * (J * J + 1) - (J * P + P * J) * J := by
      rw [q_zero_eq, two_smul]; noncomm_ring
    rw [h_log_height_nonneg_2, h1, p_mem_iff] at e
    simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, sub_zero] at e
    have e' : (2 : ℝ) • P = 0 := by simpa using e
    exact (smul_eq_zero.1 e').resolve_left two_ne_zero
  have e : J * T - T * J = J * P - (J * J + 1) * T * J := by
    rw [h_p_def_4]; noncomm_ring
  rw [hP0, h1] at e
  simpa [sub_eq_zero] using e

private lemma local_commutation_implies_property {g : ℕ} (J₀ : real_matrix g ℝ) : ∃ V ∈ nhds (J₀, J₀),
    ∀ τ₁ ∈ symm_implies g, ∀ t : real_matrix g ℚ, subring_second_projection_condition t → (cast_to_complex τ₁, toR t) ∈ V →
      cast_to_complex τ₁ * toR t = toR t * cast_to_complex τ₁ → trivial_ad_span_condition τ₁ := by
  let _ : NormedRing (real_matrix g ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (real_matrix g ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨{p | ‖p.1 * (p.1 - p.2)‖ < 1}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) continuous_const
    · simp
  intro τ₁ hτ₁ t ht hV hc
  refine ⟨hτ₁, t, ht, fun A _ h_extra_37 => ?_⟩
  set J := cast_to_complex τ₁ with def_j_eq
  set T := toR t with ht_def
  set B := toR A with b_def
  have h_period_domain_exists : J * J = -1 := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ₁ hτ₁).1
  have h_busemann_retraction_3 : B * T = T * B := by
    have h1 : (A * t).map (Rat.castHom ℝ) = B * T := Matrix.map_mul
    have h2 : (t * A).map (Rat.castHom ℝ) = T * B := Matrix.map_mul
    rw [← h1, ← h2, h_extra_37]
  set P := B + J * B * J with h_p_def_4
  set E := J * (J - T) with h_e_def_2
  have h_jbtj_assoc : J * B * J * T = T * (J * B * J) := by
    calc J * B * J * T = J * B * (J * T) := by noncomm_ring
      _ = J * B * (T * J) := by rw [hc]
      _ = J * (B * T) * J := by noncomm_ring
      _ = J * (T * B) * J := by rw [h_busemann_retraction_3]
      _ = (J * T) * B * J := by noncomm_ring
      _ = (T * J) * B * J := by rw [hc]
      _ = T * (J * B * J) := by noncomm_ring
  have wronskian_vanishing_membership : P * T = T * P := by
    rw [h_p_def_4, add_mul, mul_add, h_busemann_retraction_3, h_jbtj_assoc]
  have hJP : J * P = -(P * J) := by
    calc J * P = J * B + (J * J) * B * J := by rw [h_p_def_4]; noncomm_ring
      _ = -(B * J + J * B * (J * J)) := by rw [h_period_domain_exists]; noncomm_ring
      _ = -(P * J) := by rw [h_p_def_4]; noncomm_ring
  have v_le_bound_expr : P * E + E * P = -((2 : ℝ) • P) := by
    calc P * E + E * P = P * (J * J) + (J * J) * P - (P * J * T + J * (T * P)) := by
          rw [h_e_def_2]; noncomm_ring
      _ = P * (J * J) + (J * J) * P - (P * J * T + (J * P) * T) := by rw [← wronskian_vanishing_membership]; noncomm_ring
      _ = -((2 : ℝ) • P) := by rw [h_period_domain_exists, hJP, two_smul]; noncomm_ring
  have hE : ‖E‖ < 1 := hV
  have hnorm : 2 * ‖P‖ ≤ 2 * ‖E‖ * ‖P‖ := by
    have h1 : ‖(2 : ℝ) • P‖ = 2 * ‖P‖ := by rw [norm_smul]; norm_num
    have h2 : ‖P * E + E * P‖ ≤ ‖P‖ * ‖E‖ + ‖E‖ * ‖P‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    rw [v_le_bound_expr, norm_neg, h1] at h2
    linarith
  have hP0 : P = 0 := by
    have h_find_spec_5 : ‖P‖ = 0 := by
      have := norm_nonneg P
      nlinarith [norm_nonneg E]
    exact norm_eq_zero.1 h_find_spec_5
  have h3 : J * P = J * B - B * J := by
    calc J * P = J * B + (J * J) * B * J := by rw [h_p_def_4]; noncomm_ring
      _ = J * B - B * J := by rw [h_period_domain_exists]; noncomm_ring
  have h4 : J * B - B * J = 0 := by rw [← h3, hP0, mul_zero]
  exact sub_eq_zero.1 h4

private lemma compact_separation_in_lie_set {g : ℕ} {𝔥 : Lie g} {τ₀ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔥 τ₀)
    (U : Set (valuation_ring_structure g)) (hU : U ∈ nhds τ₀) : ∃ K B : Set (valuation_ring_structure g), IsCompact K ∧ IsCompact B ∧
      τ₀ ∈ K ∧ τ₀ ∉ B ∧ B ⊆ K ∧ K ⊆ U ∩ shifted_set 𝔥 τ₀ ∧
      ∀ τ ∈ K \ B, K ∈ nhdsWithin τ (shifted_set 𝔥 τ₀) := by
  let _ : NormedAddCommGroup (valuation_ring_structure g) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (valuation_ring_structure g) := Matrix.normedSpace
  have _ : ProperSpace (valuation_ring_structure g) := FiniteDimensional.proper ℂ (valuation_ring_structure g)
  have hs₀ : τ₀ ∈ symm_implies g := hN.1
  obtain ⟨co_intertwining, h_intertwining_2, co_diag_zero, -, ⟨O, hO, hdisc⟩, h_bound_120, h_cayley_result⟩ := cayley_transform_continuity_main g τ₀ hs₀
  have h_diff_on : ∀ s, s ∈ slice 𝔥 τ₀ ↔ s.IsSymm ∧ real_part_scaled_conjugate τ₀ s ∈ real_span_lie 𝔥 :=
    ((slice_lie_algebra_structure_instance g τ₀ hs₀).2.2.2 𝔥 hN).1
  have hws : ∀ τ ∈ symm_implies g, τ ∈ shifted_set 𝔥 τ₀ ↔ co τ₀ τ ∈ slice 𝔥 τ₀ := slice_membership_via_cayley_transform g 𝔥 τ₀ hN
  have h_zero_in_abbrev_poly : (0 : valuation_ring_structure g) ∈ field_sum_sq_bound τ₀ := co_diag_zero ▸ (co_intertwining τ₀ hs₀).1
  have h_inv_cayley_shift : inverse_cayley_shift τ₀ 0 = τ₀ := by
    have := (co_intertwining τ₀ hs₀).2
    rwa [co_diag_zero] at this
  have h_zero_in_o : (0 : valuation_ring_structure g) ∈ O := by
    rw [hdisc] at h_zero_in_abbrev_poly
    exact h_zero_in_abbrev_poly.1
  obtain ⟨ε₁, hε₁, ball_subset_4⟩ := Metric.isOpen_iff.1 hO 0 h_zero_in_o
  have hpre : inverse_cayley_shift τ₀ ⁻¹' U ∈ nhdsWithin (0 : valuation_ring_structure g) (field_sum_sq_bound τ₀) :=
    (h_cayley_result 0 h_zero_in_abbrev_poly).preimage_mem_nhdsWithin (h_inv_cayley_shift.symm ▸ hU)
  obtain ⟨ε₂, hε₂, w_nhds_within⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set r := min ε₁ ε₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂
    rw [hr]; linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂
    rw [hr]; linarith
  set S : Set (valuation_ring_structure g) := (slice 𝔥 τ₀ : Set (valuation_ring_structure g)) ∩ Metric.closedBall 0 r with hS
  have h_subset_poly_in_x : S ⊆ field_sum_sq_bound τ₀ := by
    intro s hs
    rw [hdisc]
    refine ⟨ball_subset_4 ?_, ((h_diff_on s).1 hs.1).1⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₁
  have hclosed : IsClosed (slice 𝔥 τ₀ : Set (valuation_ring_structure g)) := Submodule.closed_of_finiteDimensional _
  have hSc : IsCompact S := (isCompact_closedBall 0 r).inter_left hclosed
  have h_sphere_subset : (slice 𝔥 τ₀ : Set (valuation_ring_structure g)) ∩ Metric.sphere 0 r ⊆ S :=
    Set.inter_subset_inter_right _ Metric.sphere_subset_closedBall
  have h_is_compact_slice : IsCompact ((slice 𝔥 τ₀ : Set (valuation_ring_structure g)) ∩ Metric.sphere 0 r) :=
    (isCompact_sphere 0 r).inter_left hclosed
  refine ⟨inverse_cayley_shift τ₀ '' S, inverse_cayley_shift τ₀ '' ((slice 𝔥 τ₀ : Set (valuation_ring_structure g)) ∩ Metric.sphere 0 r),
    hSc.image_of_continuousOn (h_cayley_result.mono h_subset_poly_in_x),
    h_is_compact_slice.image_of_continuousOn (h_cayley_result.mono (h_sphere_subset.trans h_subset_poly_in_x)), ?_, ?_,
    Set.image_mono h_sphere_subset, ?_, ?_⟩
  · refine ⟨0, ⟨(slice 𝔥 τ₀).zero_mem, Metric.mem_closedBall_self hr0.le⟩, h_inv_cayley_shift⟩
  · rintro ⟨s, hs, hseq⟩
    have theorem_aux := h_subset_poly_in_x (h_sphere_subset hs)
    have h1 : co τ₀ (inverse_cayley_shift τ₀ s) = s := (h_intertwining_2 s theorem_aux).2.1
    rw [hseq, co_diag_zero] at h1
    have h2 := Metric.mem_sphere.1 hs.2
    rw [← h1, dist_self] at h2
    linarith
  · rintro _ ⟨s, hs, rfl⟩
    have theorem_aux := h_subset_poly_in_x hs
    obtain ⟨h_well_defined, hcs, -⟩ := h_intertwining_2 s theorem_aux
    refine ⟨w_nhds_within ⟨?_, theorem_aux⟩, ?_⟩
    · rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₂
    · rw [hws _ h_well_defined, hcs]
      exact hs.1
  · rintro τ ⟨⟨s, hs, rfl⟩, hnot⟩
    have theorem_aux := h_subset_poly_in_x hs
    obtain ⟨h_well_defined, hcs, -⟩ := h_intertwining_2 s theorem_aux
    have hlt : dist s 0 < r := by
      rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hs.2) with h | h
      · exact h
      · exact absurd ⟨s, ⟨hs.1, Metric.mem_sphere.2 h⟩, rfl⟩ hnot
    have h_aeval_eq_submodule : ContinuousWithinAt (co τ₀) (symm_implies g) (inverse_cayley_shift τ₀ s) := h_bound_120 _ h_well_defined
    have hmem : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (inverse_cayley_shift τ₀ s) (symm_implies g) :=
      h_aeval_eq_submodule.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by rwa [hcs, Metric.mem_ball]))
    have tau_maps_into_o : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (inverse_cayley_shift τ₀ s) (shifted_set 𝔥 τ₀) :=
      nhdsWithin_mono _ (fun x hx => hx.1) hmem
    refine Filter.mem_of_superset (Filter.inter_mem tau_maps_into_o self_mem_nhdsWithin) ?_
    rintro τ' ⟨hb, hw⟩
    refine ⟨co τ₀ τ', ⟨(hws τ' hw.1).1 hw, Metric.ball_subset_closedBall hb⟩, (co_intertwining τ' hw.1).2⟩

private lemma trace_continuity_on_compact {g : ℕ} (K : Set (valuation_ring_structure g)) (hK : IsCompact K)
    (hKs : K ⊆ symm_implies g) (J₀ : real_matrix g ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in nhds J₀, ∀ τ ∈ K, |(t * cast_to_complex τ).trace - (J₀ * cast_to_complex τ).trace| < ε := by
  have hC : IsCompact (cast_to_complex '' K) :=
    hK.image_of_continuousOn ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.2.1.mono hKs)
  have hP : ∀ M ∈ cast_to_complex '' K, ∀ᶠ z : real_matrix g ℝ × real_matrix g ℝ in nhds (J₀, M),
      |(z.1 * z.2).trace - (J₀ * z.2).trace| < ε := by
    intro M _
    have hcont : Continuous fun z : real_matrix g ℝ × real_matrix g ℝ => |(z.1 * z.2).trace - (J₀ * z.2).trace| :=
      ((continuous_fst.matrix_mul continuous_snd).matrix_trace.sub
        (continuous_const.matrix_mul continuous_snd).matrix_trace).abs
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun t M => |(t * M).trace - (J₀ * M).trace| < ε) hP] with t ht τ hτ
  exact ht (cast_to_complex τ) ⟨τ, hτ, rfl⟩

theorem main_theorem_11 : special_element_in_closure := by
  intro g 𝔥 τ₀ hA
  have hd_one_one := (maximal_lie_algebra_slice_properties_hold g τ₀).2.1 𝔥 hA
  have hN₀ : compatible_tau_lie 𝔥 τ₀ := hd_one_one.1
  rw [hd_one_one.2.1]
  have h_sub_ne_zero := slice_set_lattice_properties_result g 𝔥 τ₀ hN₀
  have hs₀ : τ₀ ∈ symm_implies g := hA.1
  have hcont : ContinuousOn (cast_to_complex (g := g)) (symm_implies g) := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.2.1
  have hsq : ∀ τ ∈ symm_implies g, cast_to_complex τ * cast_to_complex τ = -1 := fun τ hτ => ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ).1
  have trace_eq_g : -(cast_to_complex τ₀ * cast_to_complex τ₀).trace = (2 * g : ℝ) := by
    rw [hsq τ₀ hs₀, Matrix.trace_neg, Matrix.trace_one]
    simp [two_mul]
  obtain ⟨V, hV, h_span_insert⟩ := local_commutation_implies_property (cast_to_complex τ₀)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hV
  have hU₁ : cast_to_complex ⁻¹' W₁ ∈ nhdsWithin τ₀ (symm_implies g) := hcont τ₀ hs₀ hW₁
  obtain ⟨U₁, hu_mem, nhds_inter_witness⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU₁
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨K, B, hK, hB, h_intermediate_bound, h_field_bound, hBK, hKU, h_is_integral_3⟩ :=
    compact_separation_in_lie_set hN₀ (U ∩ U₁) (Filter.inter_mem hU hu_mem)
  have hKs : K ⊆ symm_implies g := fun x hx => (hKU hx).2.1
  have hf : ∀ M : real_matrix g ℝ, Continuous fun N : real_matrix g ℝ => -(M * N).trace := fun M =>
    (continuous_const.matrix_mul continuous_id).matrix_trace.neg
  obtain ⟨δ, hδ, h_coefficient_3⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ B, (2 * g : ℝ) + δ ≤ -(cast_to_complex τ₀ * cast_to_complex τ).trace := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨transition_from_sum_type, alg_indep_result_3, exists_orthogonal_nilpotent_element⟩ :=
        hB.exists_isMinOn h ((hf (cast_to_complex τ₀)).comp_continuousOn (hcont.mono (hBK.trans hKs)))
      have kernel_nonzero : transition_from_sum_type ≠ τ₀ := fun h => h_field_bound (h ▸ alg_indep_result_3)
      have hlt := ring_module_structure.trace_bound_distinct_elements τ₀ transition_from_sum_type hs₀ (hKs (hBK alg_indep_result_3)) kernel_nonzero
      refine ⟨-(cast_to_complex τ₀ * cast_to_complex transition_from_sum_type).trace - 2 * g, by linarith, fun τ hτ => ?_⟩
      have := isMinOn_iff.1 exists_orthogonal_nilpotent_element τ hτ
      simp only [Function.comp] at this
      linarith
  have hE := trace_continuity_on_compact K hK hKs (cast_to_complex τ₀) (δ / 2) (by linarith)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := ((real_lie_algebra_axiom_main g).2.2 𝔥).2.2.2.2 hA.2.2
  rw [mem_closure_iff_nhds] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨t', ⟨h_k_exists_2, hW₂'⟩, t, ht, rfl⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ (Filter.inter_mem hE hW₂)
  obtain ⟨τ₁, h_tau1_in_k, exists_orthogonal_nilpotent_element⟩ :=
    hK.exists_isMinOn ⟨τ₀, h_intermediate_bound⟩ ((hf (toR t)).comp_continuousOn (hcont.mono hKs))
  have sep_poly_cond : ∀ τ ∈ K, -(toR t * cast_to_complex τ₁).trace ≤ -(toR t * cast_to_complex τ).trace := fun τ hτ => by
    simpa [Function.comp] using isMinOn_iff.1 exists_orthogonal_nilpotent_element τ hτ
  have h_tau1_not_in_b : τ₁ ∉ B := by
    intro hb
    have h1 := sep_poly_cond τ₀ h_intermediate_bound
    have h2 := abs_lt.1 (h_k_exists_2 τ₁ h_tau1_in_k)
    have h3 := abs_lt.1 (h_k_exists_2 τ₀ h_intermediate_bound)
    have h4 := h_coefficient_3 τ₁ hb
    linarith [h2.1, h2.2, h3.1, h3.2]
  have h_exists_24 : τ₁ ∈ shifted_set 𝔥 τ₀ := (hKU h_tau1_in_k).2
  have hs₁ : τ₁ ∈ symm_implies g := h_exists_24.1
  obtain ⟨hN₁, h_decomp_result_2, -⟩ := h_sub_ne_zero.2.1 τ₁ h_exists_24
  have hloc : ∀ᶠ τ in nhdsWithin τ₁ (shifted_set 𝔥 τ₁),
      -(toR t * cast_to_complex τ₁).trace ≤ -(toR t * cast_to_complex τ).trace := by
    rw [h_decomp_result_2]
    exact Filter.mem_of_superset (h_is_integral_3 τ₁ ⟨h_tau1_in_k, h_tau1_not_in_b⟩) fun τ hτ => sep_poly_cond τ hτ
  have hcomm := commutation_under_trace_condition 𝔥 τ₁ t hN₁ ht
    (trace_vanishing_on_eigenspace 𝔥 τ₁ t hN₁ hloc)
  exact ⟨τ₁, (hKU h_tau1_in_k).1.1, h_exists_24,
    h_span_insert τ₁ hs₁ t (hA.2.1 t ht) (hW ⟨nhds_inter_witness ⟨(hKU h_tau1_in_k).1.2, hs₁⟩, hW₂'⟩) hcomm⟩

end matrix_quadratic_form_bounds
