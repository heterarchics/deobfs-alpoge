import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_linear_map_lift
import Proofs.lie_algebra_pos_def
import Proofs.hermitian_matrix_properties
import Proofs.slice_lie_algebra
import Proofs.anticommuting_matrix_identities
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex Set Filter Topology Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem lie_elements_are_pos_def {𝔩 : Lie g} (h : anti_commuting_with_J 𝔩) {Y : real_matrix g ℝ} (hY : Y ∈ real_span_lie 𝔩) : subring_second_projection_condition Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix
      (show Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0 from h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have left_kernel_of_one_minus_eps : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
      simp only [RingHom.mapMatrix_apply, Matrix.J, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]
    have hT : (Rat.castHom ℝ).mapMatrix Aᵀ = (A.map (Rat.cast : ℚ → ℝ))ᵀ := by
      simp [Matrix.transpose_map]
    have hA : (Rat.castHom ℝ).mapMatrix A = A.map (Rat.cast : ℚ → ℝ) := by
      simp
    rw [left_kernel_of_one_minus_eps, hT, hA] at hA'
    exact hA'
  | zero => simp [subring_second_projection_condition]
  | add x y _ _ hx hy =>
    unfold subring_second_projection_condition at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold subring_second_projection_condition at *
    rw [transpose_smul, smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private theorem cone_is_closed_matrix_quadratic_form_bounds (𝔩 : Lie g) : IsClosed (real_span_lie 𝔩 : Set (real_matrix g ℝ)) :=
  Submodule.closed_of_finiteDimensional (real_span_lie 𝔩)

private theorem orbit_closure_is_orbit (𝔩 : Lie g) (τ₀ : valuation_ring_structure g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g)
    (hc : τ ∈ closure (shifted_set 𝔩 τ₀)) : τ ∈ shifted_set 𝔩 τ₀ := by
  have hcont : ContinuousWithinAt (fun τ => cast_to_complex τ - cast_to_complex τ₀) (shifted_set 𝔩 τ₀) τ :=
    (((period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.2.1 τ hτ).mono fun x hx => hx.1).sub continuousWithinAt_const
  have hsub : (fun τ => cast_to_complex τ - cast_to_complex τ₀) '' shifted_set 𝔩 τ₀ ⊆ real_span_lie 𝔩 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  exact ⟨hτ, (cone_is_closed_matrix_quadratic_form_bounds 𝔩).closure_subset_iff.2 hsub (hcont.mem_closure_image hc)⟩

private theorem orbit_membership_transitive {𝔩 : Lie g} {τ₀ τ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ₀) (hτ : τ ∈ shifted_set 𝔩 τ₀) :
    compatible_tau_lie 𝔩 τ := by
  obtain ⟨-, homogeneous_submodule_as_span, hn⟩ := h
  refine ⟨hτ.1, homogeneous_submodule_as_span, fun A hA => ?_⟩
  have hb := ((real_lie_algebra_axiom_main g).2.2 𝔩).2.2.1 _ hτ.2 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  have he : cast_to_complex τ * toR A - toR A * cast_to_complex τ = (cast_to_complex τ₀ * toR A - toR A * cast_to_complex τ₀) +
      ((cast_to_complex τ - cast_to_complex τ₀) * toR A - toR A * (cast_to_complex τ - cast_to_complex τ₀)) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [he]
  exact add_mem (hn A hA) hb

private theorem orbit_constancy {𝔩 : Lie g} {τ₀ τ : valuation_ring_structure g} (hτ : τ ∈ shifted_set 𝔩 τ₀) :
    shifted_set 𝔩 τ = shifted_set 𝔩 τ₀ := by
  ext τ'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using add_mem h2 hτ.2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using sub_mem h2 hτ.2

private theorem local_exponential_approximation {τ₁ : valuation_ring_structure g} (h₁ : τ₁ ∈ symm_implies g) {s : valuation_ring_structure g} (hs : s.IsSymm)
    {U : Set (valuation_ring_structure g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (ε : ℂ) • s ∈ field_sum_sq_bound τ₁ ∧ inverse_cayley_shift τ₁ ((ε : ℂ) • s) ∈ U := by
  obtain ⟨cayley_cont_result, -, continuity_bound, -, ⟨O, hO, hdisc⟩, -, cayley_continuity_witness⟩ := cayley_transform_continuity_main g τ₁ h₁
  have h0 : (0 : valuation_ring_structure g) ∈ field_sum_sq_bound τ₁ := by
    have := (cayley_cont_result τ₁ h₁).1
    rwa [continuity_bound] at this
  have h_shift_zero_id : inverse_cayley_shift τ₁ 0 = τ₁ := by
    have := (cayley_cont_result τ₁ h₁).2
    rwa [continuity_bound] at this
  have hc : Continuous fun t : ℝ => (t : ℂ) • s := by fun_prop
  have zero_in_ideal_2 : (0 : valuation_ring_structure g) ∈ O := by
    rw [hdisc] at h0
    exact h0.1
  have h_eventually_in_poly : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ field_sum_sq_bound τ₁ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ O := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa using hO.mem_nhds zero_in_ideal_2
    filter_upwards [hmem] with t ht
    rw [hdisc]
    exact ⟨ht, hs.smul _⟩
  have htend : Tendsto (fun t : ℝ => (t : ℂ) • s) (𝓝 0) (𝓝[field_sum_sq_bound τ₁] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h_eventually_in_poly⟩
    simpa using hc.tendsto 0
  have h_eventually_in_u : ∀ᶠ t : ℝ in 𝓝 0, inverse_cayley_shift τ₁ ((t : ℂ) • s) ∈ U := by
    have hw := (cayley_continuity_witness 0 h0).tendsto.comp htend
    rw [h_shift_zero_id] at hw
    exact hw (hU.mem_nhds hτ₁)
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((t : ℂ) • s ∈ field_sum_sq_bound τ₁ ∧ inverse_cayley_shift τ₁ ((t : ℂ) • s) ∈ U) ∧ t ≠ 0 :=
    ((h_eventually_in_poly.and h_eventually_in_u).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hd, hu⟩, hε⟩ := aeval_homogeneous_scaling_independence_valuation.exists
  exact ⟨ε, hε, hd, hu⟩

private theorem orbit_inclusion_from_cone_ordering {𝔩 coset_elem : Lie g} {τ₀ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ₀) (h' : compatible_tau_lie coset_elem τ₀)
    (hle : real_span_lie 𝔩 ⊓ P_monotone_decreasing τ₀ ≤ real_span_lie coset_elem) : shifted_set 𝔩 τ₀ ⊆ shifted_set coset_elem τ₀ := by
  intro τ hτ
  have hs := (slice_membership_via_cayley_transform g 𝔩 τ₀ h τ hτ.1).1 hτ
  obtain ⟨hsym, hY⟩ := (((slice_lie_algebra_structure_instance g τ₀ h.1).2.2.2 𝔩 h).1 (co τ₀ τ)).1 hs
  have hanti := ((slice_lie_algebra_structure_instance g τ₀ h.1).1 (co τ₀ τ) hsym).2
  have hs' : co τ₀ τ ∈ slice coset_elem τ₀ :=
    (((slice_lie_algebra_structure_instance g τ₀ h'.1).2.2.2 coset_elem h').1 (co τ₀ τ)).2 ⟨hsym, hle ⟨hY, hanti⟩⟩
  exact (slice_membership_via_cayley_transform g coset_elem τ₀ h' τ hτ.1).2 hs'

private theorem linearity_matrix_quadratic_form_bounds (τ₀ s : valuation_ring_structure g) (ε : ℝ) : real_part_scaled_conjugate τ₀ ((ε : ℂ) • s) = ε • real_part_scaled_conjugate τ₀ s := by
  ext i j
  simp [real_part_scaled_conjugate, exists_measurable, Matrix.mul_smul, Matrix.smul_mul]
  ring

private theorem orbit_separation_from_cone_ordering {𝔩 coset_elem : Lie g} {τ₁ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ₁) (h' : compatible_tau_lie coset_elem τ₁)
    (hle : ¬ real_span_lie 𝔩 ⊓ P_monotone_decreasing τ₁ ≤ real_span_lie coset_elem) {U : Set (valuation_ring_structure g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ τ ∈ U ∩ shifted_set 𝔩 τ₁, τ ∉ shifted_set coset_elem τ₁ := by
  obtain ⟨Y, h_y_exists_6, h_strict_witness⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨mem_inf_left, h_decomp_14⟩ := Submodule.mem_inf.1 h_y_exists_6
  have h7 := slice_lie_algebra_structure_instance g τ₁ h.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y h_decomp_14 (lie_elements_are_pos_def h.2.1 mem_inf_left)
  obtain ⟨ε, hε, hd, hU'⟩ := local_exponential_approximation h.1 hsym hU hτ₁
  obtain ⟨h_well_defined, co_intertwining, -⟩ := (cayley_transform_continuity_main g τ₁ h.1).2.1 _ hd
  have group_action_jet_smoothness : s ∈ slice 𝔩 τ₁ := ((h7.2.2.2 𝔩 h).1 s).2 ⟨hsym, hsY ▸ mem_inf_left⟩
  refine ⟨inverse_cayley_shift τ₁ ((ε : ℂ) • s), ⟨hU', ?_⟩, fun opaque_X_property_from_group_data => h_strict_witness ?_⟩
  · refine (slice_membership_via_cayley_transform g 𝔩 τ₁ h _ h_well_defined).2 ?_
    rw [co_intertwining]
    exact (slice 𝔩 τ₁).smul_mem _ group_action_jet_smoothness
  · have hsl' := (slice_membership_via_cayley_transform g coset_elem τ₁ h' _ h_well_defined).1 opaque_X_property_from_group_data
    rw [co_intertwining] at hsl'
    have hr := ((((slice_lie_algebra_structure_instance g τ₁ h'.1).2.2.2 coset_elem h').1 _).1 hsl').2
    rw [linearity_matrix_quadratic_form_bounds, hsY] at hr
    exact (Submodule.smul_mem_iff _ hε).1 hr

private theorem exists_continuous_rank_function_on_lie_element (𝔩 : Lie g) : ∃ F : real_matrix g ℝ → ℝ, Continuous F ∧
    ∀ τ, compatible_tau_lie 𝔩 τ → F (cast_to_complex τ) = finrank ℝ ↥(real_span_lie 𝔩 ⊓ P_monotone_decreasing τ) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (real_span_lie 𝔩)
  set P : real_matrix g ℝ →ₗ[ℝ] real_matrix g ℝ := (real_span_lie 𝔩).subtype ∘ₗ (real_span_lie 𝔩).projectionOnto q hq with hP
  have p_mem_prime : ∀ Z, P Z ∈ real_span_lie 𝔩 := fun Z => (((real_span_lie 𝔩).projectionOnto q hq) Z).2
  have h_fixed_2 : ∀ Z ∈ real_span_lie 𝔩, P Z = Z := fun Z morphism_evaluation_at_points => by
    simp [hP, Submodule.projectionOnto_apply_left hq ⟨Z, morphism_evaluation_at_points⟩]
  let T : real_matrix g ℝ → (real_matrix g ℝ →ₗ[ℝ] real_matrix g ℝ) := fun M =>
    ((1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ M ∘ₗ LinearMap.mulRight ℝ M)) ∘ₗ P
  have hT : ∀ M Z, T M Z = (1 / 2 : ℝ) • (P Z + M * P Z * M) := by
    intro M Z
    simp [T, mul_assoc]
  let b := Module.finBasis ℝ (real_matrix g ℝ)
  refine ⟨fun M => ∑ i, b.coord i (T M (b i)), ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    refine hc.comp ?_
    simp only [hT]
    exact (continuous_const : Continuous fun _ : real_matrix g ℝ => (1 / 2 : ℝ)).smul
      (continuous_const.add (Continuous.matrix_mul
      (Continuous.matrix_mul continuous_id (continuous_const : Continuous fun _ : real_matrix g ℝ => P (b i)))
      continuous_id))
  · intro τ hN
    have left_kernel_of_one_minus_eps : cast_to_complex τ * cast_to_complex τ = -1 := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hN.1).1
    have h5 := (lie_algebra_invariant_properties_main g 𝔩 τ hN).1
    have h_vf_bound : LinearMap.IsProj (real_span_lie 𝔩 ⊓ P_monotone_decreasing τ) (T (cast_to_complex τ)) := by
      constructor
      · intro Z
        rw [hT]
        refine ⟨(real_span_lie 𝔩).smul_mem _ ((real_span_lie 𝔩).add_mem (p_mem_prime Z) (h5 _ (p_mem_prime Z))), ?_⟩
        show _ ∈ LinearMap.ker _
        rw [LinearMap.mem_ker]
        simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        set W := P Z
        have e1 : cast_to_complex τ * (cast_to_complex τ * W * cast_to_complex τ) = -(W * cast_to_complex τ) := by
          rw [show cast_to_complex τ * (cast_to_complex τ * W * cast_to_complex τ) = (cast_to_complex τ * cast_to_complex τ) * W * cast_to_complex τ by noncomm_ring, left_kernel_of_one_minus_eps]
          noncomm_ring
        have e2 : cast_to_complex τ * W * cast_to_complex τ * cast_to_complex τ = -(cast_to_complex τ * W) := by
          rw [show cast_to_complex τ * W * cast_to_complex τ * cast_to_complex τ = cast_to_complex τ * W * (cast_to_complex τ * cast_to_complex τ) by noncomm_ring, left_kernel_of_one_minus_eps]
          noncomm_ring
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul, e1, e2,
          show cast_to_complex τ * W + -(W * cast_to_complex τ) + (W * cast_to_complex τ + -(cast_to_complex τ * W)) = 0 by abel, smul_zero]
      · rintro Z ⟨jac_det_field, hZ2⟩
        rw [hT, h_fixed_2 Z jac_det_field]
        have morphism_evaluation_at_points : cast_to_complex τ * Z + Z * cast_to_complex τ = 0 := by
          have := LinearMap.mem_ker.1 hZ2
          simpa only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
            using this
        have phi_preserves_sum_condition : cast_to_complex τ * Z * cast_to_complex τ = Z := by
          have : cast_to_complex τ * Z = -(Z * cast_to_complex τ) := eq_neg_of_add_eq_zero_left morphism_evaluation_at_points
          rw [this, neg_mul, mul_assoc, left_kernel_of_one_minus_eps]
          simp
        rw [phi_preserves_sum_condition, ← two_smul ℝ Z, smul_smul]
        norm_num
    rw [← h_vf_bound.trace, LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

private theorem continuous_integer_valued_on_interval_is_constant {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, f t = n) : f 0 = f 1 := by
  obtain ⟨a, ha⟩ := hn 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨c, hc⟩ := hn 1 ⟨zero_le_one, le_rfl⟩
  have pair_of_fin2 : ∀ n m : ℕ, (n : ℝ) ≠ m + 1 / 2 := by
    intro n m e
    have e' : ((2 * n : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective e'
    omega
  rw [ha, hc]
  rcases lt_trichotomy a c with hlt | heq | hlt
  · have hmem : (a : ℝ) + 1 / 2 ∈ Icc (f 0) (f 1) := by
      rw [ha, hc]
      have : (a : ℝ) + 1 ≤ c := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (pair_of_fin2 n a)
  · rw [heq]
  · have hmem : (c : ℝ) + 1 / 2 ∈ Icc (f 1) (f 0) := by
      rw [ha, hc]
      have : (c : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (pair_of_fin2 n c)

private theorem rank_constant_on_neighborhood {𝔩 : Lie g} {τ₀ τ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ₀) (hτ : τ ∈ shifted_set 𝔩 τ₀) :
    finrank ℝ ↥(real_span_lie 𝔩 ⊓ P_monotone_decreasing τ) = finrank ℝ ↥(real_span_lie 𝔩 ⊓ P_monotone_decreasing τ₀) := by
  obtain ⟨F, hF, h_rank_function⟩ := exists_continuous_rank_function_on_lie_element 𝔩
  obtain ⟨cayley_cont_result, h_cayley_continuity, continuity_bound, h_continuity_bound, -, -, transform_continuity⟩ := cayley_transform_continuity_main g τ₀ h.1
  have z_sub_x_ne_zero := slice_membership_via_cayley_transform g 𝔩 τ₀ h
  have h_tendsto_11 : τ ∈ symm_implies g := hτ.1
  set s := co τ₀ τ
  have hs : s ∈ slice 𝔩 τ₀ := (z_sub_x_ne_zero τ h_tendsto_11).1 hτ
  have theorem_aux : s ∈ field_sum_sq_bound τ₀ := (cayley_cont_result τ h_tendsto_11).1
  have h0 : (0 : valuation_ring_structure g) ∈ field_sum_sq_bound τ₀ := by
    rw [← continuity_bound]
    exact (cayley_cont_result τ₀ h.1).1
  have h_smul_in_poly : ∀ t ∈ Icc (0 : ℝ) 1, t • s ∈ field_sum_sq_bound τ₀ := fun t ht =>
    h_continuity_bound.smul_mem_of_zero_mem h0 theorem_aux ht
  have hws : ∀ t ∈ Icc (0 : ℝ) 1, inverse_cayley_shift τ₀ (t • s) ∈ shifted_set 𝔩 τ₀ := by
    intro t ht
    obtain ⟨h_well_defined, co_intertwining, -⟩ := h_cayley_continuity _ (h_smul_in_poly t ht)
    refine (z_sub_x_ne_zero _ h_well_defined).2 ?_
    rw [co_intertwining]
    exact Submodule.smul_of_tower_mem _ t hs
  have hf : ContinuousOn (fun t : ℝ => F (cast_to_complex (inverse_cayley_shift τ₀ (t • s)))) (Icc 0 1) := by
    refine hF.comp_continuousOn ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.2.1.comp ?_ fun t ht => (hws t ht).1)
    exact transform_continuity.comp (continuous_id.smul continuous_const).continuousOn fun t ht => h_smul_in_poly t ht
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, F (cast_to_complex (inverse_cayley_shift τ₀ (t • s))) = n := fun t ht =>
    ⟨_, h_rank_function _ (orbit_membership_transitive h (hws t ht))⟩
  have key := continuous_integer_valued_on_interval_is_constant hf hn
  have e0 : inverse_cayley_shift τ₀ ((0 : ℝ) • s) = τ₀ := by
    rw [zero_smul, ← continuity_bound]
    exact (cayley_cont_result τ₀ h.1).2
  have e1 : inverse_cayley_shift τ₀ ((1 : ℝ) • s) = τ := by
    rw [one_smul]
    exact (cayley_cont_result τ h_tendsto_11).2
  simp only [e0, e1] at key
  rw [h_rank_function τ₀ h, h_rank_function τ (orbit_membership_transitive h hτ)] at key
  exact_mod_cast key.symm

private theorem exists_point_avoiding_finite_cover {𝔩 : Lie g} {τ₀ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ₀)
    (𝒳 : Finset (Set (valuation_ring_structure g))) (h_coset_not_subset : ∀ X ∈ 𝒳, (∃ coset_elem τ', compatible_tau_lie coset_elem τ' ∧ X = shifted_set coset_elem τ') ∧ ¬ shifted_set 𝔩 τ₀ ⊆ X)
    {U : Set (valuation_ring_structure g)} (hU : IsOpen U) (kernel_nonzero : (U ∩ shifted_set 𝔩 τ₀).Nonempty) :
    ∃ τ ∈ U ∩ shifted_set 𝔩 τ₀, τ ∉ ⋃₀ (𝒳 : Set (Set (valuation_ring_structure g))) := by
  classical
  induction 𝒳 using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨τ, hτ⟩ := kernel_nonzero
    exact ⟨τ, hτ, by simp⟩
  | insert X 𝒴 _ ih =>
    obtain ⟨⟨coset_elem, τ', hN', rfl⟩, hns⟩ := h_coset_not_subset _ (Finset.mem_insert_self _ _)
    obtain ⟨τ₁, kernel_nonzero_witness, h_kernel_nonzero_2⟩ := kernel_nonzero
    have hfind : ∃ τ₂ ∈ U ∩ shifted_set 𝔩 τ₀, τ₂ ∉ shifted_set coset_elem τ' := by
      by_cases opaque_X_property_from_group_data : τ₁ ∈ shifted_set coset_elem τ'
      · have hN1 := orbit_membership_transitive h h_kernel_nonzero_2
        have n_ge_one := orbit_membership_transitive hN' opaque_X_property_from_group_data
        have e1 := orbit_constancy h_kernel_nonzero_2
        have e2 := orbit_constancy opaque_X_property_from_group_data
        have hle : ¬ real_span_lie 𝔩 ⊓ P_monotone_decreasing τ₁ ≤ real_span_lie coset_elem := fun hle => hns (by
          rw [← e1, ← e2]
          exact orbit_inclusion_from_cone_ordering hN1 n_ge_one hle)
        obtain ⟨τ₂, ⟨threshold_bound_indexing_construction, inv_decomp_hypotheses⟩, hn2⟩ := orbit_separation_from_cone_ordering hN1 n_ge_one hle hU kernel_nonzero_witness
        rw [e1] at inv_decomp_hypotheses
        rw [e2] at hn2
        exact ⟨τ₂, ⟨threshold_bound_indexing_construction, inv_decomp_hypotheses⟩, hn2⟩
      · exact ⟨τ₁, ⟨kernel_nonzero_witness, h_kernel_nonzero_2⟩, opaque_X_property_from_group_data⟩
    obtain ⟨τ₂, ⟨threshold_bound_indexing_construction, inv_decomp_hypotheses⟩, hn2⟩ := hfind
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : τ₂ ∉ closure (shifted_set coset_elem τ') := fun hc => hn2 (orbit_closure_is_orbit coset_elem τ' inv_decomp_hypotheses.1 hc)
    obtain ⟨τ, ⟨h_first_2, tau_le_bound⟩, h_inductive_result⟩ := ih (fun Y hY => h_coset_not_subset Y (Finset.mem_insert_of_mem hY))
      (hU.inter isClosed_closure.isOpen_compl) ⟨τ₂, ⟨threshold_bound_indexing_construction, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩, inv_decomp_hypotheses⟩
    refine ⟨τ, ⟨h_first_2.1, tau_le_bound⟩, ?_⟩
    rw [Finset.coe_insert, sUnion_insert]
    rintro (h1 | h1)
    · exact h_first_2.2 (subset_closure h1)
    · exact h_inductive_result h1

theorem slice_set_lattice_properties_result : galois_gl_finite_fiber := by
  intro g 𝔩 τ₀ h
  have homogeneous_component_id : τ₀ ∈ shifted_set 𝔩 τ₀ := ⟨h.1, by simp⟩
  refine ⟨homogeneous_component_id, fun τ hτ => ⟨orbit_membership_transitive h hτ, orbit_constancy hτ, ?_⟩,
    fun τ hτ hc => orbit_closure_is_orbit 𝔩 τ₀ hτ hc, fun coset_elem h' => ?_, ?_⟩
  · unfold ex_mem_degree_sum
    rw [rank_constant_on_neighborhood h hτ]
  · have key : shifted_set 𝔩 τ₀ ⊆ shifted_set coset_elem τ₀ ↔ real_span_lie 𝔩 ⊓ P_monotone_decreasing τ₀ ≤ real_span_lie coset_elem := by
      refine ⟨fun hsub => ?_, orbit_inclusion_from_cone_ordering h h'⟩
      by_contra hle
      obtain ⟨τ, ⟨-, hτ⟩, hτ'⟩ := orbit_separation_from_cone_ordering h h' hle isOpen_univ (mem_univ τ₀)
      exact hτ' (hsub hτ)
    refine ⟨key, fun hsub => ?_⟩
    have hle : real_span_lie 𝔩 ⊓ P_monotone_decreasing τ₀ ≤ real_span_lie coset_elem ⊓ P_monotone_decreasing τ₀ := le_inf (key.1 hsub) inf_le_right
    have h2 := (slice_lie_algebra_structure_instance g τ₀ h.1).2.2.2 𝔩 h
    have h2' := (slice_lie_algebra_structure_instance g τ₀ h.1).2.2.2 coset_elem h'
    have hmono := Submodule.finrank_mono hle
    refine ⟨by omega, fun h_half_dim => Subset.antisymm hsub (orbit_inclusion_from_cone_ordering h' h ?_)⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [← heq]
    exact inf_le_left
  · intro O 𝒳 hO h_tau0_nonneg hfin group_convolution_form hcov
    by_contra hno
    push Not at hno
    obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    obtain ⟨τ, hτ, h_inductive_result⟩ := exists_point_avoiding_finite_cover h F
      (fun X hX => ⟨group_convolution_form X hX, hno X hX⟩) hO ⟨τ₀, h_tau0_nonneg, homogeneous_component_id⟩
    exact h_inductive_result (hcov hτ)

end matrix_quadratic_form_bounds
