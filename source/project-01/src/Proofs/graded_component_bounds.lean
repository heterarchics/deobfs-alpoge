module
public import Proofs.vanishing_growth_bound
public import Proofs.gamma_root_of_unity_action
public import Proofs.galois_finite_orbits
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private theorem top_graded_component_admissible {M d : ℕ} (hM : 0 < M) {G : localized_ring_gaussian_theta_transformations g} (hG : G ∈ span_of_bounded_degree_elements g M d) :
    admissible_series_representability ⊤ M G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact (member_of_family_satisfies_property hM (subalgebra_contains_target g M hF.1)).mono le_top
  | zero => simpa using admissible_algebra_map (g := g) (L := ⊤) M (Subfield.zero_mem _)
  | add F G _ _ hF hG => exact hF.add hG
  | smul a F _ hF => exact hF.smul (Subfield.mem_top a)

private theorem graded_map_well_defined {M d : ℕ} (hM : 0 < M) {Γ Γ' : automorphism_data_structure g M}
    (h : Γ.gamma_to_reduced_data = Γ'.gamma_to_reduced_data) {G : localized_ring_gaussian_theta_transformations g} (hG : G ∈ span_of_bounded_degree_elements g M d) : Γ.comap_alg_hom G = Γ'.comap_alg_hom G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact automorphism_data_structure.gamma_action_agrees_on_module hM h hF.1
  | zero => rw [map_zero, map_zero]
  | add F G _ _ hF hG => rw [map_add, map_add, hF, hG]
  | smul a F _ hF => rw [map_smul, map_smul, hF]

private theorem graded_inverse_linear_map_exists {M d : ℕ} (Γ : automorphism_data_structure g M) :
    ∃ L : span_of_bounded_degree_elements g M d →ₗ[ℂ] span_of_bounded_degree_elements g M d,
      ∀ G F : span_of_bounded_degree_elements g M d, Γ.comap_alg_hom (G : localized_ring_gaussian_theta_transformations g) = F → L F = G := by
  set P : span_of_bounded_degree_elements g M d →ₗ[ℂ] localized_ring_gaussian_theta_transformations g := Γ.comap_alg_hom.toLinearMap ∘ₗ (span_of_bounded_degree_elements g M d).subtype
  have hP : Function.Injective P := Γ.action_injective.comp Subtype.val_injective
  let p : Submodule ℂ (span_of_bounded_degree_elements g M d) := (LinearMap.range P).comap (span_of_bounded_degree_elements g M d).subtype
  let f : p →ₗ[ℂ] span_of_bounded_degree_elements g M d := (LinearEquiv.ofInjective P hP).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range P) ((span_of_bounded_degree_elements g M d).subtype ∘ₗ p.subtype)
      fun x => Submodule.mem_comap.1 x.2
  obtain ⟨L, hL⟩ := LinearMap.exists_extend f
  refine ⟨L, fun G F h_option_equiv_eq => ?_⟩
  have hF : F ∈ p := ⟨G, h_option_equiv_eq⟩
  have h := LinearMap.congr_fun hL ⟨F, hF⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [LinearMap.codRestrict_apply, LinearEquiv.ofInjective_apply]
  simp [P, h_option_equiv_eq]

private theorem weight_function_bounded_by_norm {m : upper_triangle_indices g → ℤ} (hm : subadditivity_condition_gaussian_theta_transformations m)
    (p : upper_triangle_indices g) : |m p| ≤ diagonal_sum_gaussian_theta_transformations_3 m := by
  have hdiag : ∀ j, 0 ≤ m (diagonal_index_gaussian_theta_transformations j) := fun j => by
    have h := hm (diagonal_index_gaussian_theta_transformations j)
    change 2 * |m (diagonal_index_gaussian_theta_transformations j)| ≤ m (diagonal_index_gaussian_theta_transformations j) + m (diagonal_index_gaussian_theta_transformations j) at h
    linarith [abs_nonneg (m (diagonal_index_gaussian_theta_transformations j)), le_abs_self (m (diagonal_index_gaussian_theta_transformations j))]
  have hle : ∀ j, m (diagonal_index_gaussian_theta_transformations j) ≤ diagonal_sum_gaussian_theta_transformations_3 m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagonal_index_gaussian_theta_transformations k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

theorem graded_dimension_polynomial_bound {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (span_of_bounded_degree_elements g M d) ∧
      Module.finrank ℂ (span_of_bounded_degree_elements g M d) ≤ C * (d + 1) ^ Fintype.card (upper_triangle_indices g) := by
  classical
  have omega1_relation : 0 < M := hL.to_nat_primrec
  obtain ⟨C, hC⟩ := exists_constant_for_vanishing hL
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  let K := Equiv.Perm (derivation_rank_kernel_structure g M) × (derivation_rank_kernel_structure g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) ×
    ZMod (8 * M ^ 2)
  set N : ℕ := ⌈C⌉₊
  set n := Fintype.card (upper_triangle_indices g) with hn
  refine ⟨Fintype.card K * (2 * N + 1) ^ n, fun d => ?_⟩
  set T : ℕ := N * (d + 1) with hT
  have h_jacobian_comp : ∀ k : K, ∃ L : span_of_bounded_degree_elements g M d →ₗ[ℂ] span_of_bounded_degree_elements g M d, ∀ Γ : automorphism_data_structure g M, Γ.gamma_to_reduced_data = k →
      ∀ G F : span_of_bounded_degree_elements g M d, Γ.comap_alg_hom (G : localized_ring_gaussian_theta_transformations g) = F → L F = G := by
    intro k
    by_cases hk : ∃ Γ : automorphism_data_structure g M, Γ.gamma_to_reduced_data = k
    · obtain ⟨h_decomp_17, h_snd_2⟩ := hk
      obtain ⟨L, hL⟩ := graded_inverse_linear_map_exists (d := d) h_decomp_17
      refine ⟨L, fun Γ hΓ G F h_option_equiv_eq => hL G F ?_⟩
      rw [graded_map_well_defined omega1_relation (h_snd_2.trans hΓ.symm) G.2, h_option_equiv_eq]
    · exact ⟨0, fun Γ hΓ => absurd ⟨Γ, hΓ⟩ hk⟩
  choose L h_jacobian_comp using h_jacobian_comp
  let ι := K × (upper_triangle_indices g → Set.Icc (-(T : ℤ)) T)
  let Φ : span_of_bounded_degree_elements g M d →ₗ[ℂ] ι → ℂ := LinearMap.pi fun i =>
    fourier_transform_linear_map M d (fun p => (i.2 p : ℤ)) ∘ₗ (span_of_bounded_degree_elements g M d).subtype ∘ₗ L i.1
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun F hF => Subtype.ext ?_
    refine hC d F.1 F.2 fun Γ G hG h_option_equiv_eq m hm => ?_
    by_cases hadm : subadditivity_condition_gaussian_theta_transformations m
    · have pred_trace : diagonal_sum_gaussian_theta_transformations_3 m ≤ (T : ℤ) := by
        have h1 : (diagonal_sum_gaussian_theta_transformations_3 m : ℝ) ≤ (T : ℝ) := by
          refine hm.trans ?_
          rw [hT, Nat.cast_mul]
          push_cast
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
        exact_mod_cast h1
      have height_product_bound_height_invariance_and_dependence : ∀ p, m p ∈ Set.Icc (-(T : ℤ)) T := fun p =>
        abs_le.1 ((weight_function_bounded_by_norm hadm p).trans pred_trace)
      have gamma_reduced_eq : L Γ.gamma_to_reduced_data F = ⟨G, hG⟩ := h_jacobian_comp _ Γ rfl ⟨G, hG⟩ F h_option_equiv_eq
      have h0 := congr_fun hF (Γ.gamma_to_reduced_data, fun p => ⟨m p, height_product_bound_height_invariance_and_dependence p⟩)
      simpa [Φ, gamma_reduced_eq] using h0
    · exact (top_graded_component_admissible omega1_relation hG).fourier_coefficient_vanishes_for_non_admissible omega1_relation d hadm
  have : FiniteDimensional ℂ (span_of_bounded_degree_elements g M d) := Module.Finite.of_injective Φ hΦ
  refine ⟨this, ?_⟩
  have h_card_icc : Fintype.card (Set.Icc (-(T : ℤ)) T) = 2 * T + 1 := by
    have h1 := Int.card_fintype_Icc_of_le (a := -(T : ℤ)) (b := T) (by omega)
    omega
  have hcard : Fintype.card ι = Fintype.card K * (2 * T + 1) ^ n := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, h_card_icc, hn]
  have hbound : 2 * T + 1 ≤ (2 * N + 1) * (d + 1) := by
    rw [hT]
    nlinarith
  calc Module.finrank ℂ (span_of_bounded_degree_elements g M d) ≤ Module.finrank ℂ (ι → ℂ) := LinearMap.finrank_le_finrank_of_injective hΦ
    _ = Fintype.card K * (2 * T + 1) ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcard]
    _ ≤ Fintype.card K * ((2 * N + 1) * (d + 1)) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound n)
    _ = Fintype.card K * (2 * N + 1) ^ n * (d + 1) ^ n := by rw [mul_pow, mul_assoc]

theorem graded_dimension_bound_divisibility (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (span_of_bounded_degree_elements g M d) ∧
      Module.finrank ℂ (span_of_bounded_degree_elements g M d) ≤ C * (d + 1) ^ Fintype.card (upper_triangle_indices g) := by
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM omega1_relation h4 => graded_dimension_polynomial_bound (h_continuous_bound M hM omega1_relation h4)⟩

end bounded_height_framework_2.gaussian_theta_transformations
