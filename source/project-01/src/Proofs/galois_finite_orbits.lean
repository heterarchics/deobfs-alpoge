module
public import Proofs.graded_finite_sum_closure
public import Proofs.residue_integral_transform

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private def powers_finset_gaussian_theta_transformations (M : ℕ) : Finset ℂ := (Finset.range (8 * M ^ 2 + 1)).image (root_of_unity_exponential M ^ ·)

private theorem power_in_powers_finset (M n : ℕ) : root_of_unity_exponential M ^ n ∈ powers_finset_gaussian_theta_transformations M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine Finset.mem_image.2 ⟨0, by simp, ?_⟩
    simp [root_of_unity_exponential]
  · have hN : 8 * M ^ 2 ≠ 0 := by positivity
    have hζ : IsPrimitiveRoot (root_of_unity_exponential M) (8 * M ^ 2) := by
      have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
      rw [root_of_unity_exponential]
      convert h using 3
      push_cast
      ring
    refine Finset.mem_image.2 ⟨n % (8 * M ^ 2), Finset.mem_range.2 ?_, ?_⟩
    · have := Nat.mod_lt n (Nat.pos_of_ne_zero hN)
      omega
    · conv_rhs => rw [← Nat.mod_add_div n (8 * M ^ 2), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem scalar_power_preserves_module {M : ℕ} (n : ℕ) {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ generated_subalgebra_closure g M) :
    root_of_unity_exponential M ^ n • F ∈ generated_subalgebra_closure g M := by
  rw [Algebra.smul_def, map_pow]
  exact mul_mem (pow_mem (constant_in_lattice M) n) hF

private theorem finite_span_reduction {M : ℕ} {F : localized_ring_gaussian_theta_transformations g} (T : Finset (localized_ring_gaussian_theta_transformations g))
    (hT : ∀ G ∈ T, G ∈ generated_subalgebra_closure g M)
    (h : ∀ Γ : automorphism_data_structure g M, ∃ G ∈ T, ∃ n : ℕ, F = root_of_unity_exponential M ^ n • Γ.comap_alg_hom G) :
    ∃ S : Finset (localized_ring_gaussian_theta_transformations g), (∀ G ∈ S, G ∈ generated_subalgebra_closure g M) ∧
      ∀ Γ : automorphism_data_structure g M, ∃ G ∈ S, Γ.comap_alg_hom G = F := by
  classical
  refine ⟨(powers_finset_gaussian_theta_transformations M ×ˢ T).image fun p => p.1 • p.2, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨c, H⟩, hp, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨hc, hH⟩ := Finset.mem_product.1 hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    exact scalar_power_preserves_module k (hT H hH)
  · obtain ⟨G, hG, n, rfl⟩ := h Γ
    refine ⟨root_of_unity_exponential M ^ n • G, Finset.mem_image.2 ⟨(root_of_unity_exponential M ^ n, G), ?_, rfl⟩, map_smul _ _ _⟩
    exact Finset.mem_product.2 ⟨power_in_powers_finset M n, hG⟩

private theorem det_smul_finset_prod (c : extended_domain_as_option g → ℂ) (F : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g) :
    residue_integral_transform (fun s => c s • F s) = (∏ s, c s) • residue_integral_transform F := by
  have h : smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (fun s => c s • F s) =
      algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (∏ s, c s) * smooth_function_subalgebra_ring_localization_derivation.det_ratio_def F := by
    unfold smooth_function_subalgebra_ring_localization_derivation.det_ratio_def
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold residue_integral_transform
  rw [h]
  simp only [Algebra.smul_def]
  ring

private theorem galois_descendant_of_op_closed {M : ℕ} {F G : localized_ring_gaussian_theta_transformations g} (op : localized_ring_gaussian_theta_transformations g → localized_ring_gaussian_theta_transformations g → localized_ring_gaussian_theta_transformations g)
    (base_result_concludes_main_package : ∀ A B, A ∈ generated_subalgebra_closure g M → B ∈ generated_subalgebra_closure g M → op A B ∈ generated_subalgebra_closure g M)
    (hΓ : ∀ (Γ : automorphism_data_structure g M) A B, Γ.comap_alg_hom (op A B) = op (Γ.comap_alg_hom A) (Γ.comap_alg_hom B))
    (hF : ∃ S : Finset (localized_ring_gaussian_theta_transformations g), (∀ G ∈ S, G ∈ generated_subalgebra_closure g M) ∧
      ∀ Γ : automorphism_data_structure g M, ∃ G ∈ S, Γ.comap_alg_hom G = F)
    (hG : ∃ S : Finset (localized_ring_gaussian_theta_transformations g), (∀ H ∈ S, H ∈ generated_subalgebra_closure g M) ∧
      ∀ Γ : automorphism_data_structure g M, ∃ H ∈ S, Γ.comap_alg_hom H = G) :
    ∃ S : Finset (localized_ring_gaussian_theta_transformations g), (∀ H ∈ S, H ∈ generated_subalgebra_closure g M) ∧
      ∀ Γ : automorphism_data_structure g M, ∃ H ∈ S, Γ.comap_alg_hom H = op F G := by
  classical
  obtain ⟨derivation_frame_existence, h_finite_dim_field, hF⟩ := hF
  obtain ⟨ideal_saturation_main_theorems, h_s_upper_bound, hG⟩ := hG
  refine ⟨(derivation_frame_existence ×ˢ ideal_saturation_main_theorems).image fun p => op p.1 p.2, fun H hH => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨A, B⟩, hp, rfl⟩ := Finset.mem_image.1 hH
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 hp
    exact base_result_concludes_main_package A B (h_finite_dim_field A hA) (h_s_upper_bound B hB)
  · obtain ⟨A, hA, hAF⟩ := hF Γ
    obtain ⟨B, hB, h_bound_ge⟩ := hG Γ
    refine ⟨op A B, Finset.mem_image.2 ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩, rfl⟩, ?_⟩
    rw [hΓ, hAF, h_bound_ge]
theorem galois_finite_orbit_existence {M : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ generated_subalgebra_closure g M) :
    ∃ S : Finset (localized_ring_gaussian_theta_transformations g), (∀ G ∈ S, G ∈ generated_subalgebra_closure g M) ∧
      ∀ Γ : automorphism_data_structure g M, ∃ G ∈ S, Γ.comap_alg_hom G = F := by
  classical
  refine closure_under_algebraic_operations (p := fun F => ∃ S : Finset (localized_ring_gaussian_theta_transformations g), (∀ G ∈ S, G ∈ generated_subalgebra_closure g M) ∧
      ∀ Γ : automorphism_data_structure g M, ∃ G ∈ S, Γ.comap_alg_hom G = F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · refine ⟨{algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M)}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _,
      Γ.comap_alg_hom.commutes _⟩⟩
    rw [Finset.mem_singleton.1 hG]
    exact constant_in_lattice M
  · intro q
    refine ⟨{algebraMap ℚ (localized_ring_gaussian_theta_transformations g) q}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hG]
      exact Subalgebra.algebraMap_mem _ q
    · exact RingHom.congr_fun (RingHom.ext_rat (Γ.comap_alg_hom.toRingHom.comp (algebraMap ℚ (localized_ring_gaussian_theta_transformations g)))
        (algebraMap ℚ (localized_ring_gaussian_theta_transformations g))) q
  · intro c
    refine finite_span_reduction (Finset.univ.image (theta_series_with_characteristic M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hG
      exact eisenstein_series_in_lattice M b
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm c)), _, Γ.eisenstein_series_perm_formula c⟩
  · intro E
    refine finite_span_reduction (Finset.univ.image (frame_determinant_element M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hG
      exact multi_eisenstein_in_lattice M E'
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm ∘ E)), _, Γ.multi_eisenstein_perm_formula E⟩
  · intro F G hF hG uniformizer_prop h_left_inverse
    exact galois_descendant_of_op_closed (· + ·) (fun _ _ => add_mem) (fun Γ => map_add Γ.comap_alg_hom) uniformizer_prop h_left_inverse
  · intro F G hF hG uniformizer_prop h_left_inverse
    exact galois_descendant_of_op_closed (· * ·) (fun _ _ => mul_mem) (fun Γ => map_mul Γ.comap_alg_hom) uniformizer_prop h_left_inverse
  · intro F hF uniformizer_prop f i
    obtain ⟨derivation_frame_existence, h_finite_dim_field, formally_smooth_6⟩ := uniformizer_prop
    refine finite_span_reduction ((Finset.univ ×ˢ derivation_frame_existence).image fun p : Frame g M × localized_ring_gaussian_theta_transformations g =>
      residue_integral_transform (Function.update (fun s => theta_series_with_characteristic M (p.1 s)) i p.2)) ?_ fun Γ => ?_
    · intro H hH
      obtain ⟨⟨f', G⟩, hp, rfl⟩ := Finset.mem_image.1 hH
      exact update_preserves_lattice (h_finite_dim_field G (Finset.mem_product.1 hp).2) f' i
    · obtain ⟨G, hG, h_option_equiv_eq⟩ := formally_smooth_6 Γ
      refine ⟨_, Finset.mem_image.2 ⟨(Γ.perm ∘ f, G), Finset.mem_product.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩,
        ∑ s, Function.update (fun s => Γ.exponent (f s)) i 0 s + Γ.n_degree, ?_⟩
      have height_bound_bilinear : Function.update (fun s => theta_series_with_characteristic M (f s)) i F = fun s =>
          root_of_unity_exponential M ^ Function.update (fun s => Γ.exponent (f s)) i 0 s •
            Γ.comap_alg_hom (Function.update (fun s => theta_series_with_characteristic M ((Γ.perm ∘ f) s)) i G s) := by
        funext s
        by_cases hs : s = i
        · subst hs
          simp [h_option_equiv_eq]
        · simp only [Function.update_of_ne hs, Function.comp_apply]
          exact Γ.eisenstein_series_perm_formula (f s)
      rw [height_bound_bilinear, det_smul_finset_prod, Γ.residue_slash_commute, smul_smul, Finset.prod_pow_eq_pow_sum,
        ← pow_add]

end bounded_height_framework_2.gaussian_theta_transformations
