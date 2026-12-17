import Proofs.base_change_admissible

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
open adelic_structure

private theorem valuation_le_one_on_span {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} (j : A →+* A') (v : FinitePlace L) (O' : Subring L)
    (h_comap_bound : ∀ a, a ∈ O' ↔ v a ≤ 1) (φ : A' →ₐ[L] L) (B : Set A) (hB : ∀ f ∈ B, v (φ (j f)) ≤ 1) {f : A'}
    (hf : f ∈ Submodule.span O' (j '' B)) : v (φ f) ≤ 1 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact hB b hb
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (FinitePlace.add_le v _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [Subring.smul_def, map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul ((h_comap_bound a).1 a.2) hx (by positivity) zero_le_one

theorem long_chain_implication_thm : long_chain_to_bounded_coefficient_condition := by
  intro tensor_add_subgroup_closure derivative_of_minimal_polynomial extension def_X model finrank_quotient_I_eq_a splitting union_translated_tiles quotient_formally_unramified_five_adic_dvr_construction affine_ratio_map g n r ε B hg hε0 epsilon_minus_one_mem hB hM F _ _ hF A I S hA hI delta_bound_hypothesis hn h_main_bound_4
  subst hn
  have := finrank_quotient_I_eq_a F g A I hA hI
  obtain ⟨L, _, _, _, χ, h_extra_78, total_coeff_degree, hinj, h_homogeneous_in_set, hσ⟩ := splitting F A I delta_bound_hypothesis inferInstance
  have := h_extra_78
  obtain ⟨⟨A', j, hj⟩, group_morphism_eq_of_hom_eq⟩ := extension F L A
  have hlift := (group_morphism_eq_of_hom_eq A' j hj).2 L
  have hχ' : ∀ i, ∃ φ : A' →ₐ[L] L, ∀ f, φ (j f) = χ i f := fun i =>
    hlift (χ i : A →+* L) fun c => by simp
  choose χ' hχ' using hχ'
  have hA' : smooth_subalgebra_with_pole_count g A' := def_X F L g A A' j hj hA
  have coeff_zero_injective : Function.Injective χ' := fun a b hab =>
    hinj (AlgHom.ext fun f => by rw [← hχ' a f, ← hχ' b f, hab])
  obtain ⟨h_covering_5, hfin, pos_log_bound⟩ := tensor_add_subgroup_closure.2.2.1 F L
  set S' := (hfin (S : Set (FinitePlace F)) S.finite_toSet).toFinset with hS'
  have h_gen_set_eq : (S' : Set (FinitePlace L)) = gen_set_at_j L (S : Set (FinitePlace F)) := by simp [S']
  have hbelow : ∀ v : FinitePlace L, ∃ w : FinitePlace F, v ∈ gen_set_at_j L {w} := by
    intro v
    have frame_derivative_formula : v ∈ gen_set_at_j L (Set.univ : Set (FinitePlace F)) := h_covering_5 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := frame_derivative_formula
    exact ⟨w, w, rfl, hw⟩
  have gen_set_property : ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ gen_set_at_j L {w} → ∀ (ι : A →ₐ[F] F⸨X⸩) (μ : F)
      (O : Subring F) (B₀ : Subalgebra O A), (∀ a, a ∈ O ↔ w a ≤ 1) → Submodule.span F (B₀ : Set A) = ⊤ →
      Module.Finite O (B₀ ⧸ I.comap B₀.val) → Algebra.FormallyUnramified O (B₀ ⧸ I.comap B₀.val) →
        is_separated_by_valuation χ B₀ v := by
    intro w v frame_derivative_formula ι μ O B₀ hO h_deformation hfinite hunr
    refine union_translated_tiles F L A _ I χ v O B₀ (fun a ha => ?_) h_deformation hfinite hunr hinj h_homogeneous_in_set
    exact ((pos_log_bound w v frame_derivative_formula a).1).2 ((hO a).1 ha)
  have h_map_degree : ∀ v ∉ S', good_reduction_property g χ' v.1 := by
    intro v frame_derivative_formula
    obtain ⟨w, hw⟩ := hbelow v
    have w_in_s : w ∉ S := fun w_in_s => frame_derivative_formula (by
      rw [← Finset.mem_coe, h_gen_set_eq]
      obtain ⟨w', hw', hww'⟩ := hw
      exact ⟨w, w_in_s, (Set.mem_singleton_iff.1 hw') ▸ hww'⟩)
    obtain ⟨ι, μ, O, B₀, hdisc, hO, hB₀, h_deformation, hsmooth, hfinite, hunr⟩ := h_main_bound_4 w w_in_s
    obtain ⟨ι', O', B', ⟨ball_weighted_finsupp, h_comap_bound, hB', h_b_prime, h_bound_43⟩, h_left_kernel_10⟩ :=
      model F L g A A' j w v ι μ O B₀ hg hj hA hw ⟨hdisc, hO, hB₀, h_deformation, hsmooth⟩
    have hst := gen_set_property w v hw ι μ O B₀ hO h_deformation hfinite hunr
    refine ⟨ι', algebraMap F L μ, O', B', ball_weighted_finsupp, h_comap_bound, hB', h_b_prime, h_bound_43, fun i => ⟨fun f hf => ?_, ?_⟩⟩
    · have hf' : f ∈ Submodule.span O' (j '' (B₀ : Set A)) := by
        rw [← SetLike.mem_coe, ← h_left_kernel_10]; exact hf
      exact valuation_le_one_on_span j v O' h_comap_bound (χ' i) B₀
        (fun b hb => by rw [hχ' i b]; exact (hst i).1 b hb) hf'
    · intro k hk
      obtain ⟨b, hb, hb1⟩ := (hst i).2 k hk
      refine ⟨j b, ?_, ?_⟩
      · rw [← SetLike.mem_coe, h_left_kernel_10]
        exact Submodule.subset_span ⟨b, hb, rfl⟩
      · change v (χ' i (j b) - χ' k (j b)) = 1
        rw [hχ' i b, hχ' k b]; exact hb1
  have h_aux_3 : finrank ℚ F * finrank F L = finrank ℚ L := Module.finrank_mul_finrank ℚ F L
  have h_pow_pos_4 : 0 < finrank F L := by
    rcases Nat.eq_zero_or_pos (finrank F L) with h | h
    · have := (finrank_pos : 0 < finrank ℚ L); rw [← h_aux_3, h, mul_zero] at this; omega
    · exact h
  have hLr : finrank ℚ L ≤ r * (finrank F (A ⧸ I)).factorial := by
    rw [← h_aux_3]; exact Nat.mul_le_mul hF total_coeff_degree
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_measure_bound_6, hsum⟩ := hM L hLr A' χ' S' hA' coeff_zero_injective h_map_degree
  have h_unramified_in : ∀ w ∉ (S : Set (FinitePlace F)), Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨ι, μ₀, O, B₀, -, hO, -, h_deformation, -, hfinite, hunr⟩ := h_main_bound_4 w hw
    exact quotient_formally_unramified_five_adic_dvr_construction F L A _ χ B₀ w hσ fun v frame_derivative_formula => gen_set_property w v frame_derivative_formula ι μ₀ O B₀ hO h_deformation hfinite hunr
  have frame_condition := derivative_of_minimal_polynomial F L S S.finite_toSet h_unramified_in
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let alg_hom_comp : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E := fun i => (IsScalarTower.toAlgHom F L E).comp (χ i)
  have chi_etale : ∀ i f, alg_hom_comp i f = algebraMap L E (χ' i (j f)) := fun i f => by
    simp [alg_hom_comp, hχ' i f]
  refine ⟨E, inferInstance, inferInstance, inferInstance, alg_hom_comp, μ, ν, ?_, ?_, ?_, ?_, h_measure_bound_6, ?_⟩
  · intro a b hab
    exact hinj (AlgHom.ext fun f => (algebraMap L E).injective (congrArg (fun φ => φ f) hab))
  · intro i f hf
    simp [alg_hom_comp, h_homogeneous_in_set i f hf]
  · intro v
    obtain ⟨ι', hι'⟩ := hμ v
    exact affine_ratio_map F L E g _ A A' j alg_hom_comp χ' v.1 ι' (μ v) hj chi_etale hι'
  · intro v
    obtain ⟨ι', hι'⟩ := hν v
    exact affine_ratio_map F L E g _ A A' j alg_hom_comp χ' v.1 ι' (ν v) hj chi_etale hι'
  ·
    refine hsum.trans ?_
    rw [← Module.finrank_mul_finrank F L E, Nat.cast_mul, mul_comm (finrank F L : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [h_gen_set_eq]
    set d := finrank F L with hd
    set m := (finrank F (A ⧸ I)).factorial
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h_pow_pos_4
    have hdm : (d : ℝ) ≤ m := by exact_mod_cast total_coeff_degree
    have nonvanishing_log_representation : Real.log d ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h_log_nonneg_18 : 0 ≤ Real.log d := Real.log_nonneg hdR
    have lattice_eq_2 : (finrank ℚ L : ℝ) ≤ r * d := by
      rw [← h_aux_3]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (Nat.cast_nonneg _)
    have h1 : (finrank ℚ L : ℝ) * Real.log d ≤ r * d * m :=
      (mul_le_mul lattice_eq_2 nonvanishing_log_representation h_log_nonneg_18 (by positivity)).trans (by rw [mul_assoc])
    have h2 := mul_le_mul_of_nonneg_left frame_condition (by linarith : (0 : ℝ) ≤ 1 + ε)
    have h3 : (1 + ε) * ((finrank ℚ L : ℝ) * Real.log d) ≤ 2 * (r * d * m) :=
      mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
    have h4 : B ≤ d * B := le_mul_of_one_le_left hB hdR
    nlinarith [h2, h3, h4]

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
