import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open IsLocalRing HahnSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem coeff_map_commutes_adic_valuation_main_theorems (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem hahn_map_composition (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := rfl

private theorem graded_ring_ext {C₁ C₂ : step_function_structure_matrix_step_filtration_foundations R g} (hg : C₁.cardinality_delta_norm_bounds = C₂.cardinality_delta_norm_bounds) (hc : ∀ j w, C₁.c j w = C₂.c j w) :
    C₁ = C₂ := by
  obtain ⟨S₁, f₁⟩ := C₁
  obtain ⟨S₂, f₂⟩ := C₂
  obtain rfl : S₁ = S₂ := hg
  congr
  funext j
  ext n
  have h := hc j (n + j)
  simpa [step_function_structure_matrix_step_filtration_foundations.c] using h

private theorem single_one_map (ρ : R →+* R') : (single (1 : ℤ) (1 : R)).map ρ = single 1 1 := by
  ext n
  simp only [map_coeff, coeff_single]
  split_ifs <;> simp

private theorem coeff_finset_sum_smul (s : Finset ℕ) (a : ℕ → R) (f : ℕ → R⸨X⸩) (n : ℤ) :
    (∑ l ∈ s, a l • f l).coeff n = ∑ l ∈ s, a l * (f l).coeff n := by
  rw [coeff_sum]
  simp [coeff_smul]

private theorem hahn_series_bounded_below (y : R⸨X⸩) : ∃ N : ℕ, ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun l hl => coeff_eq_zero_of_lt_order (by omega)⟩

private theorem element_in_completion_span (hS : main_structure_prop) {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {y : R⸨X⸩} (hy : y ∈ C.ring)
    {N : ℕ} (hN : ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [((hS.ring_span_char R g C hC).1 y).1 hy]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by show y.coeff (-(l : ℤ)) • C.f l = 0; rw [hN l (not_lt.1 h), zero_smul])

private theorem ring_membership_reflects_injective (hS : main_structure_prop) {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {φ : R →+* R'}
    (hφ : Function.Injective φ) {z : R⸨X⸩} (hz : z.map φ ∈ (C.map φ).ring) : z ∈ C.ring := by
  obtain ⟨N, hN⟩ := hahn_series_bounded_below z
  have h_continuous_bound_3 := ((hS.ring_span_char R g C hC).2.2.2.2.2.1 R' φ).1
  have h_phi_decomposition := element_in_completion_span hS h_continuous_bound_3 hz (N := N) fun l hl => by simp [hN l hl]
  have hw : ∑ l ∈ Finset.range N, z.coeff (-(l : ℤ)) • C.f l ∈ C.ring :=
    Subalgebra.sum_mem _ fun l _ => subalgebra_closed_under_smul_from_base _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  convert hw
  ext n
  apply hφ
  have h := congrArg (fun y : R'⸨X⸩ => y.coeff n) h_phi_decomposition
  simp only [map_coeff, coeff_finset_sum_smul] at h ⊢
  rw [h, map_sum]
  simp [step_function_structure_matrix_step_filtration_foundations.map]

private theorem ring_inequality_preserved_under_map (hS : main_structure_prop) {C₁ C₂ : step_function_structure_matrix_step_filtration_foundations R g} (h₂ : C₂.good_hypotheses) (h : C₁.ring ≤ C₂.ring)
    (ρ : R →+* R') : (C₁.map ρ).ring ≤ (C₂.map ρ).ring :=
  Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    exact ((hS.ring_span_char R g C₂ h₂).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (h (Algebra.subset_adjoin ⟨j, rfl⟩)))

private theorem iso_composition_transitive (hS : main_structure_prop) {C₁ C₂ C₂' C₃ : step_function_structure_matrix_step_filtration_foundations R g} {μ ν κ : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.matroid_isomorphism C₂ μ Φ) (h₂ : C₂'.matroid_isomorphism C₃ ν Ψ) (hr : C₂.ring = C₂'.ring) (hκ : μ * ν = κ) :
    C₁.matroid_isomorphism C₃ κ (Φ.trans Ψ) := by
  refine ⟨hκ ▸ (((hS.jacobian_groupoid_props R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  have hc : ((Φ.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩).comp Φ := rfl
  rw [hc, ← Subalgebra.map_map, h₁.2, hr, h₂.2]

private theorem iso_inverse_symm (hS : main_structure_prop) {C₁ C₂ : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C₁.matroid_isomorphism C₂ μ Φ) : C₂.matroid_isomorphism C₁ μ⁻¹ Φ.symm := by
  refine ⟨(((hS.jacobian_groupoid_props R).2 μ).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  convert Subalgebra.map_id C₁.ring
  ext y
  simp

private theorem equivalence_base_change (hS : main_structure_prop) {C₁ C₂ : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.good_hypotheses) (h₂ : C₂.good_hypotheses) (h : C₁.matroid_isomorphism C₂ μ Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (C₁.map ρ).matroid_isomorphism (C₂.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', diagonalize_cover_result, hy⟩ := (((hS.jacobian_groupoid_props R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.ring_span_char R g C₁ h₁).2.2.2.2.2.1 R' ρ).2.2.2.2 C₂ μ Φ Φ' h₂ h diagonalize_cover_result hy, hy⟩

private theorem coeff_vanishing_at_negative_index (hS : main_structure_prop) {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (he : C.global_zeta_properties) {y : R⸨X⸩}
    (hy : y ∈ C.ring) {i : ℕ} (hi : i ∈ C.cardinality_delta_norm_bounds) (ideal_restriction_norm_bound : ∀ n < -(i : ℤ), y.coeff n = 0) :
    y.coeff (-(i : ℤ)) = 0 := by
  have hN : ∀ l : ℕ, i + 1 ≤ l → y.coeff (-(l : ℤ)) = 0 := fun l hl => ideal_restriction_norm_bound _ (by omega)
  rw [element_in_completion_span hS hC hy hN, coeff_finset_sum_smul]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mem_range] at hl
  rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
  · have h0 := he l ((l : ℤ) - i) (by omega)
    rw [step_function_structure_matrix_step_filtration_foundations.c, show (l : ℤ) - i - l = -(i : ℤ) by ring] at h0
    rw [h0, mul_zero]
  · rw [hC.zero _ hi, HahnSeries.coeff_zero, mul_zero]

private theorem exactness_transfers_between_complexes {k : Type} [Field k] (hS : main_structure_prop) {C₁ C₂ : step_function_structure_matrix_step_filtration_foundations k g} {μ : kˣ}
    {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h₁ : C₁.good_hypotheses) (h₂ : C₂.good_hypotheses) (he : C₁.global_zeta_properties) (hr_intro : C₂.cardinality_delta_norm_bounds = C₁.cardinality_delta_norm_bounds)
    (h : C₁.matroid_isomorphism C₂ μ Φ) : C₂.global_zeta_properties := by
  intro j w hw
  by_contra kernel_nonzero
  have hy0 : C₂.f j ≠ 0 := fun h0 => kernel_nonzero (by rw [step_function_structure_matrix_step_filtration_foundations.c, h0, HahnSeries.coeff_zero])
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (C₂.f j).order = -(i : ℤ) := by
    have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero kernel_nonzero
    exact ⟨(-(C₂.f j).order).toNat, by omega⟩
  have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero kernel_nonzero
  have hlead : (C₂.f j).coeff (-(i : ℤ)) ≠ 0 := hi ▸ (mt coeff_order_eq_zero.1 hy0)
  by_cases hig : i ∈ C₂.cardinality_delta_norm_bounds
  · have hyr : C₂.f j ∈ C₂.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hyr
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hyr
    change Φ z = C₂.f j at hzy
    have norm_nonneg_z : z ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [← hzy, map_zero])
    have hc := h.1 z.order z fun n hn => coeff_eq_zero_of_lt_order hn
    rw [hzy] at hc
    have hne' : (C₂.f j).coeff z.order ≠ 0 := by
      rw [hc.2]
      exact mul_ne_zero (Units.ne_zero _) ((mt coeff_order_eq_zero.1 norm_nonneg_z))
    have hle : (C₂.f j).order ≤ z.order := order_le_of_coeff_ne_zero hne'
    have independent_on_Z : z.order ≤ (C₂.f j).order := by
      by_contra hlt
      exact (mt coeff_order_eq_zero.1 hy0) (hc.1 _ (not_le.1 hlt))
    have hzi : z.order = -(i : ℤ) := by omega
    refine (mt coeff_order_eq_zero.1 norm_nonneg_z) ?_
    rw [hzi]
    exact coeff_vanishing_at_negative_index hS h₁ he hz (hr_intro ▸ hig) fun n hn => coeff_eq_zero_of_lt_order (hzi ▸ hn)
  · have hj : j ∉ C₂.cardinality_delta_norm_bounds := fun h_partition_prop => hy0 (h₂.zero j h_partition_prop)
    have h0 := h₂.valuation_subring_span_decomposition j hj i hig
    simp only [show i ≠ j by omega, ↓reduceIte] at h0
    exact hlead h0

private theorem coefficient_lifting {φ : R →+* R'} (hφ : Function.Injective φ) (y : R'⸨X⸩)
    (h : ∀ n, y.coeff n ∈ φ.range) : ∃ u : R⸨X⸩, u.map φ = y := by
  choose c hc using h
  refine ⟨⟨c, y.isPWO_support.mono fun n hn h0 => hn ?_⟩, ?_⟩
  · apply hφ
    rw [hc, h0, map_zero]
  · ext n
    exact hc n

private theorem fraction_ring_membership_from_compatibility {O K O' L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsLocalRing O'] [Field L]
    (ρ : O →+* O') (hρ : (maximalIdeal O).map ρ ≤ maximalIdeal O') (σ : O' →+* L) (hσ : Function.Injective σ)
    (τ : K →+* L) (hτ : ∀ x, τ (algebraMap O K x) = σ (ρ x)) {x : K} {y : O'} (hxy : τ x = σ y) :
    x ∈ (algebraMap O K).range := by
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, ht⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  by_cases hu : IsUnit t
  · refine ⟨↑hu.unit⁻¹, ?_⟩
    have h1 : x⁻¹ * algebraMap O K ↑hu.unit⁻¹ = 1 := by
      rw [← ht, ← map_mul, IsUnit.mul_val_inv, map_one]
    apply mul_left_cancel₀ (inv_ne_zero hx)
    rw [h1, inv_mul_cancel₀ hx]
  · exfalso
    have h_final_bound_4 : ρ t ∈ maximalIdeal O' := hρ (Ideal.mem_map_of_mem ρ ((mem_maximalIdeal t).2 hu))
    have h1 : σ (ρ t * y) = σ 1 := by
      rw [map_mul, ← hτ, ht, ← hxy, ← map_mul, inv_mul_cancel₀ hx, map_one, map_one]
    exact (mem_maximalIdeal _).1 h_final_bound_4 (IsUnit.of_mul_eq_one _ (hσ h1))

theorem main_result_integral_structure_chain : cond_a_b_g_h_i_k_l := by
  intro hS sl_condition h_remainder_17 hH hE hM O K ι _ _ _ _ _ _ g C C' D μ Φ hg h_j_bound_5 h_proportionality group_action_jet_smoothness h_etale_chart_2 hiso
  classical
  have h_alg_indep_basis := hS.ring_span_char
  have orbit_separation := hS.jacobian_groupoid_props
  set φ := algebraMap O K with phi_def
  have hφ : Function.Injective φ := IsFractionRing.injective O K
  have prod_ne_zero_3 := (h_alg_indep_basis O g D h_etale_chart_2).2.2.2.2.2.1 K φ
  have h_pair_fst := prod_ne_zero_3.1
  obtain ⟨D₀, h_div_bound, h_discriminant_bound_3, h_obtain_result⟩ := hM O K g (D.map φ) hg h_pair_fst
    (fun j hj => ⟨(D.map φ).f j, Algebra.subset_adjoin ⟨j, rfl⟩,
      (h_alg_indep_basis K g _ h_pair_fst).2.1 j hj.1, fun n => ⟨(D.f j).coeff n, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => ⟨(D.f h).coeff n, by rw [one_smul]; rfl⟩⟩)
  have h_first_component_7 := ((h_alg_indep_basis O g D₀ h_div_bound).2.2.2.2.2.1 K φ).1
  obtain ⟨O', _, _, _, _, ρ, h_roots_4, rho_le_bound, -⟩ := (hE O).1
  have h_maps_maximal_ideal : ∀ x, x ∈ maximalIdeal O → ρ x ∈ maximalIdeal O' := fun x hx =>
    rho_le_bound ▸ Ideal.mem_map_of_mem ρ hx
  have maximal_ideal_preimage : ∀ x, ρ x ∈ maximalIdeal O' → x ∈ maximalIdeal O := fun x hx =>
    (mem_maximalIdeal x).2 fun hu => (mem_maximalIdeal _).1 hx (hu.map ρ)
  have dual_basis_prop_2 := (h_alg_indep_basis O g D₀ h_div_bound).2.2.2.2.2.1 O' ρ
  have f_t_bound : IsUnit (small g : O') := by simpa using h_j_bound_5.map ρ
  have h_global_zeta : ((D₀.map ρ).map (residue O')).global_zeta_properties := by
    intro j w hw
    have h0 := h_obtain_result j w hw
    rw [coeff_map_commutes_adic_valuation_main_theorems, residue_eq_zero_iff] at h0 ⊢
    exact h_maps_maximal_ideal _ h0
  obtain ⟨b, E, ⟨⟨-, h_eval_eq_15, h_eval_factorization, Φ₁, hΦ₁, -⟩, h_nonneg_13, den_inverse⟩⟩ := hH O' g (D₀.map ρ) hg f_t_bound dual_basis_prop_2.1 h_global_zeta
  let L := FractionRing O'
  let σ := algebraMap O' L
  have hσ : Function.Injective σ := IsFractionRing.injective O' L
  have sigma_lt_rho : Function.Injective (σ.comp ρ) := hσ.comp h_roots_4
  let τ : K →+* L := IsFractionRing.lift sigma_lt_rho
  have hτ : ∀ x, τ (φ x) = σ (ρ x) := IsFractionRing.lift_algebraMap sigma_lt_rho
  have tau_comp_phi : τ.comp φ = σ.comp ρ := RingHom.ext hτ
  have h_small_g_unit : IsUnit (small g : L) := by simpa using f_t_bound.map σ
  have norm_bound_8 := (h_alg_indep_basis K g C h_proportionality).2.2.2.2.2.1 L τ
  obtain ⟨Φ₂, hΦ₂, -⟩ := equivalence_base_change hS h_proportionality h_pair_fst hiso τ
  have hr₁ : ((D.map φ).map τ).ring = ((D₀.map ρ).map σ).ring := by
    rw [hahn_map_composition D₀ ρ σ, ← tau_comp_phi, ← hahn_map_composition]
    exact le_antisymm (ring_inequality_preserved_under_map hS h_first_component_7 h_discriminant_bound_3.ge τ) (ring_inequality_preserved_under_map hS h_pair_fst h_discriminant_bound_3.le τ)
  obtain ⟨Φ₃, hΦ₃, equiv_base_change⟩ := equivalence_base_change hS dual_basis_prop_2.1 h_eval_eq_15 hΦ₁ σ
  have h_etale_field := (h_alg_indep_basis O' g E h_eval_eq_15).2.2.2.2.2.1 L σ
  obtain ⟨G, h_witness_147, h_group, h_q_2, h_g_prop_3, -, h_eval_split_2, g_le_n, -⟩ :=
    (h_alg_indep_basis L g (E.map σ) h_etale_field.1).2.2.2.2.1 (Units.map (τ : K →* L) μ)⁻¹
  have h_obtained_15 : (C.map τ).matroid_isomorphism G 1 ((Φ₂.trans Φ₃).trans h_witness_147) :=
    iso_composition_transitive hS (iso_composition_transitive hS hΦ₂ hΦ₃ hr₁ (κ := Units.map (τ : K →* L) μ) (by simp)) h_g_prop_3 rfl (by simp)
  have h_sub_equiv_mapped_2 : G.sub_equiv_mapped_inductive := g_le_n (h_etale_field.2.2.1 h_nonneg_13)
  obtain ⟨b', hb', -⟩ := (sl_condition L g (C.map τ) hg h_small_g_unit norm_bound_8.1).2 G _ h_group h_obtained_15 h_sub_equiv_mapped_2.1
  have h_is_unit_det : IsUnit G.derivative_product := by rw [h_eval_split_2, h_etale_field.2.1]; exact den_inverse.map σ
  obtain ⟨a, ha⟩ := group_action_jet_smoothness.2 L τ G.cardinality_delta_norm_bounds b' G ⟨hb', h_sub_equiv_mapped_2, h_is_unit_det⟩
  obtain ⟨b₀, ⟨⟨-, orbit_separation_bound, -, h_smoothness_6, h_jet_smooth, -⟩, -, -⟩⟩ := group_action_jet_smoothness.1 a
  obtain ⟨H, subgroup_exists, aeval_vanishes_4, hHs, h_existence_2, -⟩ := (h_alg_indep_basis K g (C' a) orbit_separation_bound).2.2.2.2.1 μ
  have h_weight_compat : ∀ j w, τ (H.c j w) = σ (E.c j w) := by
    intro j w
    have hμ : τ ((μ ^ w : Kˣ) : K) = ((Units.map (τ : K →* L) μ ^ w : Lˣ) : L) := by
      rw [← map_zpow]; rfl
    rw [hHs.2 j w, map_mul, ← coeff_map_commutes_adic_valuation_main_theorems, ← ha, h_q_2.2 j w, coeff_map_commutes_adic_valuation_main_theorems, hμ, ← mul_assoc, ← Units.val_mul,
      ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one, one_mul]
  obtain ⟨D', h_scaling_3, h_divisor_property, -⟩ := (h_alg_indep_basis K g H aeval_vanishes_4).2.2.2.2.2.2 O φ hφ fun j w =>
    fraction_ring_membership_from_compatibility ρ rho_le_bound.le σ hσ τ hτ (h_weight_compat j w)
  have rho_c_eq : ∀ j w, ρ (D'.c j w) = E.c j w := by
    intro j w
    apply hσ
    rw [← hτ, ← coeff_map_commutes_adic_valuation_main_theorems D' φ, h_divisor_property, h_weight_compat]
  have map_rho_eq_e : D'.map ρ = E := by
    refine graded_ring_ext ?_ fun j w => rho_c_eq j w
    change (D'.map φ).cardinality_delta_norm_bounds = (E.map σ).cardinality_delta_norm_bounds
    rw [h_divisor_property, hHs.1]
    change ((C' a).map τ).cardinality_delta_norm_bounds = _
    rw [← ha, h_q_2.1]
  obtain ⟨base_change_eq_2, h_equiv_base_change, -⟩ := equivalence_base_change hS dual_basis_prop_2.1 h_eval_eq_15 hΦ₁ (residue O')
  have desc_factor : (E.map (residue O')).global_zeta_properties :=
    exactness_transfers_between_complexes hS ((h_alg_indep_basis O' g _ dual_basis_prop_2.1).2.2.2.2.2.1 _ (residue O')).1
      ((h_alg_indep_basis O' g E h_eval_eq_15).2.2.2.2.2.1 _ (residue O')).1 h_global_zeta h_eval_factorization h_equiv_base_change
  have decomposition_result : (D'.map (residue O)).global_zeta_properties := by
    intro j w hw
    have h0 := desc_factor j w hw
    rw [coeff_map_commutes_adic_valuation_main_theorems, residue_eq_zero_iff, ← rho_c_eq] at h0
    rw [coeff_map_commutes_adic_valuation_main_theorems, residue_eq_zero_iff]
    exact maximal_ideal_preimage _ h0
  have h_derivation_ext_2 := (h_alg_indep_basis O g D' h_scaling_3).2.2.2.2.2.1 K φ
  set equiv_composition := (Φ.symm.trans h_smoothness_6).trans subgroup_exists with equiv_composition_2
  have matroid_iso_3 : (D.map φ).matroid_isomorphism (D'.map φ) 1 equiv_composition := by
    rw [h_divisor_property]
    exact iso_composition_transitive hS (iso_composition_transitive hS (iso_inverse_symm hS hiso) h_jet_smooth rfl (κ := μ⁻¹) (by simp)) h_existence_2 rfl (by simp)
  obtain ⟨h_equiv_base_change_2, trans_sigma_image, h_base_change_3⟩ := equivalence_base_change hS h_pair_fst h_derivation_ext_2.1 matroid_iso_3 τ
  have h_map_eq_13 : (D'.map φ).map τ = E.map σ := by
    rw [hahn_map_composition, tau_comp_phi, ← hahn_map_composition, map_rho_eq_e]
  have h_matroid_iso_3 : ((D.map φ).map τ).matroid_isomorphism ((D'.map φ).map τ) 1 h_equiv_base_change_2 := by simpa using trans_sigma_image
  have matroid_iso : ((D.map φ).map τ).matroid_isomorphism ((D'.map φ).map τ) 1 Φ₃ := by
    rw [h_map_eq_13]
    exact ⟨by simpa using hΦ₃.1, by rw [hr₁]; exact hΦ₃.2⟩
  have good_hyp : ((D.map φ).map τ).good_hypotheses := ((h_alg_indep_basis K g _ h_pair_fst).2.2.2.2.2.1 L τ).1
  have witt_map_eq : h_equiv_base_change_2 = Φ₃ := (h_remainder_17 L g _ 1 good_hyp).1 _ h_equiv_base_change_2 Φ₃ hg h_small_g_unit.ne_zero h_matroid_iso_3 matroid_iso
  have hu : ∀ n, (equiv_composition (single 1 1)).coeff n ∈ φ.range := by
    intro n
    refine fraction_ring_membership_from_compatibility ρ rho_le_bound.le σ hσ τ hτ (y := (Φ₁ (single 1 1)).coeff n) ?_
    have h1 := congrArg (fun y => y.coeff n) (h_base_change_3 (single 1 1))
    have h2 := congrArg (fun y => y.coeff n) (equiv_base_change (single 1 1))
    simp only [single_one_map, map_coeff] at h1 h2
    rw [← h1, ← h2, witt_map_eq]
  obtain ⟨u, hu'⟩ := coefficient_lifting hφ _ hu
  have h_split_surjective := matroid_iso_3.1 1 (single 1 1) fun m hm => coeff_single_of_ne hm.ne
  have hcoeff : ∀ n, φ (u.coeff n) = (equiv_composition (single 1 1)).coeff n := fun n => by
    rw [← hu']; rfl
  have hu1 : u.coeff 1 = ((1 : Oˣ) : O) := hφ (by rw [hcoeff, h_split_surjective.2]; simp)
  have hu0 : ∀ n < 1, u.coeff n = 0 := fun n hn => hφ (by rw [hcoeff, h_split_surjective.1 n hn, map_zero])
  obtain ⟨Ψ, ⟨hΨ, cont_diff_eventually⟩, -⟩ := hS.unique_aut_unit_jacobian O 1 u hu1 hu0
  obtain ⟨h_psi_analytic, h_witness_137, h_triple_exists⟩ := (((orbit_separation O).2 1).2 Ψ hΨ).2.2.1 K φ
  have h_eq_17 : h_psi_analytic = equiv_composition := by
    have hex := hS.unique_aut_unit_jacobian K 1 (equiv_composition (single 1 1)) (by rw [h_split_surjective.2]; simp) h_split_surjective.1
    refine hex.unique ⟨by simpa using h_witness_137, ?_⟩ ⟨matroid_iso_3.1, rfl⟩
    rw [← single_one_map φ, h_triple_exists, cont_diff_eventually, hu', single_one_map]
  have h_map_psi : ∀ y, (Ψ y).map φ = equiv_composition (y.map φ) := fun y => by rw [← h_triple_exists, h_eq_17]
  refine ⟨a, D', Ψ, h_scaling_3, h_divisor_property ▸ hHs, ⟨hΨ, le_antisymm ?_ ?_⟩, decomposition_result⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply ring_membership_reflects_injective hS h_scaling_3 hφ
    change (Ψ z).map φ ∈ _
    rw [h_map_psi, ← matroid_iso_3.2]
    exact Subalgebra.mem_map.2 ⟨_, prod_ne_zero_3.2.2.2.1 z hz, rfl⟩
  · intro y hy
    have hmem : Ψ.symm y ∈ D.ring := by
      apply ring_membership_reflects_injective hS h_etale_chart_2 hφ
      have hy' : y.map φ ∈ (D'.map φ).ring := h_derivation_ext_2.2.2.2.1 y hy
      rw [← matroid_iso_3.2] at hy'
      obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy'
      have hz' : (Ψ.symm y).map φ = z := by
        apply equiv_composition.injective
        rw [← h_map_psi, AlgEquiv.apply_symm_apply]
        exact hzy.symm
      rw [hz']
      exact hz
    exact Subalgebra.mem_map.2 ⟨_, hmem, Ψ.apply_symm_apply y⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
