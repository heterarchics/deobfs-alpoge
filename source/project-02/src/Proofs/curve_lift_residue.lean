import Proofs.hahn_series_residue_lift

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.complement_basis_lift_construction

open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.hahn_series_map_lifting_residue

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]


theorem lift_coefficient_prescription {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, leading_term_at_k j y ∧ bounded_support_step (algebraMap O K).range y)
    (Cb : step_function_structure_matrix_step_filtration_foundations (ResidueField O) g) (range_bdd_above : Cb.good_hypotheses) (h_extend_be_eq : Cb.global_zeta_properties) (cb_ring_eq_const_map : Cb.ring = zmod_to_witt_cast_hom C.ring)
    (j N : ℕ) (hj : j ∉ Cb.cardinality_delta_norm_bounds) (h_power_eq_3 : j ≤ N) (hN : 2 * g ≤ N + 1) :
    ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧ (∀ n < -(N : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ Cb.cardinality_delta_norm_bounds, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  classical
  set T : Finset ℕ := (Finset.range (N + 1)).filter (· ∉ Cb.cardinality_delta_norm_bounds) with hT
  have hlift : ∀ l : T, ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = Cb.f l ∧
      ∀ n < -(N : ℤ), y.coeff n = 0 := by
    intro l
    have hl := Finset.mem_filter.1 l.2
    have h_mem_cast := Finset.mem_range.1 hl.1
    refine hahn_series_lifting_with_vanishing C hg hy ?_ N hN ?_
    · rw [← cb_ring_eq_const_map]; exact Algebra.subset_adjoin ⟨l, rfl⟩
    · intro n hn
      have := h_extend_be_eq l (n + l) (by omega)
      simpa [step_function_structure_matrix_step_filtration_foundations.c] using this
  choose y hyA hyr h_19 using hlift
  let M : Matrix T T O := Matrix.of fun l i => (y l).coeff (-(i : ℤ))
  have hMr : M.map (residue O) = 1 := by
    ext l i
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have := congrArg (fun z => HahnSeries.coeff z (-((i : ℕ) : ℤ))) (hyr l)
    simp only [HahnSeries.map_coeff] at this
    rw [this, range_bdd_above.valuation_subring_span_decomposition l (Finset.mem_filter.1 l.2).2 i (Finset.mem_filter.1 i.2).2]
    by_cases h : l = i
    · subst h; simp
    · have h' : (i : ℕ) ≠ l := fun e => h (Subtype.ext e.symm)
      simp [h, h']
  have det_bound_divisibility : IsUnit M.det := by
    have h1 : residue O M.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hMr, Matrix.det_one]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h1]; exact one_ne_zero)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M det_bound_divisibility
  let componentwise_lift : T := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj⟩⟩
  have h_deg : ∀ n, (∑ l, HahnSeries.C (M⁻¹ componentwise_lift l) * y l).coeff n = ∑ l, M⁻¹ componentwise_lift l * (y l).coeff n := by
    intro n
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨∑ l, HahnSeries.C (M⁻¹ componentwise_lift l) * y l, ?_, ?_, ?_⟩
  · have : (∑ l, HahnSeries.C (M⁻¹ componentwise_lift l) * y l).map (algebraMap O K) =
        ∑ l, HahnSeries.C (algebraMap O K (M⁻¹ componentwise_lift l)) * (y l).map (algebraMap O K) := by
      change power_series_map_add_monoid_hom (algebraMap O K) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]
      congr 1
      exact HahnSeries.map_C _ _
    rw [this]
    refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ (hyA l)
    rw [HahnSeries.C_apply, ← hahn_algebra_map_single_zero]
    exact Subalgebra.algebraMap_mem _ _
  · intro n hn
    rw [h_deg]
    exact Finset.sum_eq_zero fun l _ => by rw [h_19 l n hn, mul_zero]
  · intro i hi epsilon_bound_v2
    have h_mem_subring : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
    rw [h_deg]
    have := congrFun (congrFun hinv componentwise_lift) ⟨i, h_mem_subring⟩
    rw [Matrix.mul_apply] at this
    simp only [M, Matrix.of_apply] at this
    rw [this, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [componentwise_lift]
    · have h' : componentwise_lift ≠ ⟨i, h_mem_subring⟩ := fun e => h (congrArg Subtype.val e).symm
      simp [h, h']


private theorem nth_complement_finite_set {g : ℕ} (G : Finset ℕ) (hG : G.card = g) (h_extra_79 : ∀ i ∈ G, 1 ≤ i ∧ i < 2 * g) :
    (∀ a : Fin g, Nat.nth (· ∉ G) a ∉ G ∧ Nat.nth (· ∉ G) a < 2 * g) ∧
    Function.Injective (fun a : Fin g => Nat.nth (· ∉ G) a) ∧
    ∀ i < 2 * g, i ∉ G → ∃ a : Fin g, Nat.nth (· ∉ G) a = i := by
  classical
  have hinf : (Set.ofPred (· ∉ G)).Infinite := by
    have : Set.ofPred (· ∉ G) = (↑G : Set ℕ)ᶜ := rfl
    rw [this]; exact G.finite_toSet.infinite_compl
  have h_factorization_11 : Nat.count (· ∉ G) (2 * g) = g := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_not, Finset.card_sdiff]
    have hsub : G ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (h_extra_79 i hi).2
    have : Finset.filter (· ∈ G) (Finset.range (2 * g)) = G := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨(h_extra_79 i h).2, h⟩⟩
    rw [this, Finset.card_range, Finset.inter_eq_left.2 hsub, hG]
    omega
  refine ⟨fun a => ⟨Nat.nth_mem_of_infinite hinf a, Nat.nth_lt_of_lt_count (by rw [h_factorization_11]; exact a.2)⟩,
    fun a b h => Fin.ext (Nat.nth_injective hinf h), fun i hi h_nth_injective => ?_⟩
  refine ⟨⟨Nat.count (· ∉ G) i, ?_⟩, Nat.nth_count h_nth_injective⟩
  rw [← h_factorization_11]; exact Nat.count_strict_mono h_nth_injective hi

private theorem delta_coefficient_identifies_basis {R : Type} [CommRing R] {g : ℕ} (D : step_function_structure_matrix_step_filtration_foundations R g) (hD : D.good_hypotheses)
    (hb : ∀ y : R⸨X⸩, y ∈ D.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • D.f l) {y : R⸨X⸩} (hy : y ∈ D.ring) (j : ℕ)
    (hyc : ∀ l ∉ D.cardinality_delta_norm_bounds, y.coeff (-(l : ℤ)) = if l = j then 1 else 0) (hj : j ∉ D.cardinality_delta_norm_bounds) : y = D.f j := by
  rw [(hb y).1 hy, finsum_eq_single _ j]
  · rw [hyc j hj, if_pos rfl, one_smul]
  · intro l hl
    by_cases rat_smul_apply : l ∈ D.cardinality_delta_norm_bounds
    · rw [hD.zero l rat_smul_apply, smul_zero]
    · rw [hyc l rat_smul_apply, if_neg hl, zero_smul]

private theorem span_of_complement_basis_elements {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hg : 0 < g) (hC : C.good_hypotheses)
    (hb : ∀ y : K⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hsurj : ∀ i < 2 * g, i ∉ C.cardinality_delta_norm_bounds → ∃ a : Fin g, Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a = i)
    {y : K⸨X⸩} (hy : y ∈ C.ring) (ideal_restriction_norm_bound : ∀ n < -((2 * g - 1 : ℕ) : ℤ), y.coeff n = 0) :
    y ∈ Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a)) := by
  classical
  rw [(hb y).1 hy, finsum_eq_sum_of_support_subset _ (s := Finset.range (2 * g))]
  · refine Submodule.sum_mem _ fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    by_cases rat_smul_apply : l ∈ C.cardinality_delta_norm_bounds
    · rw [hC.zero l rat_smul_apply, smul_zero]; exact Submodule.zero_mem _
    · obtain ⟨a, ha⟩ := hsurj l hl rat_smul_apply
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by simp [ha]⟩)
  · intro l hl
    simp only [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (by rw [ideal_restriction_norm_bound _ (by omega), zero_smul])

private theorem map_preserves_delta_coefficients {R : Type} [CommRing R] (σ : O →+* R) (S : Finset ℕ) {e : O⸨X⸩} {j N : ℕ}
    (h_power_eq_3 : j ≤ N) (heN : ∀ n < -(N : ℤ), e.coeff n = 0)
    (valued_unique_under_divisibility : ∀ i ∉ S, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    ∀ l ∉ S, (e.map σ).coeff (-(l : ℤ)) = if l = j then 1 else 0 := by
  intro l hl
  simp only [HahnSeries.map_coeff]
  by_cases h_mem_cast : l ≤ N
  · rw [valued_unique_under_divisibility l hl h_mem_cast]; split_ifs <;> simp
  · rw [heN _ (by omega), if_neg (by omega), map_zero]

theorem lift_curve_matching_residue (hS : main_structure_prop) {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations K g) (hg : 0 < g) (hC : C.good_hypotheses)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, leading_term_at_k j y ∧ bounded_support_step (algebraMap O K).range y)
    (Cb : step_function_structure_matrix_step_filtration_foundations (ResidueField O) g) (range_bdd_above : Cb.good_hypotheses) (h_extend_be_eq : Cb.global_zeta_properties) (cb_ring_eq_const_map : Cb.ring = zmod_to_witt_cast_hom C.ring) :
    ∃ C' : step_function_structure_matrix_step_filtration_foundations K g, C'.good_hypotheses ∧ C'.cardinality_delta_norm_bounds = Cb.cardinality_delta_norm_bounds ∧ C'.ring = C.ring ∧
      ∀ j, ∃ y : O⸨X⸩, y.map (algebraMap O K) = C'.f j ∧ y.map (residue O) = Cb.f j := by
  classical
  set S := Cb.cardinality_delta_norm_bounds with h_s_def_3
  obtain ⟨h_sum_in_span, h_complement_3, h_nth_complement⟩ := nth_complement_finite_set S range_bdd_above.card range_bdd_above.range
  obtain ⟨imag_lower_bound, c_injective, h_v_double_prime_2⟩ := nth_complement_finite_set C.cardinality_delta_norm_bounds hC.card hC.range
  have h_base_param_eq := (hS.ring_span_char K g C hC).1
  have hE : ∀ b : Fin g, ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧
      (∀ n < -((2 * g - 1 : ℕ) : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ S, i ≤ 2 * g - 1 → e.coeff (-(i : ℤ)) = if i = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    lift_coefficient_prescription C hg hy Cb range_bdd_above h_extend_be_eq cb_ring_eq_const_map _ _ (h_sum_in_span b).1 (by have := (h_sum_in_span b).2; omega) (by omega)
  choose e h_result_31 heN valued_unique_under_divisibility using hE
  set E : Fin g → K⸨X⸩ := fun b => (e b).map (algebraMap O K) with h_e_def_2
  have h_special_derivation : ∀ b, ∀ l ∉ S, (E b).coeff (-(l : ℤ)) = if l = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    map_preserves_delta_coefficients _ S (by have := (h_sum_in_span b).2; omega) (heN b) (valued_unique_under_divisibility b)
  set V := Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a)) with hV
  have h_proper_analytic_6 : Submodule.span K (Set.range E) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine span_of_complement_basis_elements hg hC h_base_param_eq h_v_double_prime_2 (h_result_31 b) fun n hn => ?_
    simp only [h_e_def_2, HahnSeries.map_coeff, heN b n hn, map_zero]
  have h_lin_indep_11 : LinearIndependent K E := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ b
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single b] at this
    · rw [h_special_derivation b _ (h_sum_in_span b).1, if_pos rfl, mul_one] at this; exact this
    · intro b' _ hb'
      rw [h_special_derivation b' _ (h_sum_in_span b).1, if_neg (fun h => hb' (h_complement_3 h).symm), mul_zero]
    · simp
  have h_deformation : Submodule.span K (Set.range E) = V := by
    have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_le h_proper_analytic_6 ?_
    rw [finrank_span_eq_card h_lin_indep_11]
    exact finrank_range_le_card (R := K) (fun a : Fin g => C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a))
  have hunit : IsUnit (C.unnamed_integral_covering_and_lifting (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) S) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, cons_le_sum_pairs, frame_derivative_formula⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply cons_le_sum_pairs
    set w := ∑ a, v a • C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a) with hw
    have hwV : w ∈ Submodule.span K (Set.range E) := by
      rw [h_deformation]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hwV
    have beta_ne_zero : β = 0 := by
      funext b
      have h1 := congrFun frame_derivative_formula b
      simp only [Matrix.vecMul, dotProduct, step_function_structure_matrix_step_filtration_foundations.unnamed_integral_covering_and_lifting, Matrix.of_apply, AlgEquiv.coe_refl, id_eq,
        Pi.zero_apply] at h1
      have h2 := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
      simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at h2
      rw [Finset.sum_eq_single b] at h2
      · rw [h_special_derivation b _ (h_sum_in_span b).1, if_pos rfl, mul_one] at h2
        rw [h2]
        simpa using h1
      · intro b' _ hb'
        rw [h_special_derivation b' _ (h_sum_in_span b).1, if_neg (fun h => hb' (h_complement_3 h).symm), mul_zero]
      · simp
    have hw0 : w = 0 := by rw [← hβ, beta_ne_zero]; simp
    funext a
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a : ℕ) : ℤ))) hw0
    simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · rw [hC.valuation_subring_span_decomposition _ (imag_lower_bound a).1 _ (imag_lower_bound a).1, if_pos rfl, mul_one] at this; exact this
    · intro a' _ ha'
      rw [hC.valuation_subring_span_decomposition _ (imag_lower_bound a').1 _ (imag_lower_bound a).1, if_neg (fun h => ha' (c_injective h).symm), mul_zero]
    · simp
  obtain ⟨C', hC', hr_intro, hiso⟩ := (hS.move K g C 1 AlgEquiv.refl S hC (hS.jacobian_groupoid_props K).1
    ⟨range_bdd_above.card, range_bdd_above.range⟩).1 hunit
  have mv_poly_bounded : C'.ring = C.ring := by
    rw [← hiso.2]
    ext x
    simp [Subalgebra.mem_map]
  have hs_proj := (hS.ring_span_char K g C' hC').1
  have h_residue_field_prop := (hS.ring_span_char (ResidueField O) g Cb range_bdd_above).1
  refine ⟨C', hC', hr_intro, mv_poly_bounded, fun j => ?_⟩
  by_cases hj : j ∈ S
  · refine ⟨0, ?_, ?_⟩
    · rw [hC'.zero j (hr_intro ▸ hj)]; ext; simp
    · rw [range_bdd_above.zero j hj]; ext; simp
  · obtain ⟨e, h_result_31, heN, valued_unique_under_divisibility⟩ := lift_coefficient_prescription C hg hy Cb range_bdd_above h_extend_be_eq cb_ring_eq_const_map j (max j (2 * g - 1)) hj
      (le_max_left _ _) (by omega)
    refine ⟨e, ?_, ?_⟩
    · refine delta_coefficient_identifies_basis C' hC' hs_proj (mv_poly_bounded ▸ h_result_31) j ?_ (hr_intro ▸ hj)
      rw [hr_intro]
      exact map_preserves_delta_coefficients _ S (le_max_left _ _) heN valued_unique_under_divisibility
    · refine delta_coefficient_identifies_basis Cb range_bdd_above h_residue_field_prop (cb_ring_eq_const_map ▸ ⟨e, h_result_31, rfl⟩) j ?_ hj
      exact map_preserves_delta_coefficients _ S (le_max_left _ _) heN valued_unique_under_divisibility

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.complement_basis_lift_construction
