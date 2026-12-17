import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem map_id_is_identity (C : step_function_structure_matrix_step_filtration_foundations R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk cardinality_delta_norm_bounds f =>
    simp only [step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem curve_map_commutes {R' : Type} [CommRing R'] (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (b : Fin (2 * g) → R) :
    (C.snd_via_image b).map ρ = (C.map ρ).snd_via_image (ρ ∘ b) := by
  ext n
  simp [step_function_structure_matrix_step_filtration_foundations.snd_via_image, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.coeff_sum]

private theorem curve_map_coeff_commutes {R' : Type} [CommRing R'] (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (h : ℕ) :
    (C.map ρ).denominator_2 h = ρ (C.denominator_2 h) := rfl

private theorem curve_commutes_with_map {R' : Type} [CommRing R'] (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R')
    (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (hΦ : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) (S : Finset ℕ) :
    (C.map ρ).unnamed_integral_covering_and_lifting Φ' S = ρ (C.unnamed_integral_covering_and_lifting Φ S) := by
  unfold step_function_structure_matrix_step_filtration_foundations.unnamed_integral_covering_and_lifting
  rw [RingHom.map_det]
  congr 1
  ext a c
  simp [step_function_structure_matrix_step_filtration_foundations.map, hΦ]

private theorem laurent_basis_coeff_neg (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) (j i : ℕ) (hi : i ∉ C.cardinality_delta_norm_bounds) :
    (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  by_cases hj : j ∈ C.cardinality_delta_norm_bounds
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hC.zero j hj, hij]
  · exact hC.valuation_subring_span_decomposition j hj i hi

private theorem coeff_neg_index_formula (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) (b : Fin (2 * g) → R) (i : ℕ)
    (hi : i ∉ C.cardinality_delta_norm_bounds) :
    (C.snd_via_image b).coeff (-(i : ℤ)) = (if i = 2 * g then 1 else 0) + ∑ h : Fin (2 * g), b h * if i = h.1 then 1 else 0 := by
  simp only [step_function_structure_matrix_step_filtration_foundations.snd_via_image, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul,
    laurent_basis_coeff_neg C hC _ i hi]

private theorem indices_above_2g_not_in_set (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) (i : ℕ) (hi : 2 * g ≤ i) : i ∉ C.cardinality_delta_norm_bounds :=
  fun h => absurd (hC.range i h).2 (not_lt.mpr hi)

private theorem valuation_bound_of_C_eval (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) (b : Fin (2 * g) → R) : leading_term_at_k (2 * g) (C.snd_via_image b) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_neg_index_formula C hC b _ (indices_above_2g_not_in_set C hC _ le_rfl)]
    rw [Finset.sum_eq_zero (fun h _ => by simp [show 2 * g ≠ h.1 by omega]), add_zero]
    simp
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
    have hi : 2 * g < i := by omega
    rw [coeff_neg_index_formula C hC b _ (indices_above_2g_not_in_set C hC _ hi.le),
      Finset.sum_eq_zero (fun h _ => by simp [show i ≠ h.1 by omega]), add_zero]
    simp [show i ≠ 2 * g by omega]

private theorem coeff_neg_index_equals_b (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) (b : Fin (2 * g) → R) (h : Fin (2 * g))
    (hh : h.1 ∉ C.cardinality_delta_norm_bounds) : (C.snd_via_image b).coeff (-(h.1 : ℤ)) = b h := by
  rw [coeff_neg_index_formula C hC b _ hh]
  simp [show h.1 ≠ 2 * g by omega, Fin.val_inj]

private theorem two_g_is_unit_hahn_series_coefficient_bounds (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit ?_ hs
  exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))

private theorem adjust_b_modulo_ideal (height_with_iff : main_structure_prop) (unique_lift_x : unique_lift_property) (C C₁ C₂ : step_function_structure_matrix_step_filtration_foundations R g)
    (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.good_hypotheses) (b β : Fin (2 * g) → R)
    (h₁ : C.transition_condition C.cardinality_delta_norm_bounds b C₁) (h₂ : C₁.transition_condition C.cardinality_delta_norm_bounds β C₂) (I : Ideal R) (hβ : ∀ h, β h ∈ I) :
    ∃ b', C.transition_condition C.cardinality_delta_norm_bounds b' C₂ ∧ ∀ h, b' h - b h ∈ I := by
  obtain ⟨corollary_Q, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩ := h₁
  obtain ⟨beta_ne_zero, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩ := h₂
  have hΨ : graded_automorphism 1 (Φ₁.trans Φ₂) := by
    simpa using (((height_with_iff.jacobian_groupoid_props R).2 1).2 Φ₁ hΦ₁).2.1 1 Φ₂ hΦ₂
  have hiso : C.ring.map ((Φ₁.trans Φ₂ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = C₂.ring := by
    rw [← hr₂, ← hr₁, Subalgebra.map_map]
    rfl
  have modular_form_struct : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((unique_lift_x R g C hg hs hC).1 C.cardinality_delta_norm_bounds b C₁ ⟨corollary_Q, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩).1
  have f_g_eq_single : C₂.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((unique_lift_x R g C₁ hg hs hC₁).1 C.cardinality_delta_norm_bounds β C₂ ⟨beta_ne_zero, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩).1
  obtain ⟨b', hb', h_witness_45⟩ := (unique_lift_x R g C hg hs hC).2 C₂ (Φ₁.trans Φ₂) hC₂ ⟨hΨ, hiso⟩ f_g_eq_single
  rw [hg₂] at hb'
  refine ⟨b', hb', fun h => ?_⟩
  by_cases hh : h.1 ∈ C.cardinality_delta_norm_bounds
  · rw [hb'.1 h hh, corollary_Q h hh, sub_zero]
    exact I.zero_mem
  have key : C₁.snd_via_image β = Φ₁ (C.snd_via_image b') := by
    apply Φ₂.injective
    rw [hf₂, ← h_witness_45]
    rfl
  have hdiff : C.snd_via_image b' - C.snd_via_image b = ∑ h', β h' • Φ₁.symm (C₁.f h') := by
    apply Φ₁.injective
    rw [map_sub, ← key, map_sum, step_function_structure_matrix_step_filtration_foundations.snd_via_image, modular_form_struct, ← hf₁]
    simp only [alg_equiv_smul, AlgEquiv.apply_symm_apply]
    abel
  have hcoeff := congrArg (fun y : R⸨X⸩ => y.coeff (-(h.1 : ℤ))) hdiff
  simp only [HahnSeries.coeff_sub, coeff_neg_index_equals_b C hC _ h hh, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul] at hcoeff
  rw [hcoeff]
  exact I.sum_mem fun h' _ => I.mul_mem_right _ (hβ h')

private theorem map_preserves_reduction (height_with_iff : main_structure_prop) (unique_lift_x : unique_lift_property) {R' : Type} [CommRing R']
    (C C₁ : step_function_structure_matrix_step_filtration_foundations R g) (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.good_hypotheses) (b : Fin (2 * g) → R)
    (h₁ : C.transition_condition C.cardinality_delta_norm_bounds b C₁) (det_ratio_eq : IsUnit C₁.derivative_product) (ρ : R →+* R')
    (h_separation_5 : ∀ h < 2 * g, h ∉ C.cardinality_delta_norm_bounds → ρ (C₁.denominator_2 h) = 0) :
    (C.map ρ).valid_transition C.cardinality_delta_norm_bounds (ρ ∘ b) (C₁.map ρ) := by
  have hl := (unique_lift_x R g C hg hs hC).1 C.cardinality_delta_norm_bounds b C₁ h₁
  refine ⟨hl.2.2 R' ρ, ⟨?_, fun h hh sieve_nonzero_cond => ?_⟩, ?_⟩
  · change (C₁.f (2 * g)).map ρ = _
    rw [hl.1]
    ext n
    simp [HahnSeries.coeff_single]
  · change (C₁.map ρ).denominator_2 h = 0
    rw [curve_map_coeff_commutes]
    exact h_separation_5 h hh (h₁.2.2.1 ▸ sieve_nonzero_cond)
  · rw [((height_with_iff.ring_span_char R g C₁ h₁.2.1).2.2.2.2.2.1 R' ρ).2.1]
    exact det_ratio_eq.map ρ

private theorem twist_single_coeff {R' : Type} [CommRing R'] (ρ : R →+* R') (a : ℤ) :
    (single a (1 : R)).map ρ = single a (1 : R') := by
  ext n
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem lift_reduction_from_residue (height_with_iff : main_structure_prop) (unique_lift_x : unique_lift_property) {O : Type} [CommRing O]
    [IsLocalRing O] (C : step_function_structure_matrix_step_filtration_foundations O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.good_hypotheses)
    (b : Fin (2 * g) → O) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → b h = 0) (D : step_function_structure_matrix_step_filtration_foundations (ResidueField O) g)
    (hD : (C.map (residue O)).transition_condition C.cardinality_delta_norm_bounds (residue O ∘ b) D) :
    ∃ C₁, C.transition_condition C.cardinality_delta_norm_bounds b C₁ ∧ C₁.map (residue O) = D := by
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have boolean_weight : (C.map (residue O)).good_hypotheses :=
    ((height_with_iff.ring_span_char O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  have hcell : schwarz_condition g C.cardinality_delta_norm_bounds := ⟨hC.card, hC.range⟩
  obtain ⟨Φ, ⟨forall_degree_cond, phi_x_none_eq⟩, -⟩ := height_with_iff.root O (2 * g) (C.snd_via_image b) (by omega) (two_g_is_unit_hahn_series_coefficient_bounds hg hs)
    (valuation_bound_of_C_eval C hC b)
  obtain ⟨Φ', h_phi_exists_3, quotient_rho_witness⟩ := (((height_with_iff.jacobian_groupoid_props O).2 1).2 Φ forall_degree_cond).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at h_phi_exists_3
  obtain ⟨-, h_etale_chart_2, h_valuation_bound_4, Ψ, hΨ, h_psi_y⟩ := hD
  have h_phi_eq_single : Φ' ((C.map (residue O)).snd_via_image (residue O ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← curve_map_commutes, quotient_rho_witness, phi_x_none_eq, twist_single_coeff]
  have phi_eq_psi : Φ' = Ψ := by
    obtain ⟨Θ, -, hΘ⟩ := height_with_iff.root (ResidueField O) (2 * g) ((C.map (residue O)).snd_via_image (residue O ∘ b))
      (by omega) (two_g_is_unit_hahn_series_coefficient_bounds hg hsk) (valuation_bound_of_C_eval _ boolean_weight _)
    rw [hΘ Φ' ⟨h_phi_exists_3, h_phi_eq_single⟩, hΘ Ψ ⟨hΨ.1, h_psi_y⟩]
  have hk : IsUnit ((C.map (residue O)).unnamed_integral_covering_and_lifting Ψ C.cardinality_delta_norm_bounds) :=
    (height_with_iff.move (ResidueField O) g (C.map (residue O)) 1 Ψ C.cardinality_delta_norm_bounds boolean_weight hΨ.1 hcell).mpr ⟨D, h_etale_chart_2, h_valuation_bound_4, hΨ⟩
  rw [← phi_eq_psi, curve_commutes_with_map C (residue O) Φ Φ' quotient_rho_witness] at hk
  have hunit : IsUnit (C.unnamed_integral_covering_and_lifting Φ C.cardinality_delta_norm_bounds) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hk.ne_zero
  obtain ⟨C₁, h_unit_bound, h_move_result, poly_eval_hypothesis⟩ := (height_with_iff.move O g C 1 Φ C.cardinality_delta_norm_bounds hC forall_degree_cond hcell).mp hunit
  have second_component_3 : C.transition_condition C.cardinality_delta_norm_bounds b C₁ := ⟨hb, h_unit_bound, h_move_result, Φ, poly_eval_hypothesis, phi_x_none_eq⟩
  refine ⟨C₁, second_component_3, ?_⟩
  have is_unit_preserved_under_ring_map := ((unique_lift_x O g C hg hs hC).1 C.cardinality_delta_norm_bounds b C₁ second_component_3).2.2 (ResidueField O) (residue O)
  exact ((unique_lift_x (ResidueField O) g (C.map (residue O)) hg hsk boolean_weight).1 C.cardinality_delta_norm_bounds (residue O ∘ b) D
    ⟨fun h hh => by simp [hb h hh], h_etale_chart_2, h_valuation_bound_4, Ψ, hΨ, h_psi_y⟩).2.1 _ is_unit_preserved_under_ring_map

private theorem hensel_lemma_inductive_step (height_with_iff : main_structure_prop) (unique_lift_x : unique_lift_property) (power_sum_newton_identity : jacobian_approximation) {O : Type}
    [CommRing O] [IsLocalRing O] (C C₁ : step_function_structure_matrix_step_filtration_foundations O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.good_hypotheses)
    (b : Fin (2 * g) → O) (h₁ : C.transition_condition C.cardinality_delta_norm_bounds b C₁) (det_ratio_eq : IsUnit C₁.derivative_product) (n : ℕ)
    (h_separation_5 : ∀ h < 2 * g, h ∉ C.cardinality_delta_norm_bounds → C₁.denominator_2 h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ b' C₂, C.transition_condition C.cardinality_delta_norm_bounds b' C₂ ∧ IsUnit C₂.derivative_product ∧
      (∀ h < 2 * g, h ∉ C.cardinality_delta_norm_bounds → C₂.denominator_2 h ∈ maximalIdeal O ^ (n + 2)) ∧
      ∀ h, b' h - b h ∈ maximalIdeal O ^ (n + 1) := by
  have h_unit_bound : C₁.good_hypotheses := h₁.2.1
  have hr_intro : C₁.cardinality_delta_norm_bounds = C.cardinality_delta_norm_bounds := h₁.2.2.1
  have hf : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((unique_lift_x O g C hg hs hC).1 C.cardinality_delta_norm_bounds b C₁ h₁).1
  set I := maximalIdeal O ^ (n + 1) with hI
  have h_card_bound_16 : I ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact Ideal.pow_le_self (by omega)
  let M : Matrix {h : Fin (2 * g) // h.1 ∉ C₁.cardinality_delta_norm_bounds} {h : Fin (2 * g) // h.1 ∉ C₁.cardinality_delta_norm_bounds} O :=
    Matrix.of fun h h' => C₁.swap_properties C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
      LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h.1)))
  have hM : IsUnit M.det := det_ratio_eq
  let e : {h : Fin (2 * g) // h.1 ∉ C₁.cardinality_delta_norm_bounds} → O := fun h => -((2 * g : ℕ) : O) * C₁.denominator_2 h.1
  have he : ∀ h, e h ∈ I := fun h => I.mul_mem_left _ (h_separation_5 h.1.1 h.1.2 (hr_intro ▸ h.2))
  let β' := Matrix.mulVec M⁻¹ e
  have h_mul_vec_eq : Matrix.mulVec M β' = e := by
    simp only [β', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  let β : Fin (2 * g) → O := fun h => if hh : h.1 ∉ C₁.cardinality_delta_norm_bounds then β' ⟨h, hh⟩ else 0
  have h_mem_dual : ∀ h, β h ∈ I := by
    intro h
    by_cases hh : h.1 ∉ C₁.cardinality_delta_norm_bounds
    · simp only [β, hh, β', Matrix.mulVec, dotProduct]
      exact I.sum_mem fun j _ => I.mul_mem_left _ (he j)
    · simp only [β, hh, ↓reduceDIte]
      exact I.zero_mem
  have h_witness_9 : ∀ h : Fin (2 * g), h.1 ∈ C₁.cardinality_delta_norm_bounds → β h = 0 := by
    intro h hh
    simp [β, hh]
  obtain ⟨C₂, hS, hcong, hnew⟩ := power_sum_newton_identity O g C₁ I β hg hs h_unit_bound hf h_card_bound_16 h_mem_dual h_witness_9
  have h_card_bounds_eq : C₂.cardinality_delta_norm_bounds = C₁.cardinality_delta_norm_bounds := hS.2.2.1
  have h_c2_good : C₂.good_hypotheses := hS.2.1
  obtain ⟨b', hb', hdiff⟩ := adjust_b_modulo_ideal height_with_iff unique_lift_x C C₁ C₂ hg hs hC b β h₁ (hr_intro ▸ hS) I h_mem_dual
  refine ⟨b', C₂, hb', ?_, ?_, hdiff⟩
  · have is_unit_preserved_under_ring_map : C₂.map (residue O) = C₁.map (residue O) := by
      unfold step_function_structure_matrix_step_filtration_foundations.map
      congr 1
      funext j
      ext w
      simp only [HahnSeries.map_coeff]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      have := hcong j (w + j)
      simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at this
      exact Ideal.pow_le_self (by omega) this
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,
      ← ((height_with_iff.ring_span_char O g C₂ h_c2_good).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1, is_unit_preserved_under_ring_map,
      ((height_with_iff.ring_span_char O g C₁ h_unit_bound).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1,
      IsLocalRing.residue_ne_zero_iff_isUnit]
    exact det_ratio_eq
  · intro h hh sieve_nonzero_cond
    have h_not_mem_3 : h ∉ C₁.cardinality_delta_norm_bounds := hr_intro ▸ sieve_nonzero_cond
    have key := hnew h hh
    have hsum : ∑ h' : Fin (2 * g), β h' * C₁.swap_properties C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
        LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = e ⟨⟨h, hh⟩, h_not_mem_3⟩ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun h' : Fin (2 * g) => h'.1 ∉ C₁.cardinality_delta_norm_bounds)]
      have h0 : ∑ h' : {h' : Fin (2 * g) // ¬ h'.1 ∉ C₁.cardinality_delta_norm_bounds}, β h'.1 * C₁.swap_properties C₁.top
          (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1.1 * LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = 0 :=
        Finset.sum_eq_zero fun h' _ => by rw [h_witness_9 h'.1 (not_not.mp h'.2), zero_mul]
      rw [h0, add_zero, ← h_mul_vec_eq]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [β, h'.2, not_false_eq_true, ↓reduceDIte, Subtype.coe_eta]
      rw [mul_comm]
    rw [hsum] at key
    have h2 : ((2 * g : ℕ) : O) * C₂.denominator_2 h ∈ I ^ 2 := by
      have : ((2 * g : ℕ) : O) * C₂.denominator_2 h =
          ((2 * g : ℕ) : O) * (C₂.denominator_2 h - C₁.denominator_2 h) - e ⟨⟨h, hh⟩, h_not_mem_3⟩ := by
        simp only [e]; ring
      rw [this]; exact key
    obtain ⟨u, hu⟩ := two_g_is_unit_hahn_series_coefficient_bounds hg hs
    have h3 : C₂.denominator_2 h ∈ I ^ 2 := by
      have := (I ^ 2).mul_mem_left (↑u⁻¹ : O) h2
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
    rw [hI, ← pow_mul] at h3
    exact Ideal.pow_le_pow_right (by omega) h3

private theorem pi_adic_approximation {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] {ι : Type}
    (b : ℕ → ι → O) (hb : ∀ n h, b (n + 1) h - b n h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ L : ι → O, ∀ n h, b n h - L h ∈ maximalIdeal O ^ n := by
  have h_deriv_bound_10 : ∀ h {m n : ℕ}, m ≤ n → b m h - b n h ∈ maximalIdeal O ^ m := by
    intro h m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := (maximalIdeal O ^ m).sub_mem ih (Ideal.pow_le_pow_right (by omega) (hb n h))
      convert this using 1
      abel
  have hL : ∀ h, ∃ L : O, ∀ n, b n h - L ∈ maximalIdeal O ^ n := by
    intro h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal O) inferInstance (f := fun n => b n h)
      (fun hmn => by rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact h_deriv_bound_10 h hmn)
    exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this⟩
  choose L hL using hL
  exact ⟨L, fun n h => hL h n⟩

private theorem eval2_quotient_commutes {σ : Type} (I : Ideal R) (x : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ (Ideal.Quotient.mk I) (Ideal.Quotient.mk I ∘ x) p =
      Ideal.Quotient.mk I (MvPolynomial.eval x p) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem eval_congruent_mod_ideal {σ : Type} (I : Ideal R) (x y : σ → R) (hxy : ∀ i, x i - y i ∈ I)
    (p : MvPolynomial σ R) : MvPolynomial.eval x p - MvPolynomial.eval y p ∈ I := by
  rw [← Ideal.Quotient.eq, ← eval2_quotient_commutes, ← eval2_quotient_commutes]
  congr 1
  funext i
  exact Ideal.Quotient.eq.mpr (hxy i)

theorem cond_a_b_c_d_f_h_jacobian_chart_compatibility_lifting_3 : cond_a_b_c_d_f_h_jacobian_chart_compatibility_lifting_2 := by
  intro height_with_iff unique_lift_x poly_char_lifting power_sum_newton_identity normalForm O _ _ _ g C hg hs hC h_flatness
  set m := maximalIdeal O with hm
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have boolean_weight : (C.map (residue O)).good_hypotheses :=
    ((height_with_iff.ring_span_char O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨-, ⟨b₀, D, ⟨hD, h_clearable_product, h_deriv_bound_5⟩, -⟩, -⟩ := normalForm (ResidueField O) g (C.map (residue O)) hg hsk boolean_weight h_flatness
  choose lift hlift using IsLocalRing.residue_surjective (R := O)
  let b : Fin (2 * g) → O := fun h => if h.1 ∈ C.cardinality_delta_norm_bounds then 0 else lift (b₀ h)
  have hb : ∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → b h = 0 := fun h hh => by simp [b, hh]
  have commutator_in_r : residue O ∘ b = b₀ := by
    funext h
    by_cases hh : h.1 ∈ C.cardinality_delta_norm_bounds
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, map_zero]
      exact (hD.1 h hh).symm
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, hlift]
  rw [← commutator_in_r] at hD
  obtain ⟨C₁, hC₁, h_lift_reduction⟩ := lift_reduction_from_residue height_with_iff unique_lift_x C hg hs hC b hb D hD
  have wronskian_is_unit : IsUnit C₁.derivative_product := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := ((height_with_iff.ring_span_char O g C₁ hC₁.2.1).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1
    rw [← this, h_lift_reduction]
    exact h_deriv_bound_5.ne_zero
  have h_in_m_pow : ∀ h < 2 * g, h ∉ C.cardinality_delta_norm_bounds → C₁.denominator_2 h ∈ m ^ (0 + 1) := by
    intro h hh sieve_nonzero_cond
    rw [zero_add, pow_one, hm, ← IsLocalRing.residue_eq_zero_iff, ← curve_map_coeff_commutes, h_lift_reduction]
    exact h_clearable_product.2 h hh (hD.2.2.1 ▸ sieve_nonzero_cond)
  let good_function_structure_probabilistic_independence_bounds : ℕ → (Fin (2 * g) → O) × step_function_structure_matrix_step_filtration_foundations O g → Prop := fun n p =>
    C.transition_condition C.cardinality_delta_norm_bounds p.1 p.2 ∧ IsUnit p.2.derivative_product ∧ ∀ h < 2 * g, h ∉ C.cardinality_delta_norm_bounds → p.2.denominator_2 h ∈ m ^ (n + 1)
  have step : ∀ n p, good_function_structure_probabilistic_independence_bounds n p → ∃ q, good_function_structure_probabilistic_independence_bounds (n + 1) q ∧ ∀ h, q.1 h - p.1 h ∈ m ^ (n + 1) := by
    rintro n ⟨b', C'⟩ ⟨h₁, hj, he⟩
    obtain ⟨b'', C'', h₂, hj₂, he₂, hd⟩ := hensel_lemma_inductive_step height_with_iff unique_lift_x power_sum_newton_identity C C' hg hs hC b' h₁ hj n he
    exact ⟨(b'', C''), ⟨h₂, hj₂, he₂⟩, hd⟩
  choose next hnext hdiff using step
  let seq : (n : ℕ) → {p // good_function_structure_probabilistic_independence_bounds n p} := fun n =>
    Nat.rec ⟨(b, C₁), hC₁, wronskian_is_unit, h_in_m_pow⟩ (fun n p => ⟨next n p.1 p.2, hnext n p.1 p.2⟩) n
  have hseq : ∀ n h, (seq (n + 1)).1.1 h - (seq n).1.1 h ∈ m ^ (n + 1) :=
    fun n h => hdiff n (seq n).1 (seq n).2 h
  obtain ⟨L, hL⟩ := pi_adic_approximation (fun n => (seq n).1.1) hseq
  obtain ⟨P, μ, hrep⟩ := poly_char_lifting O g C C.cardinality_delta_norm_bounds hg hs hC
  have infimum_related_value : ∀ n, IsUnit (MvPolynomial.eval (seq n).1.1 μ) ∧
      ∀ i, MvPolynomial.eval (seq n).1.1 (P i) ∈ m ^ (n + 1) := by
    intro n
    obtain ⟨hS, hU, hE⟩ := (seq n).2
    have hle : m ^ (n + 1) ≤ m := Ideal.pow_le_self (by omega)
    have kernel_nonzero : m ^ (n + 1) ≠ ⊤ := fun htop => (maximalIdeal.isMaximal O).ne_top (top_le_iff.mp (htop ▸ hle))
    have : Nontrivial (O ⧸ m ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr kernel_nonzero
    have h_solution_exists := map_preserves_reduction height_with_iff unique_lift_x C (seq n).1.2 hg hs hC (seq n).1.1 hS hU
      (Ideal.Quotient.mk (m ^ (n + 1))) (fun h hh sieve_nonzero_cond => Ideal.Quotient.eq_zero_iff_mem.mpr (hE h hh sieve_nonzero_cond))
    obtain ⟨hunit, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := (hrep (O ⧸ m ^ (n + 1)) (Ideal.Quotient.mk (m ^ (n + 1)))
      (Ideal.Quotient.mk (m ^ (n + 1)) ∘ (seq n).1.1)).mp ⟨_, h_solution_exists⟩
    simp only [eval2_quotient_commutes] at hunit house_zero_eq_zero_house_function_and_theta_polynomials
    refine ⟨?_, fun i => Ideal.Quotient.eq_zero_iff_mem.mp (house_zero_eq_zero_house_function_and_theta_polynomials i)⟩
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := (hunit.map (Ideal.Quotient.factor hle)).ne_zero
    rwa [Ideal.Quotient.factor_mk] at this
  have h_eval_is_unit : IsUnit (MvPolynomial.eval L μ) := by
    have h1 := eval_congruent_mod_ideal m (seq 1).1.1 L (fun h => by have := hL 1 h; rwa [pow_one] at this) μ
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at h1
    rw [← h1, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact (infimum_related_value 1).1
  have h_eval_zero_11 : ∀ i, MvPolynomial.eval L (P i) = 0 := by
    intro i
    apply IsHausdorff.haus (I := m) inferInstance
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have h1 := eval_congruent_mod_ideal (m ^ n) ((seq n).1.1) L (hL n) (P i)
    have h2 := Ideal.pow_le_pow_right (I := m) (Nat.le_succ n) ((infimum_related_value n).2 i)
    have h3 := (m ^ n).sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨C', hC'⟩ := (hrep O (RingHom.id O) L).mpr ⟨h_eval_is_unit, h_eval_zero_11⟩
  rw [map_id_is_identity] at hC'
  exact ⟨L, C', hC'⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
