import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
open HahnSeries (single)

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem hahn_map_composition (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [step_function_structure_matrix_step_filtration_foundations.map]
  congr 1

private theorem hahn_series_single_one_map (n : ℤ) (ρ : R →+* R') : (single n (1 : R)).map ρ = single n 1 := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_of (C : step_function_structure_matrix_step_filtration_foundations R g) {a : ℕ} (b : Fin a → R) (n : ℤ) :
    (C.snd_via_image b).coeff n = (C.f a).coeff n + ∑ h, b h * (C.f h).coeff n := by
  simp [step_function_structure_matrix_step_filtration_foundations.snd_via_image, HahnSeries.coeff_sum, HahnSeries.coeff_smul]

private theorem hahn_series_map_evaluation (C : step_function_structure_matrix_step_filtration_foundations R g) {a : ℕ} (b : Fin a → R) (ρ : R →+* R') :
    (C.map ρ).snd_via_image (ρ ∘ b) = (C.snd_via_image b).map ρ := by
  ext n
  simp [coeff_of, step_function_structure_matrix_step_filtration_foundations.map, map_sum]

private theorem map_commutes_with_truncation (C : step_function_structure_matrix_step_filtration_foundations R g) (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (ρ : R →+* R')
    (S : Finset ℕ) (h : ∀ y, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).unnamed_integral_covering_and_lifting Φ' S = ρ (C.unnamed_integral_covering_and_lifting Φ S) := by
  simp only [step_function_structure_matrix_step_filtration_foundations.unnamed_integral_covering_and_lifting, RingHom.map_det]
  congr 1
  ext a b
  simp [step_function_structure_matrix_step_filtration_foundations.map, h]

private theorem commutes_with_map_jacobian_chart_compatibility_lifting_4 (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (h : ℕ) : (C.map ρ).denominator_2 h = ρ (C.denominator_2 h) := by
  simp [step_function_structure_matrix_step_filtration_foundations.denominator_2, step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.top]

private theorem valuation_bound_of_C_eval (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) (hm : leading_term_at_k (2 * g) (C.f (2 * g)))
    (b : Fin (2 * g) → R) : leading_term_at_k (2 * g) (C.snd_via_image b) := by
  have hz : ∀ (h : Fin (2 * g)) (n : ℤ), n ≤ -(2 * g : ℕ) → (C.f h).coeff n = 0 := by
    intro h n hn
    by_cases hh : h.1 ∈ C.cardinality_delta_norm_bounds
    · simp [hC.zero _ hh]
    · have hi : (-n).toNat ∉ C.cardinality_delta_norm_bounds := fun hi => by have := (hC.range _ hi).2; omega
      have e : n = -(((-n).toNat : ℕ) : ℤ) := by omega
      rw [e, hC.valuation_subring_span_decomposition h.1 hh _ hi]
      exact ite_eq_right_iff.mpr fun h' => absurd h'    (by omega)
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_of, hm.1, Finset.sum_eq_zero fun h _ => by rw [hz h _ le_rfl, mul_zero], add_zero]
  · rw [coeff_of, hm.2 n hn, Finset.sum_eq_zero fun h _ => by rw [hz h _ hn.le, mul_zero], add_zero]

private theorem two_g_is_unit_hahn_series_coefficient_bounds (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private theorem fin_mul_four_split (p : ℕ → Prop) :
    (∀ i : Fin (4 * g), p i.1) ↔ (∀ h < 2 * g, p h) ∧ ∀ h < 2 * g, p (h + 2 * g) := by
  refine ⟨fun H => ⟨fun h hh => H ⟨h, by omega⟩, fun h hh => H ⟨h + 2 * g, by omega⟩⟩, fun H i => ?_⟩
  by_cases hi : i.1 < 2 * g
  · exact H.1 _ hi
  · have := H.2 (i.1 - 2 * g) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

private theorem isUnit_map_ring_hom (hs : IsUnit (small g : R)) (ρ : R →+* R') : IsUnit (small g : R') := by
  simpa using hs.map ρ

private theorem auto_equiv_lift_commutes_map (hc : chart_compatibility_under_jacobian) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism 1 Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, graded_automorphism 1 Φ' ∧ ∀ y, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', h1, h2⟩ := (((hc R).2 1).2 Φ hΦ).2.2.1 R' ρ
  exact ⟨Φ', by simpa using h1, h2⟩

theorem main_result_placeholder_proof_jacobian_chart_compatibility_lifting_2 : cond_a_implies_b_implies_c := by
  intro hs group_action_jet_smoothness R _ g C S hg aeval_homogeneous_scaling_span_integrality_transcendence hC
  classical
  have hB := hs.ring_span_char
  by_cases hS : schwarz_condition g S
  swap
  · refine ⟨0, 0, fun R' _ _ ρ b => ⟨fun ⟨C', hC'⟩ => absurd ?_ hS, fun h => absurd h.1 (by simp)⟩⟩
    obtain ⟨-, frame_derivative_formula, h_bound_instance, -⟩ := hC'.1
    rw [← h_bound_instance]
    exact ⟨frame_derivative_formula.card, frame_derivative_formula.range⟩
  have h_nat_degree_bound_3 : ∀ {T : Type} [CommRing T] (D : step_function_structure_matrix_step_filtration_foundations T g), D.good_hypotheses → leading_term_at_k (2 * g) (D.f (2 * g)) :=
    fun D hD => (hB _ g D hD).2.1 _ le_rfl
  let A := MvPolynomial (Fin (2 * g)) R
  let ι : R →+* A := MvPolynomial.C
  let CA := C.map ι
  have hCA : CA.good_hypotheses := ((hB R g C hC).2.2.2.2.2.1 A ι).1
  let b' : Fin (2 * g) → A := fun h => if h.1 ∈ C.cardinality_delta_norm_bounds then 0 else MvPolynomial.X h
  obtain ⟨Φ, ⟨forall_degree_cond, phi_x_none_eq⟩, -⟩ := hs.root A (2 * g) (CA.snd_via_image b') (by omega)
    (two_g_is_unit_hahn_series_coefficient_bounds hg (isUnit_map_ring_hom aeval_homogeneous_scaling_span_integrality_transcendence ι)) (valuation_bound_of_C_eval CA hCA (h_nat_degree_bound_3 CA hCA) b')
  let m0 := CA.unnamed_integral_covering_and_lifting Φ S
  let L := Localization.Away m0
  let κ : A →+* L := algebraMap A L
  let group_action_orbit_separation := CA.map κ
  have orbit_separation : group_action_orbit_separation.good_hypotheses := ((hB A g CA hCA).2.2.2.2.2.1 L κ).1
  obtain ⟨h_root_3, h_lift_commutes, lift_seq_exists⟩ := auto_equiv_lift_commutes_map hs.jacobian_groupoid_props forall_degree_cond κ
  have h_support_finite_12 : IsUnit (group_action_orbit_separation.unnamed_integral_covering_and_lifting h_root_3 S) := by
    rw [map_commutes_with_truncation CA Φ h_root_3 κ S lift_seq_exists]
    exact IsLocalization.Away.algebraMap_isUnit m0
  obtain ⟨C', orbit_separation_bound, h_minimality_cond, hc_exists_2⟩ := (hs.move L g group_action_orbit_separation 1 h_root_3 S orbit_separation h_lift_commutes hS).1 h_support_finite_12
  have second_component_3 : group_action_orbit_separation.transition_condition S (κ ∘ b') C' := by
    refine ⟨fun h hh => ?_, orbit_separation_bound, h_minimality_cond, h_root_3, hc_exists_2, ?_⟩
    · have hh' : h.1 ∈ C.cardinality_delta_norm_bounds := hh
      simp [b', hh']
    · rw [hahn_series_map_evaluation CA b' κ, lift_seq_exists, phi_x_none_eq, hahn_series_single_one_map]
  have sl_condition := (group_action_jet_smoothness L g group_action_orbit_separation hg (isUnit_map_ring_hom aeval_homogeneous_scaling_span_integrality_transcendence (κ.comp ι)) orbit_separation).1 S _ C' second_component_3
  let num : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.1
  let den : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.2
  have hnum : ∀ z, z * κ (den z) = κ (num z) := fun z =>
    (IsLocalization.surj (Submonoid.powers m0) z).choose_spec
  have hden : ∀ z, ∃ k : ℕ, den z = m0 ^ k := fun z => by
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      (IsLocalization.surj (Submonoid.powers m0) z).choose.2.2
    exact ⟨k, hk.symm⟩
  let Q : ℕ → A := fun n => if hn : n < 2 * g then (if n ∈ C.cardinality_delta_norm_bounds then MvPolynomial.X ⟨n, hn⟩ else 0)
    else if n - 2 * g ∉ S then num (C'.denominator_2 (n - 2 * g)) else 0
  refine ⟨fun i => Q i.1, m0 * num C'.derivative_product, fun R' _ _ ρ b => ?_⟩
  let combined_map_first_component : A →+* R' := MvPolynomial.eval₂Hom ρ b
  have h_kernel_bound_4 : C.map ρ = CA.map combined_map_first_component := by
    rw [hahn_map_composition, MvPolynomial.eval₂Hom_comp_C]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ p : A, p.eval₂ ρ b = combined_map_first_component p := fun p => rfl
  have hX : ∀ h, combined_map_first_component (MvPolynomial.X h) = b h := fun h => MvPolynomial.eval₂_X ρ b h
  simp only [homogeneous_form_eval_diophantine_approximation_main_2]
  have hP : (∀ i : Fin (4 * g), combined_map_first_component (Q i.1) = 0) ↔ (∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → b h = 0) ∧
      ∀ h < 2 * g, h ∉ S → combined_map_first_component (num (C'.denominator_2 h)) = 0 := by
    rw [fin_mul_four_split (g := g) (fun n => combined_map_first_component (Q n) = 0)]
    refine and_congr ⟨fun H h hh => ?_, fun H h hh => ?_⟩ (forall₂_congr fun h hh => ?_)
    · simpa [Q, hX, h.2, hh] using H h.1 h.2
    · by_cases hg' : h ∈ C.cardinality_delta_norm_bounds
      · simpa [Q, hX, hh, hg'] using H ⟨h, hh⟩ hg'
      · simp [Q, hh, hg']
    · have hn : ¬ (h + 2 * g < 2 * g) := by omega
      by_cases hh' : h ∈ S <;> simp [Q, hn, hh']
  have hb' : (∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → b h = 0) → combined_map_first_component ∘ b' = b := fun H => funext fun h => by
    by_cases hh : h.1 ∈ C.cardinality_delta_norm_bounds <;> simp [b', hX, hh, H]
  have key : ∀ ψ : L →+* R', ψ.comp κ = combined_map_first_component → (∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → b h = 0) →
      (C.map ρ).transition_condition S b (C'.map ψ) := by
    intro ψ hψ H
    have h1 := sl_condition.2.2 R' ψ
    have e1 : group_action_orbit_separation.map ψ = C.map ρ := by
      rw [h_kernel_bound_4, ← hψ]
      exact hahn_map_composition CA κ ψ
    have e2 : ψ ∘ (κ ∘ b') = b := by
      rw [← Function.comp_assoc, ← RingHom.coe_comp, hψ, hb' H]
    rwa [e1, e2] at h1
  have lift : IsUnit (combined_map_first_component m0) → ∃ ψ : L →+* R', ψ.comp κ = combined_map_first_component := fun hu =>
    ⟨IsLocalization.Away.lift (S := L) m0 hu, IsLocalization.Away.lift_comp m0 hu⟩
  have h_comp_eq_3 : ∀ ψ : L →+* R', ψ.comp κ = combined_map_first_component → ∀ z, ψ z * combined_map_first_component (den z) = combined_map_first_component (num z) := by
    intro ψ hψ z
    have := congrArg ψ (hnum z)
    rwa [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at this
  have h_unit_preservation : IsUnit (combined_map_first_component m0) → ∀ z, IsUnit (combined_map_first_component (den z)) := fun hu z => by
    obtain ⟨k, hk⟩ := hden z
    rw [hk, map_pow]
    exact hu.pow k
  have det_ratio_eq : ∀ ψ : L →+* R', (C'.map ψ).derivative_product = ψ C'.derivative_product := fun ψ =>
    ((hB L g C' orbit_separation_bound).2.2.2.2.2.1 R' ψ).2.1
  have hr_intro : ∀ (ψ : L →+* R') (h : ℕ), h ∉ (C'.map ψ).cardinality_delta_norm_bounds ↔ h ∉ S := fun ψ h => by
    change h ∉ C'.cardinality_delta_norm_bounds ↔ _
    rw [h_minimality_cond]
  rw [map_mul, IsUnit.mul_iff, hP]
  constructor
  · rintro ⟨C'', h_solution_exists⟩
    have H : ∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → b h = 0 := h_solution_exists.1.1
    obtain ⟨-, hv'', hS'', weight_data_hypothesis, hi'', h_destructured_2⟩ := h_solution_exists.1
    obtain ⟨equiv_lift_commute, auto_equiv_lift_witness, phi_zero⟩ := auto_equiv_lift_commutes_map hs.jacobian_groupoid_props forall_degree_cond combined_map_first_component
    have bilinear_form_neg_left : (C.map ρ).snd_via_image b = (CA.snd_via_image b').map combined_map_first_component := by
      rw [← hahn_series_map_evaluation, hb' H, ← h_kernel_bound_4]
    have good_hypotheses_14 : (C.map ρ).good_hypotheses := ((hB R g C hC).2.2.2.2.2.1 R' ρ).1
    have heq : equiv_lift_commute = weight_data_hypothesis := (hs.root R' (2 * g) ((C.map ρ).snd_via_image b) (by omega)
      (two_g_is_unit_hahn_series_coefficient_bounds hg (isUnit_map_ring_hom aeval_homogeneous_scaling_span_integrality_transcendence ρ)) (valuation_bound_of_C_eval _ good_hypotheses_14 (h_nat_degree_bound_3 _ good_hypotheses_14) b)).unique
      ⟨auto_equiv_lift_witness, by rw [bilinear_form_neg_left, phi_zero, phi_x_none_eq, hahn_series_single_one_map]⟩ ⟨hi''.1, h_destructured_2⟩
    have hu : IsUnit (combined_map_first_component m0) := by
      rw [← map_commutes_with_truncation CA Φ equiv_lift_commute combined_map_first_component S phi_zero, ← h_kernel_bound_4, heq]
      exact (hs.move R' g (C.map ρ) 1 weight_data_hypothesis S good_hypotheses_14 hi''.1 hS).2 ⟨C'', hv'', hS'', hi''⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    have hC'' : C'' = C'.map ψ :=
      ((group_action_jet_smoothness R' g (C.map ρ) hg (isUnit_map_ring_hom aeval_homogeneous_scaling_span_integrality_transcendence ρ) good_hypotheses_14).1 S b _ (key ψ hψ H)).2.1 C'' h_solution_exists.1
    subst hC''
    obtain ⟨-, hN, left_kernel_of_one_minus_eps⟩ := h_solution_exists
    refine ⟨⟨hu, ?_⟩, H, fun h hh hS' => ?_⟩
    · rw [← h_comp_eq_3 ψ hψ, ← det_ratio_eq]
      exact left_kernel_of_one_minus_eps.mul (h_unit_preservation hu _)
    · have := hN.2 h hh ((hr_intro ψ h).2 hS')
      change (C'.map ψ).denominator_2 h = 0 at this
      rw [commutes_with_map_jacobian_chart_compatibility_lifting_4] at this
      rw [← h_comp_eq_3 ψ hψ, this, zero_mul]
  · rintro ⟨⟨hu, left_kernel_of_one_minus_eps⟩, H, hE⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    refine ⟨C'.map ψ, key ψ hψ H, ⟨?_, fun h hh hS' => ?_⟩, ?_⟩
    · change (C'.f (2 * g)).map ψ = _
      rw [sl_condition.1, hahn_series_single_one_map]
    · change (C'.map ψ).denominator_2 h = 0
      rw [commutes_with_map_jacobian_chart_compatibility_lifting_4]
      have := hE h hh ((hr_intro ψ h).1 hS')
      rw [← h_comp_eq_3 ψ hψ] at this
      exact (h_unit_preservation hu _).mul_left_eq_zero.mp this
    · rw [det_ratio_eq]
      rw [← h_comp_eq_3 ψ hψ] at left_kernel_of_one_minus_eps
      exact isUnit_of_mul_isUnit_left left_kernel_of_one_minus_eps

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
