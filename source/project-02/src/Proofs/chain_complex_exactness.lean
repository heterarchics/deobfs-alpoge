import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.complex_exactness_coefficient_transfer

variable {R : Type} [CommRing R] {g : ℕ}

theorem f_l_vanishes_below_negative_l {C : step_function_structure_matrix_step_filtration_foundations R g} (hE : C.global_zeta_properties) (j : ℕ) {m : ℤ} (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [step_function_structure_matrix_step_filtration_foundations.c] using this

theorem f_k_weierstrass {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hE : C.global_zeta_properties) {j : ℕ} (hj : j ∉ C.cardinality_delta_norm_bounds) :
    leading_term_at_k j (C.f j) :=
  ⟨by simpa using hC.valuation_subring_span_decomposition j hj j hj, fun _ hm => f_l_vanishes_below_negative_l hE j hm⟩

theorem alg_equiv_preserves_truncation {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism 1 Φ) {n : ℤ} {y : R⸨X⸩}
    (hy : ∀ m < n, y.coeff m = 0) : (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = y.coeff n := by
  obtain ⟨h1, h2⟩ := hΦ n y hy
  exact ⟨h1, by simpa using h2⟩

private theorem complement_of_finset_is_infinite (C : step_function_structure_matrix_step_filtration_foundations R g) : (Set.ofPred (· ∉ C.cardinality_delta_norm_bounds)).Infinite := by
  have : Set.ofPred (· ∉ C.cardinality_delta_norm_bounds) = ((C.cardinality_delta_norm_bounds : Set ℕ))ᶜ := rfl
  rw [this]
  exact C.cardinality_delta_norm_bounds.finite_toSet.infinite_compl

theorem is_unit_complex_exactness_coefficient_transfer {C : step_function_structure_matrix_step_filtration_foundations R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.good_hypotheses) (hE : C.global_zeta_properties) (hΦ : graded_automorphism 1 Φ) :
    IsUnit (C.unnamed_integral_covering_and_lifting Φ C.cardinality_delta_norm_bounds) := by
  have hinf := complement_of_finset_is_infinite C
  have hmono := Nat.nth_strictMono hinf
  have hmem := Nat.nth_mem_of_infinite hinf
  unfold step_function_structure_matrix_step_filtration_foundations.unnamed_integral_covering_and_lifting
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_eq_one fun a _ => ?_]
    · exact isUnit_one
    simp only [Matrix.of_apply]
    have hm := f_k_weierstrass hC hE (hmem a)
    rw [(alg_equiv_preserves_truncation hΦ hm.2).2, hm.1]
  · intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [Matrix.of_apply]
    have hm := f_k_weierstrass hC hE (hmem a)
    have := hmono (Fin.lt_def.mp hab')
    exact (alg_equiv_preserves_truncation hΦ hm.2).1 _ (by omega)

theorem existence_of_decomposition_C_prime (hS : main_structure_prop) {C : step_function_structure_matrix_step_filtration_foundations R g} (hg : 0 < g) (h_j_bound_5 : IsUnit (small g : R))
    (hC : C.good_hypotheses) (hE : C.global_zeta_properties) (b : Fin (2 * g) → R) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → b h = 0) :
    ∃ C', C.transition_condition C.cardinality_delta_norm_bounds b C' := by
  have h2g : 2 * g ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range _ h).2; omega
  have hunit : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) h_j_bound_5
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hsum : ∀ m ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff m = 0 := by
    intro m hm'
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [HahnSeries.coeff_smul, f_l_vanishes_below_negative_l hE h (by have := h.isLt; omega), smul_zero]
  have hm := f_k_weierstrass hC hE h2g
  have h_nat_degree_bound_3 : leading_term_at_k (2 * g) (C.snd_via_image b) := by
    refine ⟨?_, fun m hm' => ?_⟩
    · simp only [step_function_structure_matrix_step_filtration_foundations.snd_via_image, HahnSeries.coeff_add, hsum _ le_rfl, hm.1, add_zero]
    · simp only [step_function_structure_matrix_step_filtration_foundations.snd_via_image, HahnSeries.coeff_add, hsum _ hm'.le, hm.2 m hm', add_zero]
  obtain ⟨Φ, ⟨hΦ, phi_x_none_eq⟩, -⟩ := hS.root R (2 * g) (C.snd_via_image b) (by omega) hunit h_nat_degree_bound_3
  have hcell : schwarz_condition g C.cardinality_delta_norm_bounds := ⟨hC.card, hC.range⟩
  obtain ⟨C', hC', hr_intro, hiso⟩ := (hS.move R g C 1 Φ C.cardinality_delta_norm_bounds hC hΦ hcell).mp (is_unit_complex_exactness_coefficient_transfer hC hE hΦ)
  exact ⟨C', hb, hC', hr_intro, Φ, hiso, phi_x_none_eq⟩

private theorem finsupp_sum_coeff_vanishes {F : ℕ → R⸨X⸩} {m : ℤ} (h : ∀ l, (F l).coeff m = 0) :
    (∑ᶠ l, F l).coeff m = 0 := by
  by_cases hf : (Function.support F).Finite
  · rw [finsum_eq_sum F hf, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun l _ => h l
  · rw [finsum_of_infinite_support hf]
    rfl

theorem exactness_transfers_between_complexes (hS : main_structure_prop) {C C' : step_function_structure_matrix_step_filtration_foundations R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.good_hypotheses) (hE : C.global_zeta_properties)
    (hC' : C'.good_hypotheses) (hr_intro : C'.cardinality_delta_norm_bounds = C.cardinality_delta_norm_bounds) (hΦ : C.matroid_isomorphism C' 1 Φ) : C'.global_zeta_properties := by
  intro j w hw
  by_cases hj : j ∈ C'.cardinality_delta_norm_bounds
  · simp [step_function_structure_matrix_step_filtration_foundations.c, hC'.zero j hj]
  have hmem : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
  rw [← hΦ.2] at hmem
  obtain ⟨z, hz, hzf⟩ := Subalgebra.mem_map.mp hmem
  have phi_eq_f : Φ z = C'.f j := hzf
  have exp_nilpotent_intertiner := ((hS.ring_span_char R g C hC).1 z).mp hz
  have step : ∀ k : ℕ, j < k → (∀ m < -(k : ℤ), z.coeff m = 0) → z.coeff (-(k : ℤ)) = 0 := by
    intro k hjk hQ
    by_cases hk : k ∈ C.cardinality_delta_norm_bounds
    · rw [exp_nilpotent_intertiner]
      refine finsupp_sum_coeff_vanishes fun l => ?_
      rw [HahnSeries.coeff_smul]
      rcases lt_trichotomy l k with hlk | rfl | hlk
      · rw [f_l_vanishes_below_negative_l hE l (by omega), smul_zero]
      · rw [hC.zero l hk, HahnSeries.coeff_zero, smul_zero]
      · rw [hQ _ (by omega), zero_smul]
    · have h1 := (alg_equiv_preserves_truncation hΦ.1 hQ).2
      have hkj : k ≠ j := by omega
      rw [phi_eq_f, hC'.valuation_subring_span_decomposition j hj k (by rwa [hr_intro])] at h1
      simp only [hkj, ↓reduceIte] at h1
      exact h1.symm
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ m < -(K : ℤ), z.coeff m = 0 :=
    ⟨(-z.order).toNat, fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  have down : ∀ d k : ℕ, j ≤ k → K ≤ k + d → ∀ m < -(k : ℤ), z.coeff m = 0 := by
    intro d
    induction d with
    | zero => intro k _ hk m hm; exact hK m (by omega)
    | succ d ih =>
      intro k hjk hk m hm
      have hQ := ih (k + 1) (by omega) (by omega)
      by_cases hm' : m < -((k + 1 : ℕ) : ℤ)
      · exact hQ m hm'
      · have : m = -((k + 1 : ℕ) : ℤ) := by omega
        rw [this]
        exact step (k + 1) (by omega) hQ
  have key := down K j le_rfl (by omega)
  show (C'.f j).coeff (w - j) = 0
  rw [← phi_eq_f]
  exact (alg_equiv_preserves_truncation hΦ.1 key).1 _ (by omega)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.complex_exactness_coefficient_transfer
