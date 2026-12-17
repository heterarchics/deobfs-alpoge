import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem unit_two_g_in_ring (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) hle)) hs

private theorem single_neg_k_is_order_k (k : ℕ) : leading_term_at_k k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem config_element_in_ring (C : step_function_structure_matrix_step_filtration_foundations R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem vector_construction_in_ring_jacobian_chart_compatibility_lifting (C : step_function_structure_matrix_step_filtration_foundations R g) {a : ℕ} (b : Fin a → R) : C.snd_via_image b ∈ C.ring :=
  add_mem (config_element_in_ring C a) (sum_mem fun h _ => subalgebra_closed_under_smul_from_base _ _ (config_element_in_ring C h))

private theorem automorphism_uniqueness (hL : chart_compatibility_under_jacobian) (hR : eval_polynomial_at_z) (hg : 0 < g)
    (hu : IsUnit ((2 * g : ℕ) : R)) {x : R⸨X⸩} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism 1 Φ) (hΨ : graded_automorphism 1 Ψ)
    (h_diff_at_2 : Φ x = single (-(2 * g : ℕ) : ℤ) 1) (h_frobenius_lift_2 : Ψ x = single (-(2 * g : ℕ) : ℤ) 1) : Φ = Ψ := by
  have hsymm : graded_automorphism 1⁻¹ Φ.symm := (((hL R).2 1).2 Φ hΦ).1
  have hΘ : graded_automorphism (1⁻¹ * 1) (Φ.symm.trans Ψ) := (((hL R).2 1⁻¹).2 Φ.symm hsymm).2.1 1 Ψ hΨ
  rw [inv_one, one_mul] at hΘ
  have hx : Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) = x := by rw [AlgEquiv.symm_apply_eq, h_diff_at_2]
  have h_sum_equals_theta : (Φ.symm.trans Ψ) (single (-(2 * g : ℕ) : ℤ) 1) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [AlgEquiv.trans_apply, hx, h_frobenius_lift_2]
  have h1 := (hR R (2 * g) (single (-(2 * g : ℕ) : ℤ) 1) (by omega) hu (single_neg_k_is_order_k _)).unique
    ⟨hΘ, h_sum_equals_theta⟩ ⟨(hL R).1, rfl⟩
  refine AlgEquiv.ext fun z => ?_
  have h2 := congrArg (fun e : R⸨X⸩ ≃ₐ[R] R⸨X⸩ => e (Φ z)) h1
  simpa using h2.symm

private theorem hahn_series_map_evaluation (C : step_function_structure_matrix_step_filtration_foundations R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).snd_via_image (ρ ∘ b) = (C.snd_via_image b).map ρ := by
  ext n
  simp [step_function_structure_matrix_step_filtration_foundations.snd_via_image, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.coeff_sum]

theorem main_to_unique_lift_implication : main_structure_implies_unique_lift := by
  intro hS R _ g C hg hs frame_derivative_formula
  have hu := unit_two_g_in_ring hg hs
  refine ⟨fun S b C' hst => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, hC', -, Φ, hiso, hΦ⟩ := hst
    have hmem : single (-(2 * g : ℕ) : ℤ) (1 : R) ∈ C'.ring := by
      rw [← hiso.2]
      exact Subalgebra.mem_map.2 ⟨C.snd_via_image b, vector_construction_in_ring_jacobian_chart_compatibility_lifting C b, hΦ⟩
    rw [(hS.ring_span_char R g C' hC').1 _ |>.1 hmem]
    rw [finsum_eq_single _ (2 * g) fun l hl => by
      rw [HahnSeries.coeff_single_of_ne (fun h => hl (by omega)), zero_smul]]
    simp
  · intro C'' h_cov
    obtain ⟨-, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨-, hC'', hS'', Ψ, h_psi, hΨ⟩ := h_cov
    have h_phi_eq := automorphism_uniqueness hS.jacobian_groupoid_props hS.root hg hu hiso.1 h_psi.1 hΦ hΨ
    refine (hS.ring_span_char R g C' hC').2.2.1 C'' hC'' (hS''.trans hS'.symm) ?_
    rw [← h_psi.2, ← hiso.2, h_phi_eq]
  · intro R' _ ρ
    obtain ⟨hb, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨Φ', diagonalize_cover_result, hcomm⟩ := (((hS.jacobian_groupoid_props R).2 1).2 Φ hiso.1).2.2.1 R' ρ
    have i1_heq_i2 := ((hS.ring_span_char R g C frame_derivative_formula).2.2.2.2.2.1 R' ρ).2.2.2.2 C' 1 Φ Φ' hC' hiso diagonalize_cover_result hcomm
    rw [map_one] at i1_heq_i2
    refine ⟨fun h hh => by simp [hb h hh], ((hS.ring_span_char R g C' hC').2.2.2.2.2.1 R' ρ).1, hS', Φ', i1_heq_i2, ?_⟩
    rw [hahn_series_map_evaluation, hcomm, hΦ]
    ext n
    simp [HahnSeries.coeff_single]
  · intro C' Φ hC' hiso hf
    have hmem : C'.f (2 * g) ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := by
      rw [hiso.2]
      exact config_element_in_ring C' _
    obtain ⟨x, hx, h_diff_at_2⟩ := Subalgebra.mem_map.1 hmem
    rw [hf] at h_diff_at_2
    replace h_diff_at_2 : Φ x = single (-(2 * g : ℕ) : ℤ) 1 := h_diff_at_2
    have hxs : x = Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) := by rw [AlgEquiv.eq_symm_apply]; exact h_diff_at_2
    have hsymm : graded_automorphism 1⁻¹ Φ.symm := (((hS.jacobian_groupoid_props R).2 1).2 Φ hiso.1).1
    obtain ⟨ideal_restriction_norm_bound, htop⟩ := hsymm (-(2 * g : ℕ) : ℤ) (single (-(2 * g : ℕ) : ℤ) 1) fun m hm => by
      rw [HahnSeries.coeff_single_of_ne hm.ne]
    rw [← hxs] at ideal_restriction_norm_bound htop
    simp only [inv_one, one_zpow, Units.val_one, HahnSeries.coeff_single_same, mul_one] at htop
    let b : Fin (2 * g) → R := fun h => if h.1 ∈ C.cardinality_delta_norm_bounds then 0 else x.coeff (-(h.1 : ℤ))
    have bilinear_form_neg_left : C.snd_via_image b = x := by
      have hsum := (hS.ring_span_char R g C frame_derivative_formula).1 x |>.1 hx
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (2 * g + 1)) _ (fun l hl => by
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hl'
        exact hl (by
          show x.coeff _ • C.f l = 0
          rw [ideal_restriction_norm_bound _ (by omega), zero_smul]))] at hsum
      rw [Finset.sum_range_succ, htop, one_smul, add_comm, ← Fin.sum_univ_eq_sum_range] at hsum
      rw [hsum, step_function_structure_matrix_step_filtration_foundations.snd_via_image]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : h.1 ∈ C.cardinality_delta_norm_bounds
      · simp [b, hh, frame_derivative_formula.zero _ hh]
      · simp [b, hh]
    refine ⟨b, ⟨fun h hh => by simp [b, hh], hC', rfl, Φ, hiso, ?_⟩, ?_⟩ <;> rw [bilinear_form_neg_left, h_diff_at_2]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
