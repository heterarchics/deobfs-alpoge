import Proofs.seminorm_closure_implications
import Proofs.hahn_series_base_change_3
import Proofs.power_series_basis_span
import Proofs.curve_point_valuation

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.valuation_bounds_and_coprime_identities
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

variable {R : Type} [CommRing R] {g : ℕ}

private theorem curve_f_j_coefficients_vanish_low {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [power_series_basis_span.coeff_negative_degree_of_basis hC (power_series_basis_span.not_in_basis_set_beyond_twice_g hC (by omega))]
  split_ifs with h
  · omega
  · rfl

private theorem valuation_bound_add_valuation_bounds_and_coprime_identities {k : ℕ} {x y : R⸨X⸩} (hx : leading_term_at_k k x) (hy : ∀ n ≤ -(k : ℤ), y.coeff n = 0) :
    leading_term_at_k k (x + y) :=
  ⟨by rw [HahnSeries.coeff_add, hx.1, hy _ le_rfl, add_zero],
   fun n hn => by rw [HahnSeries.coeff_add, hx.2 n hn, hy n hn.le, add_zero]⟩

private theorem valuation_bound_map {R' : Type} [CommRing R'] (ρ : R →+* R') {k : ℕ} {x : R⸨X⸩} (hx : leading_term_at_k k x) :
    leading_term_at_k k (x.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hx.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hx.2 n hn, map_zero]⟩

private theorem coprime_2g_2g_plus_1 (g : ℕ) : (2 * g).Coprime (2 * g + 1) := by
  have := (Nat.coprime_mul_right_add_right (2 * g) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul] at this

private theorem coprime_4g2_4g3 (g : ℕ) : (4 * g + 2).Coprime (4 * g + 3) := by
  have := (Nat.coprime_mul_right_add_right (4 * g + 2) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul, show 4 * g + 2 + 1 = 4 * g + 3 by omega] at this

private theorem coprime_k_13k_plus_1 (k : ℕ) : k.Coprime (13 * k + 1) :=
  (Nat.coprime_mul_right_add_right k 1 13).2 (Nat.coprime_one_right _)

private theorem difference_of_squares_2g (hg : 0 < g) : (2 * g - 1) * (2 * g + 1) = 4 * g ^ 2 - 1 := by
  have h1 : 1 ≤ 2 * g := by omega
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  zify [h1, h2]
  ring

private theorem four_g_sq_minus_one_pos (hg : 0 < g) : 0 < 4 * g ^ 2 - 1 := by
  have : 4 ≤ 4 * g ^ 2 := by nlinarith
  omega

private theorem bound_4g2_times_4g3_lt_13_4g2m1 (hg : 0 < g) : (4 * g + 2 - 1) * (4 * g + 3) < 13 * (4 * g ^ 2 - 1) + 1 := by
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  have h3 : 4 * g + 2 - 1 = 4 * g + 1 := by omega
  rw [h3]
  zify [h2]
  nlinarith

private theorem is_unit_4g_plus_2 (hu : IsUnit (small g : R)) : IsUnit (((4 * g + 2 : ℕ)) : R) := by
  have hd : 4 * g + 2 ∣ small g := Nat.dvd_factorial (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hu

theorem valuation_bound_of_C_eval {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {a : ℕ} (ha : 2 * g ≤ a) (b : Fin a → R) : leading_term_at_k a (C.snd_via_image b) := by
  unfold step_function_structure_matrix_step_filtration_foundations.snd_via_image
  refine valuation_bound_add_valuation_bounds_and_coprime_identities (power_series_basis_span.f_k_weierstrass hC ha) fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun h _ => by rw [HahnSeries.coeff_smul, curve_f_j_coefficients_vanish_low hC ha h.2 n hn, smul_zero]

theorem valuation_bound_pderiv_aeval (h_qexp_compat : coprime_interpolation_property) {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hg : 0 < g) {t : R}
    (ht : ((2 * g : ℕ) : R) * t = 1) (F₁ : MvPolynomial (Fin 2) R)
    (hF₁ : polynomial_coefficient_vanishing_integral_covering_and_lifting (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁) :
    leading_term_at_k (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) := by
  obtain ⟨-, cubic_diophantine_bound_for_helper_fn⟩ := h_qexp_compat R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_2g_2g_plus_1 g) (power_series_basis_span.f_k_weierstrass hC le_rfl) (power_series_basis_span.f_k_weierstrass hC (by omega))
  have := (cubic_diophantine_bound_for_helper_fn F₁ hF₁).2.1 t ht
  rwa [difference_of_squares_2g hg] at this

theorem valuation_bound_pderiv_aeval_plus_y (h_qexp_compat : coprime_interpolation_property) {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hg : 0 < g)
    (hu : IsUnit (small g : R)) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (F₂ : MvPolynomial (Fin 2) R)
    (hF₂ : polynomial_coefficient_vanishing_integral_covering_and_lifting (4 * g + 2) (4 * g + 3) (C.snd_via_image fun h => (b h : R)) (C.snd_via_image fun h => (b' h : R)) F₂)
    {y : R⸨X⸩} (hy : leading_term_at_k (4 * g ^ 2 - 1) y) :
    leading_term_at_k (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.snd_via_image fun h => (b h : R), C.snd_via_image fun h => (b' h : R)] (pderiv 1 F₂) +
      y * C.f (12 * (4 * g ^ 2 - 1) + 1)) := by
  obtain ⟨-, cubic_diophantine_bound_for_helper_fn⟩ := h_qexp_compat R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_4g2_4g3 g)
    (valuation_bound_of_C_eval hC (by omega) fun h => (b h : R)) (valuation_bound_of_C_eval hC (by omega) fun h => (b' h : R))
  have h4 := is_unit_4g_plus_2 hu
  have hm := (cubic_diophantine_bound_for_helper_fn F₂ hF₂).2.1 (↑h4.unit⁻¹ : R) h4.mul_val_inv
  set A := aeval ![C.snd_via_image fun h => (b h : R), C.snd_via_image fun h => (b' h : R)] (pderiv 1 F₂)
  have hlt := bound_4g2_times_4g3_lt_13_4g2m1 hg
  have hA : ∀ n ≤ -((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ), A.coeff n = 0 := by
    intro n hn
    have hA' : A = ((4 * g + 2 : ℕ) : R) • ((↑h4.unit⁻¹ : R) • A) := by rw [smul_smul, h4.mul_val_inv, one_smul]
    have hc : (((4 * g + 2 - 1) * (4 * g + 3) : ℕ) : ℤ) < ((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ) := by exact_mod_cast hlt
    rw [hA', HahnSeries.coeff_smul, hm.2 n (by omega), smul_zero]
  have hM : 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 := by
    have : 4 ≤ 4 * g ^ 2 := by nlinarith
    have : g ≤ g ^ 2 := by nlinarith
    omega
  have H_product_rule := power_series_basis_span.weierstrass_mul hy (power_series_basis_span.f_k_weierstrass hC hM)
  rw [show 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 by ring] at H_product_rule
  rw [add_comm A]
  exact valuation_bound_add_valuation_bounds_and_coprime_identities H_product_rule hA

theorem existence_of_solution_valuation_bounds_and_coprime_identities (h_qexp_compat : coprime_interpolation_property) {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) :
    ∃ d, C.chain_determinant_condition t b b' d := by
  obtain ⟨⟨F₁, hF₁, -⟩, -⟩ := h_qexp_compat R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_2g_2g_plus_1 g) (power_series_basis_span.f_k_weierstrass hC le_rfl) (power_series_basis_span.f_k_weierstrass hC (by omega))
  have hy := valuation_bound_pderiv_aeval h_qexp_compat hC hg ht F₁ hF₁
  obtain ⟨⟨F₂, hF₂, -⟩, -⟩ := h_qexp_compat R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_4g2_4g3 g)
    (valuation_bound_of_C_eval hC (by omega) fun h => (b h : R)) (valuation_bound_of_C_eval hC (by omega) fun h => (b' h : R))
  have hw := valuation_bound_pderiv_aeval_plus_y h_qexp_compat hC hg hu b b' F₂ hF₂ hy
  obtain ⟨⟨F₃, h_iterated_bounds, -⟩, -⟩ := h_qexp_compat R _ _ _ _ (four_g_sq_minus_one_pos hg) (by omega) (coprime_k_13k_plus_1 _) hy hw
  exact ⟨F₃.coeff 0, F₁, F₂, F₃, _, hF₁, hF₂, rfl, h_iterated_bounds, rfl⟩

theorem uniqueness_of_solution_valuation_bounds_and_coprime_identities (h_qexp_compat : coprime_interpolation_property) {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d d' : R}
    (hd : C.chain_determinant_condition t b b' d) (hd' : C.chain_determinant_condition t b b' d') : d = d' := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  obtain ⟨F₁', F₂', F₃', y', h₁', h₂', rfl, h₃', rfl⟩ := hd'
  obtain ⟨result_x, -⟩ := h_qexp_compat R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_2g_2g_plus_1 g) (power_series_basis_span.f_k_weierstrass hC le_rfl) (power_series_basis_span.f_k_weierstrass hC (by omega))
  obtain rfl := result_x.unique h₁' h₁
  obtain ⟨coprime_witness_2, -⟩ := h_qexp_compat R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_4g2_4g3 g)
    (valuation_bound_of_C_eval hC (by omega) fun h => (b h : R)) (valuation_bound_of_C_eval hC (by omega) fun h => (b' h : R))
  obtain rfl := coprime_witness_2.unique h₂' h₂
  have hy := valuation_bound_pderiv_aeval h_qexp_compat hC hg ht F₁' h₁
  obtain ⟨obtained_result_2, -⟩ := h_qexp_compat R _ _ _ _ (four_g_sq_minus_one_pos hg) (by omega) (coprime_k_13k_plus_1 _) hy
    (valuation_bound_pderiv_aeval_plus_y h_qexp_compat hC hg hu b b' F₂' h₂ hy)
  rw [obtained_result_2.unique h₃ h₃']

theorem solution_preserved_under_ring_map (h_qexp_compat : coprime_interpolation_property) {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R}
    (hd : C.chain_determinant_condition t b b' d) {R' : Type} [CommRing R'] (ρ : R →+* R') : (C.map ρ).chain_determinant_condition (ρ t) b b' (ρ d) := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  have hm₁ := power_series_basis_span.f_k_weierstrass hC (j := 2 * g) le_rfl
  have hm₂ := power_series_basis_span.f_k_weierstrass hC (j := 2 * g + 1) (by omega)
  have hb := valuation_bound_of_C_eval hC (show 2 * g ≤ 4 * g + 2 by omega) fun h => (b h : R)
  have hb' := valuation_bound_of_C_eval hC (show 2 * g ≤ 4 * g + 3 by omega) fun h => (b' h : R)
  obtain ⟨-, bound_exponent⟩ := h_qexp_compat R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) (coprime_2g_2g_plus_1 g) hm₁ hm₂
  obtain ⟨-, coprime_witness⟩ := h_qexp_compat R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_4g2_4g3 g) hb hb'
  have hy := valuation_bound_pderiv_aeval h_qexp_compat hC hg ht F₁ h₁
  have hw := valuation_bound_pderiv_aeval_plus_y h_qexp_compat hC hg hu b b' F₂ h₂ hy
  obtain ⟨-, coprime_result⟩ := h_qexp_compat R _ _ _ _ (four_g_sq_minus_one_pos hg) (by omega) (coprime_k_13k_plus_1 _) hy hw
  have bilinear_form_neg_left : ∀ {a : ℕ} (c : Fin a → ℕ), (C.map ρ).snd_via_image (fun h => (c h : R')) = (C.snd_via_image fun h => (c h : R)).map ρ := by
    intro a c
    rw [← BaseChange.hahn_series_map_ring_hom_apply_base_change_3]
    simp only [step_function_structure_matrix_step_filtration_foundations.snd_via_image, map_add, map_sum, BaseChange.hahn_series_map_ring_hom_apply_base_change_3, BaseChange.hahn_series_map_smul_base_change_3, map_natCast]
    rfl
  have hf : ∀ j, (C.map ρ).f j = (C.f j).map ρ := fun _ => rfl
  have second_component_5 : ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) =
      (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)).map ρ := by
    rw [BaseChange.hahn_series_map_smul_base_change_3, curve_point_valuation_bounds.aeval_two_vars_commutes_with_map, pderiv_map]
    rfl
  have h_eval_eq_14 : aeval ![(C.map ρ).snd_via_image fun h => (b h : R'), (C.map ρ).snd_via_image fun h => (b' h : R')] (pderiv 1 (map ρ F₂)) +
      ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) *
        (C.map ρ).f (12 * (4 * g ^ 2 - 1) + 1) =
      (aeval ![C.snd_via_image fun h => (b h : R), C.snd_via_image fun h => (b' h : R)] (pderiv 1 F₂) +
        t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)).map ρ := by
    rw [second_component_5, bilinear_form_neg_left, bilinear_form_neg_left, hf]
    simp only [← BaseChange.hahn_series_map_ring_hom_apply_base_change_3, map_add, map_mul]
    congr 1
    rw [show ∀ (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩), BaseChange.hahn_series_map_ring_hom_hahn_series_linear_maps ρ (aeval ![y, z] P) =
      aeval ![y.map ρ, z.map ρ] (map ρ P) from fun P y z => curve_point_valuation_bounds.aeval_two_vars_commutes_with_map ρ P y z, pderiv_map]
    rfl
  refine ⟨map ρ F₁, map ρ F₂, map ρ F₃, _, ?_, ?_, rfl, ?_, (coeff_map ρ F₃ 0).symm⟩
  · exact (bound_exponent F₁ h₁).1 R' ρ _ _ (valuation_bound_map ρ hm₁) (valuation_bound_map ρ hm₂) fun _ _ => ⟨rfl, rfl⟩
  · rw [bilinear_form_neg_left, bilinear_form_neg_left]
    exact (coprime_witness F₂ h₂).1 R' ρ _ _ (valuation_bound_map ρ hb) (valuation_bound_map ρ hb') fun _ _ => ⟨rfl, rfl⟩
  · rw [h_eval_eq_14, second_component_5]
    exact (coprime_result F₃ h₃).1 R' ρ _ _ (valuation_bound_map ρ hy) (valuation_bound_map ρ hw) fun _ _ => ⟨rfl, rfl⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.valuation_bounds_and_coprime_identities
