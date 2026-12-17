import Proofs.eighth_power_conjecture_variants
import Proofs.descent_frame_reduction

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

namespace valuation_invariance_scaling
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem valuation_sup_on_support_equals_finset (w : Valuation F Γ) (P : Polynomial K) (S : Finset ℕ) (hS : ∀ n ∉ S, P.coeff n = 0) :
    P.support.sup (fun n => w (ι (P.coeff n))) = S.sup (fun n => w (ι (P.coeff n))) := by
  apply le_antisymm
  · refine Finset.sup_le fun n hn => Finset.le_sup (f := fun n => w (ι (P.coeff n))) ?_
    by_contra h
    exact (Polynomial.mem_support_iff.1 hn) (hS n h)
  · refine Finset.sup_le fun n _ => ?_
    by_cases h : P.coeff n = 0
    · simp [h]
    · exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Polynomial.mem_support_iff.2 h)

theorem valuation_one_on_special_set {t : F} {w : Valuation F Γ} (hw : w ∈ height_bound_system K t) : w t = 1 := by
  have := hw.2 Polynomial.X
  simpa using this

theorem special_set_subset_inverse (t : F) : height_bound_system K t ⊆ height_bound_system K t⁻¹ := by
  intro w hw
  refine ⟨hw.1, fun P => ?_⟩
  have ht := valuation_one_on_special_set hw
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  letI := invertibleOfNonzero (inv_ne_zero t0)
  have e := Polynomial.eval₂_reverse_mul_pow (algebraMap K F) t⁻¹ P
  rw [invOf_eq_inv, inv_inv] at e
  rw [Polynomial.aeval_def, ← e, map_mul, map_pow, map_inv₀, ht, inv_one, one_pow, mul_one,
    ← Polynomial.aeval_def, hw.2 P.reverse]
  have hd : ∀ n ∉ Finset.range (P.natDegree + 1), P.coeff n = 0 := fun n hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)
  have hr : ∀ n ∉ Finset.range (P.natDegree + 1), P.reverse.coeff n = 0 := fun n hn => by
    simp at hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [valuation_sup_on_support_equals_finset w _ _ hr, valuation_sup_on_support_equals_finset w _ _ hd]
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hn']
    exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Finset.mem_range.2 (by omega))
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    have : P.coeff n = P.reverse.coeff (P.natDegree - n) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn']
    rw [this]
    exact Finset.le_sup (f := fun n => w (ι (P.reverse.coeff n))) (Finset.mem_range.2 (by omega))

theorem special_set_eq_inverse (t : F) : height_bound_system K t⁻¹ = height_bound_system K t :=
  Set.Subset.antisymm (by simpa using special_set_subset_inverse (K := K) t⁻¹) (special_set_subset_inverse t)

theorem valuation_div_power_invariance {t : F} {w : Valuation F Γ} (hw : w ∈ height_bound_system K t) (g : F) (n : ℕ) : w (g / t ^ n) = w g := by
  rw [map_div₀, map_pow, valuation_one_on_special_set hw, one_pow, div_one]

theorem alg_ev_map {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : Le K t⁻¹ g' r ↔ Le K t g r := by
  unfold Le
  rw [special_set_eq_inverse]
  constructor <;> intro H w hw c hc
  · have := H w hw c hc
    rwa [e, valuation_div_power_invariance hw] at this
  · rw [e, valuation_div_power_invariance hw]
    exact H w hw c hc

theorem equiv_div_power {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : Lt_relation K t⁻¹ g' r ↔ Lt_relation K t g r :=
  exists_congr fun r' => and_congr_right fun _ => alg_ev_map n e r'

theorem le_neg_symmetry {t g : F} {r : ℝ} : Le K t (-g) r ↔ Le K t g r := by
  unfold Le
  simp only [Valuation.map_neg]

def sign_of_bool : Fin 4 → Fin 4 := ![2, 3, 0, 1]
theorem cyclic_shift_by_two_at_zero : sign_of_bool 0 = 2 := rfl
theorem cyclic_shift_by_two_at_one : sign_of_bool 1 = 3 := rfl
theorem cyclic_shift_by_two_at_two : sign_of_bool 2 = 0 := rfl
theorem cyclic_shift_by_two_at_three : sign_of_bool 3 = 1 := rfl
theorem perm_injective : ∀ i j : Fin 4, i ≠ j → sign_of_bool i ≠ sign_of_bool j := by decide

def scaled_tuple (a : Fin 4 → F) : Fin 4 → F := fun k => a (sign_of_bool k) / a 1

theorem quotient_wronskian_scaling (D : Derivation K F F) (b : Fin 4 → F) {s : F} (hs : s ≠ 0) (i j : Fin 4) :
    pairwise_wronskian D (fun k => b k / s) i j = pairwise_wronskian D b i j / s ^ 2 := by
  have hd : ∀ x, D (x / s) = (D x - x / s * D s) / s := fun x => by
    have e : D x = D (x / s * s) := by rw [div_mul_cancel₀ x hs]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e
    rw [eq_div_iff hs]
    linear_combination -e
  simp only [pairwise_wronskian, hd]
  field_simp
  ring

section
variable [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem scaled_tuple_first_eq_inverse (hs : mirror_pair_structure D a la) : scaled_tuple a 1 = (a 1)⁻¹ := by
  simp only [scaled_tuple, cyclic_shift_by_two_at_one, hs.one, one_div]

theorem scaled_tuple_component_formula (i : Fin 4) : scaled_tuple a i = a (sign_of_bool i) / a 1 ^ 1 := by rw [pow_one]; rfl

theorem wronskian_of_scaled_tuple (hs : mirror_pair_structure D a la) (i j : Fin 4) :
    matrix_entry_ratio D (scaled_tuple a) (-la) i j = -matrix_entry_ratio D a la (sign_of_bool i) (sign_of_bool j) / a 1 ^ 2 := by
  simp only [matrix_entry_ratio]
  rw [show scaled_tuple a = (fun k => a (sign_of_bool k) / a 1) from rfl, quotient_wronskian_scaling D _ (hs.constrained_kernel_image_submodule.ne 1)]
  show pairwise_wronskian D a (sign_of_bool j) (sign_of_bool i) / a 1 ^ 2 / ι (-la) = -(pairwise_wronskian D a (sign_of_bool j) (sign_of_bool i) / ι la) / a 1 ^ 2
  rw [map_neg, div_neg]
  ring

theorem scaled_tuple_is_solution (hs : mirror_pair_structure D a la) : mirror_pair_structure D (scaled_tuple a) (-la) := by
  have a1 := hs.constrained_kernel_image_submodule.ne 1
  have opaque_ten_hypothesis_implication_chain : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.constrained_kernel_image_submodule.eq
  have z_sub_x_ne_zero : ∀ x : F, (x / a 1) ^ 8 = x ^ 8 * (a 1 ^ 8)⁻¹ := fun x => by rw [div_pow, div_eq_mul_inv]
  refine ⟨hs.flow, hs.to_multilinear_map, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, neg_ne_zero.2 hs.ne, ?_, ?_⟩
  · simp only [scaled_tuple, cyclic_shift_by_two_at_zero, cyclic_shift_by_two_at_one, cyclic_shift_by_two_at_two, cyclic_shift_by_two_at_three, hs.one, z_sub_x_ne_zero]
    linear_combination (-(a 1 ^ 8)⁻¹) * opaque_ten_hypothesis_implication_chain
  · intro i
    exact div_ne_zero (hs.constrained_kernel_image_submodule.ne _) a1
  · intro h
    simp only [scaled_tuple, cyclic_shift_by_two_at_zero, cyclic_shift_by_two_at_one, hs.one, z_sub_x_ne_zero] at h
    have h' := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h
    exact hs.constrained_kernel_image_submodule.off.1 (by linear_combination opaque_ten_hypothesis_implication_chain + h')
  · intro h
    simp only [scaled_tuple, cyclic_shift_by_two_at_zero, cyclic_shift_by_two_at_two, z_sub_x_ne_zero] at h
    exact hs.constrained_kernel_image_submodule.off.2.1 (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h).symm
  · intro h
    simp only [scaled_tuple, cyclic_shift_by_two_at_zero, cyclic_shift_by_two_at_three, z_sub_x_ne_zero, ← add_mul] at h
    have h' := (mul_eq_zero.1 h).resolve_right (inv_ne_zero (pow_ne_zero 8 a1))
    apply hs.constrained_kernel_image_submodule.off.2.2
    rw [hs.one]
    linear_combination opaque_ten_hypothesis_implication_chain + h'
  · intro i j hij
    rw [show scaled_tuple a = (fun k => a (sign_of_bool k) / a 1) from rfl, quotient_wronskian_scaling D _ a1]
    exact div_ne_zero (hs.constrained_kernel_image_submodule.coprime_quadruple_derivative_nonzero _ _ (perm_injective i j hij)) (pow_ne_zero 2 a1)
  · intro u hu i j hij
    have hm : ∀ k, u (scaled_tuple a k) = u (a (sign_of_bool k)) * (u (a 1))⁻¹ := fun k => by
      rw [show scaled_tuple a k = a (sign_of_bool k) / a 1 from rfl, map_div₀, div_eq_mul_inv]
    have H := hs.def_ultrafilter_limit_independence u hu (sign_of_bool i) (sign_of_bool j) (perm_injective i j hij)
    unfold derivation_valuation_complex.norm_sup at H ⊢
    simp only [hm]
    refine le_antisymm (max_le (Finset.le_sup (f := fun k => u (a (sign_of_bool k)) * (u (a 1))⁻¹) (Finset.mem_univ i))
      (Finset.le_sup (f := fun k => u (a (sign_of_bool k)) * (u (a 1))⁻¹) (Finset.mem_univ j))) (Finset.sup_le fun k _ => ?_)
    have hk : u (a (sign_of_bool k)) ≤ max (u (a (sign_of_bool i))) (u (a (sign_of_bool j))) :=
      (Finset.le_sup (f := fun k => u (a k)) (Finset.mem_univ (sign_of_bool k))).trans_eq H.symm
    rcases le_max_iff.1 hk with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · exact le_max_of_le_right (mul_le_mul_left h _)
  · simp only [scaled_tuple, cyclic_shift_by_two_at_three]
    exact div_self a1
  · intro i j
    rw [scaled_tuple_first_eq_inverse hs]
    refine ⟨(alg_ev_map 1 (scaled_tuple_component_formula i) 1).2 (hs.le (sign_of_bool i) (sign_of_bool j)).1, ?_⟩
    rw [alg_ev_map 2 (wronskian_of_scaled_tuple hs i j) 1, le_neg_symmetry]
    exact (hs.le _ _).2
  · rw [scaled_tuple_first_eq_inverse hs, equiv_div_power 2 (g := matrix_entry_ratio D a la 0 2 - a 0 * a 2) ?_ 1]
    · exact hs.speed
    · rw [wronskian_of_scaled_tuple hs]
      simp only [scaled_tuple, cyclic_shift_by_two_at_zero, cyclic_shift_by_two_at_two, matrix_entry_ratio, pairwise_wronskian]
      ring

theorem first_component_transcendental (hs : mirror_pair_structure D a la) : Transcendental K (a 1) := by
  intro h
  obtain ⟨c, hc⟩ := hs.to_multilinear_map.2 _ h
  apply hs.constrained_kernel_image_submodule.coprime_quadruple_derivative_nonzero 1 3 (by decide)
  simp [pairwise_wronskian, hs.one, ← hc]

theorem main_conclusion_valuation_invariance_scaling (hSp : approximation_lower_bounds) (h_surj_3 : conjecture_variant) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : integral_section_main D) (hs : mirror_pair_structure D a la) :
    valuation_compatibility_state_machine_expansion D a la :=
  ⟨hs, hSp K F D a la h2 hs.to_multilinear_map (first_component_transcendental hs), h_surj_3 K F D a la h2 hwi hs⟩

theorem of_scaled_tuple_valuation_invariance_scaling_2 (hs : mirror_pair_structure D a la) : element_a2_minus_one (scaled_tuple a) = element_a0_minus_a1 a / a 1 ^ 1 := by
  have a1 := hs.constrained_kernel_image_submodule.ne 1
  simp only [element_a2_minus_one, element_a0_minus_a1, scaled_tuple, cyclic_shift_by_two_at_two]
  field_simp <;> ring

theorem of_scaled_tuple_valuation_invariance_scaling_3 (hs : mirror_pair_structure D a la) : element_a0_minus_a1 (scaled_tuple a) = element_a2_minus_one a / a 1 ^ 1 := by
  simp only [element_a2_minus_one, element_a0_minus_a1, scaled_tuple, cyclic_shift_by_two_at_zero, cyclic_shift_by_two_at_one, hs.one]
  ring

theorem invariant_under_scaling_valuation_invariance_scaling_2 (hs : mirror_pair_structure D a la) : le_bound_one_quarter K (scaled_tuple a) ↔ le_bound_one_quarter K a := by
  unfold le_bound_one_quarter
  rw [scaled_tuple_first_eq_inverse hs, alg_ev_map 1 (of_scaled_tuple_valuation_invariance_scaling_2 hs), alg_ev_map 1 (of_scaled_tuple_valuation_invariance_scaling_3 hs)]
  exact and_comm

theorem invariant_under_scaling_valuation_invariance_scaling_3 (hs : mirror_pair_structure D a la) : circuit_complexity_encoding K (scaled_tuple a) ↔ circuit_complexity_encoding K a := by
  unfold circuit_complexity_encoding
  rw [scaled_tuple_first_eq_inverse hs, equiv_div_power 1 (of_scaled_tuple_valuation_invariance_scaling_2 hs), equiv_div_power 1 (of_scaled_tuple_valuation_invariance_scaling_3 hs)]
  exact and_comm

theorem invariant_under_scaling_valuation_invariance_scaling_4 (hs : mirror_pair_structure D a la) (v : K) : structure_equivalence_section_bundle_quotient K (scaled_tuple a) v ↔ structure_equivalence_section_bundle_quotient K a v := by
  have a1 := hs.constrained_kernel_image_submodule.ne 1
  have e1 : element_a2_minus_one (scaled_tuple a) - ι v * (1 + (a 1)⁻¹) = (element_a0_minus_a1 a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [element_a2_minus_one, element_a0_minus_a1, scaled_tuple, cyclic_shift_by_two_at_two]
    field_simp <;> ring
  have e2 : element_a0_minus_a1 (scaled_tuple a) - ι v * (1 + (a 1)⁻¹) = (element_a2_minus_one a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [element_a2_minus_one, element_a0_minus_a1, scaled_tuple, cyclic_shift_by_two_at_zero, cyclic_shift_by_two_at_one, hs.one]
    field_simp <;> ring
  unfold structure_equivalence_section_bundle_quotient
  rw [scaled_tuple_first_eq_inverse hs, equiv_div_power 1 e1, equiv_div_power 1 e2]
  exact and_comm

theorem invariant_under_scaling_valuation_invariance_scaling_5 (hs : mirror_pair_structure D a la) : good_hypothesis K (scaled_tuple a) ↔ good_hypothesis K a := by
  unfold good_hypothesis
  simp only [invariant_under_scaling_valuation_invariance_scaling_4 hs]

theorem transfer_under_scaling (hs : mirror_pair_structure D a la) {r : ℝ} (h : gowers_sphere_energy_bounds K (scaled_tuple a 1) (scaled_tuple a 0) (scaled_tuple a 1) (scaled_tuple a 2) r) :
    gowers_sphere_energy_bounds K (a 1) (a 2) 1 (a 0 * a 1) r := by
  have a1 := hs.constrained_kernel_image_submodule.ne 1
  obtain ⟨k, c, hk, hc, h⟩ := h
  refine ⟨k, c, hk, hc, ?_⟩
  rw [scaled_tuple_first_eq_inverse hs] at h
  refine (alg_ev_map 2 ?_ r).1 h
  simp only [scaled_tuple, cyclic_shift_by_two_at_zero, cyclic_shift_by_two_at_two]
  field_simp <;> ring

theorem nonvanishing_implies_not_special (h2 : ‖(2 : K)‖ = 1 / 2) (hR : valuation_compatibility_state_machine_expansion D a la) : good_hypothesis K a → ¬ le_bound_one_quarter K a := by
  rintro ⟨v, boolean_component_weight, -, ⟨r', hr', hle⟩, -⟩ ⟨hd, -⟩
  haveI := hR.field_is
  obtain ⟨Φ, -⟩ := hR.param_matrix ∅ Set.finite_empty
  have hw := Φ.iterated_derivation_evaluation Φ.root
  have hl : pair_lift_map (1 / 4) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  obtain ⟨c, hc1, norm_inv_two_complex_le_one⟩ := exists_element_with_norm_in_interval h2 (max_lt (hr'.trans_eq boolean_component_weight) hl)
  have e1 := hle _ hw c ((le_max_left _ _).trans hc1)
  have e2 := hd _ hw c ((le_max_right _ _).trans hc1)
  have h1 : (Φ.S Φ.root).base_valuation (ι (1 : K)) = 1 := by simp
  have omega_matrix_def : (Φ.S Φ.root).base_valuation (ι c) < 1 := by
    refine lt_of_not_ge fun h => ?_
    have := (hw.1 1 c).1 (by rw [h1]; exact h)
    rw [norm_one] at this
    linarith
  have index_map_apply : (Φ.S Φ.root).base_valuation (ι v) = 1 := by
    rw [← h1]
    exact le_antisymm ((hw.1 v 1).2 (by rw [boolean_component_weight, norm_one])) ((hw.1 1 v).2 (by rw [boolean_component_weight, norm_one]))
  have wl : 1 ≤ (Φ.S Φ.root).base_valuation (1 + a 1) := by
    have := Φ.tail_span Φ.root (-1)
    rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at this
  have := Valuation.map_sub_le _ e2 e1
  rw [sub_sub_cancel, map_mul, index_map_apply, one_mul] at this
  exact absurd (wl.trans this) (not_le.2 omega_matrix_def)
end

theorem main_result_special_solution [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {D : Derivation K F F} {a : Fin 4 → F} {la : K}
    (hSp : approximation_lower_bounds) (h_surj_3 : conjecture_variant) (h_identity_fixes_period : One) (aux_combined : paired_orthogonality) (not_pow_divides : eventually_rat_approximation_pow4)
    (h_level2_nonvanishing : single_map_equivalence_data) (h_jacobian_comp : diophantine_height_bounds) (finite_pow_swap : final_witness) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : integral_section_main D)
    (hs : mirror_pair_structure D a la) (hg : good_hypothesis K a ∨ circuit_complexity_encoding K a ∧ support_function_maximizer_membership K a) : eighth_power_decomposition (closure_set a) := by
  have hR := main_conclusion_valuation_invariance_scaling hSp h_surj_3 h2 hwi hs
  have quadratic_fourier_bound := main_conclusion_valuation_invariance_scaling hSp h_surj_3 h2 hwi (scaled_tuple_is_solution hs)
  have hnd : ¬ le_bound_one_quarter K a := by
    rcases hg with g | ⟨-, f⟩
    · exact nonvanishing_implies_not_special h2 hR g
    · exact not_pow_divides K F D a la h2 hR f
  have hgd : good_hypothesis K a ∨ circuit_complexity_encoding K a := hg.imp id And.left
  have hF := h_identity_fixes_period K F D a la h2 hR hgd hnd
  obtain ⟨hC, hQ⟩ := aux_combined K F D a la h2 hR hF
  have h_measurable := h_identity_fixes_period K F D (scaled_tuple a) (-la) h2 quadratic_fourier_bound (by rwa [invariant_under_scaling_valuation_invariance_scaling_5 hs, invariant_under_scaling_valuation_invariance_scaling_3 hs]) (by rwa [invariant_under_scaling_valuation_invariance_scaling_2 hs])
  obtain ⟨-, h_witness_exists⟩ := aux_combined K F D (scaled_tuple a) (-la) h2 quadratic_fourier_bound h_measurable
  have hN : witt_congruence_pair K a (pair_lift_map (1 / 2)) := ⟨hQ, transfer_under_scaling hs h_witness_exists⟩
  obtain ⟨r, hr, term_anbrpi⟩ := h_level2_nonvanishing K F D a la h2 hR hC hN
  exact finite_pow_swap K F D a la h2 hR hC (h_jacobian_comp K F D a la h2 hR hC r hr term_anbrpi)

theorem perm_scale_invariance {R : Type} [Field R] {u v : Fin 4 → R} (τ : Equiv.Perm (Fin 4)) (μ : R) (hμ : μ ≠ 0)
    (h : ∀ k, u k = μ ^ 8 * v (τ k)) : eighth_power_decomposition u → eighth_power_decomposition v := by
  rintro ⟨σ, α, A, B, C, E, hα, h0, h1, h2, h3, e1, e2⟩
  have chart_existence : μ ^ 8 ≠ 0 := pow_ne_zero 8 hμ
  refine ⟨σ.trans τ, α, A / μ, B / μ, C / μ, E / μ, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, h0, h, Equiv.trans_apply, mul_div_cancel_left₀ _ chart_existence]
  · rw [div_pow, h1, h, Equiv.trans_apply, mul_div_cancel_left₀ _ chart_existence]
  · rw [div_pow, h2, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ chart_existence]
  · rw [div_pow, h3, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ chart_existence]
  · calc (A / μ) ^ 2 + (B / μ) ^ 2 = (A ^ 2 + B ^ 2) / μ ^ 2 := by ring
      _ = α * (C / μ) * (E / μ) := by rw [e1]; ring
  · calc (C / μ) ^ 2 + (E / μ) ^ 2 = (C ^ 2 + E ^ 2) / μ ^ 2 := by ring
      _ = α * (A / μ) * (B / μ) := by rw [e2]; ring

theorem ratio_reduction {D : Derivation K F F} {ζ : K} (hζ : ζ ^ 8 = -1) {a : Fin 4 → F} (hs : valuation_family_main_theorem.sub_equiv_inductive D a) (i : Fin 3) :
    eighth_power_decomposition (closure_set fun j => valuation_family_main_theorem.flat_case_split (ι ζ) i a j / valuation_family_main_theorem.flat_case_split (ι ζ) i a 3) → eighth_power_decomposition (closure_set a) := by
  have iota_pow_eight : (ι ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have z0 : ι ζ ≠ 0 := by
    intro h
    rw [h] at iota_pow_eight
    norm_num at iota_pow_eight
  have a0 := hs.ne
  have a1 := hs.ne 1
  have a3 := hs.ne 3
  fin_cases i
  · refine perm_scale_invariance 1 (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [closure_set, valuation_family_main_theorem.flat_case_split, a3] <;> field_simp
  · refine perm_scale_invariance (Equiv.swap 1 2) (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [closure_set, valuation_family_main_theorem.flat_case_split, a3, Equiv.swap_apply_of_ne_of_ne] <;> field_simp
  · refine perm_scale_invariance (Equiv.swap 1 3) (ι ζ / a 1) (div_ne_zero z0 a1) fun k => ?_
    fin_cases k <;> simp [closure_set, valuation_family_main_theorem.flat_case_split, a1, z0, div_pow, mul_pow, iota_pow_eight, Equiv.swap_apply_of_ne_of_ne] <;>
      field_simp <;> ring
end valuation_invariance_scaling

theorem trivial_consequence_main_chain : main_chain := by
  intro hSp h_surj_3 hSt h_identity_fixes_period aux_combined not_pow_divides h_level2_nonvanishing h_jacobian_comp finite_pow_swap K F _ _ _ _ _ _ D a _ h2 hfl hcu hwi h_solution_exists
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 8)
  obtain ⟨i, la, h⟩ := hSt K F D a ζ h2 hζ hfl hcu hwi h_solution_exists
  dsimp only at h
  exact valuation_invariance_scaling.ratio_reduction hζ h_solution_exists i (valuation_invariance_scaling.main_result_special_solution hSp h_surj_3 h_identity_fixes_period aux_combined not_pow_divides h_level2_nonvanishing h_jacobian_comp finite_pow_swap h2 hwi h.1 h.2)

end bounded_height_framework.valuation_derivation_core
