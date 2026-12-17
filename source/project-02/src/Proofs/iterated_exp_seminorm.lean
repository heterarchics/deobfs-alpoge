import Proofs.seminorm_closure_implications
import Proofs.ex_iterate_growth_bounds
import Proofs.coprime_valuation_curve_bounds
import Proofs.hahn_series_base_change_3

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.iterated_exp_seminorm_bounds
open coefficient_bundle
open HahnSeries (single)

variable {g : ℕ}

section Norms

variable {A : Type} [CommRing A]

private theorem iterate_iterate_eq_add (k m : ℕ) : ex^[k] (ex^[m] g) = ex^[k + m] g :=
  (Function.iterate_add_apply ex k m g).symm

private theorem iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 {k k' : ℕ} (h : k ≤ k') : ex^[k] g ≤ ex^[k'] g :=
  ex_iterate_growth_bounds.iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g h

private theorem le_iterated_ex_hahn_series_coefficients_and_embeddings_3 {k : ℕ} (hk : 2 ≤ k) : 4 * g + 2 ≤ ex^[k] g ∧ (4 * g + 2) ^ 2 ≤ ex^[k] g ∧
    6 ≤ ex^[k] g := by
  have z_sub_x_ne_zero := ex_iterate_growth_bounds.iterate_ex_growth_bound g hk
  have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 ≤ (4 * g + 2) ^ 2 := by nlinarith
  omega

private theorem linear_bound_by_exp {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem ring_seminorm_nat_cast_le_iterated_exp_seminorm_bounds (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : A) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : A) + 1) ≤ ν (k : A) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem nth_nonmember_bounded {C : step_function_structure_matrix_step_filtration_foundations A g} (hC : C.good_hypotheses) {a : ℕ} (ha : a < g) :
    Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a < 2 * g := by
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  have hsub : C.cardinality_delta_norm_bounds ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (hC.range i hi).2
  have hf : (Finset.range (2 * g)).filter (· ∉ C.cardinality_delta_norm_bounds) = Finset.range (2 * g) \ C.cardinality_delta_norm_bounds := by
    ext i; simp
  rw [hf, Finset.card_sdiff_of_subset hsub, Finset.card_range, hC.card]
  omega

private theorem coeff_bound_under_isomorphism (computable_height_bound_3 : seminorm_closure_properties) (compound_implication_three_2 : automorphism_norm_transfer) (ν : RingSeminorm A) (hν : ν 1 ≤ 1)
    (hg : 0 < g) {C : step_function_structure_matrix_step_filtration_foundations A g} {t : A} (ht : (small g : A) * t = 1) (h_norm_t_le_two : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, bounded_by_m ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : graded_automorphism 1 Φ) (phi_x_none_eq : Φ (C.snd_via_image b) = single (-(2 * g : ℕ) : ℤ) 1) :
    ∀ j ≤ 4 * g + 1, bounded_by_m ν (ex^[100 * g + 47] g) (Φ (C.f j)) := by
  have f_is_additive := computable_height_bound_3 A ν hν
  obtain ⟨s, hs⟩ : ∃ s, s = ex^[100 * g + 40] g := ⟨_, rfl⟩
  have h_dual_pair_2 : 6 ≤ s := hs ▸ (le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (by omega)).2.2
  have h_le_s : 4 * g + 2 ≤ s := hs ▸ (le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (by omega)).1
  have hmono : ∀ y : A⸨X⸩, ∀ k k' : ℕ, bounded_by_m ν k y → k ≤ k' → bounded_by_m ν k' y := fun y k k' h hk =>
    (f_is_additive.2.1 k y h).1 k' hk
  have hf' : ∀ j ≤ 4 * g + 1, bounded_by_m ν s (C.f j) := fun j hj =>
    hmono _ _ _ (hf j) (by rw [hs]; exact iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 (k := 20 * (g + j + 1)) (k' := 100 * g + 40) (by omega))
  have two_le : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ 2 ^ k := fun k hk => by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have log_height_bound : ∀ h ∈ (Finset.univ : Finset (Fin (2 * g))), bounded_by_m ν (2 * s) (b h • C.f h) := fun h _ =>
    (f_is_additive.2.1 s _ (hf' h (by omega))).2.2.2.1 _ ((hb h).trans (two_le s (by omega)))
  have hsum := f_is_additive.2.2.1 (Fin (2 * g)) Finset.univ (fun h => b h • C.f h) (2 * s)
    (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (show 2 * g ≤ s by omega).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
    log_height_bound
  have bilinear_form_neg_left : bounded_by_m ν (ex^[100 * g + 41] g) (C.snd_via_image b) := by
    have h2 := f_is_additive.2.2.1 (Fin 2) Finset.univ ![C.f (2 * g), ∑ h, b h • C.f h] (2 * (2 * s))
      (by simp; exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (fun i _ => by
        fin_cases i
        · exact hmono _ _ _ (hf' (2 * g) (by omega)) (by omega)
        · exact hsum)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    refine hmono _ _ _ h2 ?_
    rw [Function.iterate_succ_apply', ← hs]
    calc 2 * (2 * (2 * s)) = 8 * s := by ring
      _ ≤ ex s := linear_bound_by_exp (by omega)
  have hdvd : 2 * g ∣ small g := by
    have aeval_homogeneous_scaling_span_integrality_transcendence : small g = ((4 * g + 2) ^ 4).factorial := rfl
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    exact Nat.dvd_factorial (by omega) ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  obtain ⟨k, hk⟩ : ∃ k, k = small g / (2 * g) := ⟨_, rfl⟩
  have theorem_implies : ((2 * g : ℕ) : A) * ((k : A) * t) = 1 := by
    rw [← mul_assoc, ← Nat.cast_mul, hk, Nat.mul_div_cancel' hdvd, ht]
  have pfaffian_as_determinant_of_submatrix := le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (g := g) (k := 100 * g + 41) (by omega)
  have h_k_nu_le_one : ν ((k : A) * t) ≤ 2 ^ ex^[100 * g + 41] g := by
    have h_j_bound_5 := ex_iterate_growth_bounds.iterate_ex_doubling_bound g (k := 2) le_rfl
    have hkle : k ≤ small g := hk ▸ Nat.div_le_self _ _
    calc ν ((k : A) * t) ≤ ν (k : A) * ν t := map_mul_le_mul ν _ _
      _ ≤ (k : ℝ) * 2 := mul_le_mul (ring_seminorm_nat_cast_le_iterated_exp_seminorm_bounds ν hν k) h_norm_t_le_two (apply_nonneg ν t) (by positivity)
      _ ≤ (2 ^ ex^[2] g : ℕ) := by
        have : k * 2 ≤ 2 ^ ex^[2] g := by omega
        exact_mod_cast this
      _ ≤ 2 ^ ex^[100 * g + 41] g := by
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 (by omega))
  intro j hj
  have group_action_jet_smoothness : s ≤ ex^[100 * g + 41] g := by
    rw [hs]; exact iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 (k := 100 * g + 40) (k' := 100 * g + 41) (by omega)
  have hz : bounded_by_m ν (ex^[100 * g + 41] g) (C.f j) := hmono _ _ _ (hf' j hj) group_action_jet_smoothness
  have := compound_implication_three_2 A ν (2 * g) (ex^[100 * g + 41] g) ((k : A) * t) (C.snd_via_image b) (C.f j) Φ (by omega) (by omega)
    theorem_implies hν h_k_nu_le_one hΦ phi_x_none_eq bilinear_form_neg_left hz
  rwa [iterate_iterate_eq_add, show 6 + (100 * g + 41) = 100 * g + 47 by ring] at this

theorem coefficient_double_exponential_bound (computable_height_bound_3 : seminorm_closure_properties) (compound_implication_three_2 : automorphism_norm_transfer)
    (compound_four : curve_isomorphism_norm_bound) (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C C' : step_function_structure_matrix_step_filtration_foundations A g}
    (hC : C.good_hypotheses) (hC' : C'.good_hypotheses) {t : A} (ht : (small g : A) * t = 1) (h_norm_t_le_two : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, bounded_by_m ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : graded_automorphism 1 Φ) (phi_x_none_eq : Φ (C.snd_via_image b) = single (-(2 * g : ℕ) : ℤ) 1)
    (hiso : C.matroid_isomorphism C' 1 Φ) {w : A} (hw : C.unnamed_integral_covering_and_lifting Φ C'.cardinality_delta_norm_bounds * w = 1) (h_weight_bound_4 : ν w ≤ 2) :
    ν C'.derivative_product ≤ 2 ^ ex^[109 * g + 68] g ∧
      ∀ j ≤ 4 * g + 1, ∀ n ≤ ((4 * g + 2) ^ 2 : ℤ), ν ((C'.f j).coeff n) ≤ 2 ^ ex^[109 * g + 68] g := by
  have f_is_additive := computable_height_bound_3 A ν hν
  have h_factor_four := coeff_bound_under_isomorphism computable_height_bound_3 compound_implication_three_2 ν hν hg ht h_norm_t_le_two b hb hf hΦ phi_x_none_eq
  have hs := le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (g := g) (k := 100 * g + 47) (by omega)
  have h_val_bound_10 : ν w ≤ 2 ^ ex^[100 * g + 47] g :=
    h_weight_bound_4.trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ ex^[100 * g + 47] g))
  obtain ⟨witness_a, det_ratio_eq⟩ := compound_four A ν g (ex^[100 * g + 47] g) w C C' Φ hν (by omega) hC hC' hiso hw h_val_bound_10 h_factor_four
  rw [iterate_iterate_eq_add] at witness_a det_ratio_eq
  refine ⟨det_ratio_eq.trans (pow_le_pow_right₀ (by norm_num) (iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 (by omega))), fun j hj n hn => ?_⟩
  have h_pos_zero_two := le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (g := g) (k := 9 * (g + 1) + (100 * g + 47)) (by omega)
  have hn' : n ≤ ((ex^[9 * (g + 1) + (100 * g + 47)] g : ℕ) : ℤ) :=
    hn.trans (by exact_mod_cast h_pos_zero_two.2.1)
  have := (f_is_additive.2.1 _ _ (witness_a j hj)).2.2.2.2.2 n hn'
  refine this.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 (by omega)

theorem seminorm_finite_set_bound (computable_height_bound_3 : seminorm_closure_properties) (compound_implication_three_2 : automorphism_norm_transfer)
    (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C : step_function_structure_matrix_step_filtration_foundations A g}
    (hC : C.good_hypotheses) {t : A} (ht : (small g : A) * t = 1) (h_norm_t_le_two : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, bounded_by_m ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : graded_automorphism 1 Φ) (phi_x_none_eq : Φ (C.snd_via_image b) = single (-(2 * g : ℕ) : ℤ) 1)
    (S : Finset ℕ) : ν (C.unnamed_integral_covering_and_lifting Φ S) ≤ 2 ^ ex^[109 * g + 68] g := by
  have f_is_additive := computable_height_bound_3 A ν hν
  have h_factor_four := coeff_bound_under_isomorphism computable_height_bound_3 compound_implication_three_2 ν hν hg ht h_norm_t_le_two b hb hf hΦ phi_x_none_eq
  have hs := le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (g := g) (k := 100 * g + 48) (by omega)
  have hentry : ∀ a c : Fin g, ν ((Φ (C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a))).coeff (-(Nat.nth (· ∉ S) c : ℤ))) ≤
      2 ^ ex^[100 * g + 48] g := by
    intro a c
    have hlt := nth_nonmember_bounded hC a.2
    have := (f_is_additive.2.1 (ex^[100 * g + 47] g) _ (h_factor_four (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a) (by omega))).2.2.2.2.2 (-(Nat.nth (· ∉ S) c : ℤ))
      (by omega)
    rwa [← Function.iterate_succ_apply' ex] at this
  have det_bound_divisibility := (f_is_additive.2.2.2.2 (Fin g) _ (ex^[100 * g + 48] g) (by rw [Fintype.card_fin]; omega) hentry).1
  unfold step_function_structure_matrix_step_filtration_foundations.unnamed_integral_covering_and_lifting
  refine det_bound_divisibility.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 (by omega)

end Norms

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.iterated_exp_seminorm_bounds
