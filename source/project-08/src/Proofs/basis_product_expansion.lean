module
public import Proofs.wronskian_bracket_expansion
import Proofs.height_bound_estimates
import Proofs.valuation_height_properties
import Proofs.localization_at_prime

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data
open valuation_height_bounds_4.heights_valuations_kahler.height_bound_estimates

section Instances
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
private theorem witt_polynomial_data.basis_independence (𝓑 : witt_polynomial_data F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t (p a) * 𝓑.ω a = 0) (a : Fin (𝓑.m + 1)) : p a = 0 := by
  have hgen : ∀ r : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) r) =
      aeval 𝓑.t r := by
    intro r
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent
    (fun a => aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (p a)) (by
      simp only [Algebra.smul_def, hgen]
      exact hp) a
  have h0 : aeval 𝓑.t (p a) = 0 := by rw [← hgen, hli, map_zero]
  by_contra kernel_nonzero
  exact 𝓑.transcendental ⟨p a, kernel_nonzero, h0⟩

omit [NumberField F] in
private theorem witt_polynomial_data.independent_inversion (𝓑 : witt_polynomial_data F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t⁻¹ (p a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) = 0) (a : Fin (𝓑.m + 1)) :
    p a = 0 := by
  have height_of_finite_family_nonneg : 𝓑.t ≠ 0 := bounded_height_framework.valuation_transcendence_main.localization_adjoin_transcendental.transcendental_implies_nonzero_heights_valuations_kahler 𝓑.transcendental
  let r : Fin (𝓑.m + 1) → F⟮𝓑.t⟯ := fun a =>
    aeval (bounded_height_framework.valuation_transcendence_main.localization_adjoin_transcendental.adjoin_simple_inv_gen (k := F) 𝓑.t) (p a) /
      IntermediateField.AdjoinSimple.gen F 𝓑.t ^ 𝓑.d a
  have hr : ∀ a, algebraMap F⟮𝓑.t⟯ K (r a) = aeval 𝓑.t⁻¹ (p a) / 𝓑.t ^ 𝓑.d a := by
    intro a
    simp only [r, map_div₀, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← bounded_height_framework.valuation_transcendence_main.localization_adjoin_transcendental.aeval_adjoin_simple_inv_gen]
    rfl
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent r (by
    simp only [Algebra.smul_def, hr]
    rw [← hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]) a
  have h0 : aeval 𝓑.t⁻¹ (p a) = 0 := by
    have := hr a
    rw [hli, map_zero] at this
    exact (div_eq_zero_iff.mp this.symm).resolve_right (pow_ne_zero _ height_of_finite_family_nonneg)
  by_contra kernel_nonzero
  exact bounded_height_framework.valuation_transcendence_main.localization_adjoin_transcendental.transcendental_inv_integral_closure_valuation_2 𝓑.transcendental ⟨p a, kernel_nonzero, h0⟩

private def witt_polynomial_data.product_expansion_poly (𝓑 : witt_polynomial_data F K) (l l' a : Fin (𝓑.m + 1)) : F[X] :=
  reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a)

omit [NumberField F] in
private theorem witt_polynomial_data.mul_formula (𝓑 : witt_polynomial_data F K) (l l' : Fin (𝓑.m + 1)) :
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') =
      ∑ a, aeval 𝓑.t⁻¹ (𝓑.product_expansion_poly l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have height_of_finite_family_nonneg : 𝓑.t ≠ 0 := bounded_height_framework.valuation_transcendence_main.localization_adjoin_transcendental.transcendental_implies_nonzero_heights_valuations_kahler 𝓑.transcendental
  have log_height_bound : ∀ a, aeval 𝓑.t⁻¹ (𝓑.product_expansion_poly l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) =
      aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a / 𝓑.t ^ (𝓑.d l + 𝓑.d l') := by
    intro a
    by_cases hT : 𝓑.table l l' a = 0
    · simp [witt_polynomial_data.product_expansion_poly, hT]
    have hle := 𝓑.hermite_degree_bound l l' a hT
    have key := bounded_height_framework.valuation_transcendence_main.localization_adjoin_transcendental.reflect_eval_inverse height_of_finite_family_nonneg
      (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (p := 𝓑.table l l' a) (by omega)
    have house_pow_le_pow_house : 𝓑.t ^ (𝓑.d l + 𝓑.d l') = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
      rw [← pow_add]
      congr 1
      omega
    have F_a_relation : aeval 𝓑.t⁻¹ (𝓑.product_expansion_poly l l' a) =
        aeval 𝓑.t (𝓑.table l l' a) / 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) :=
      eq_div_of_mul_eq (pow_ne_zero _ height_of_finite_family_nonneg) key
    rw [F_a_relation, house_pow_le_pow_house]
    field_simp
  rw [Finset.sum_congr rfl fun a _ => log_height_bound a, ← Finset.sum_div, ← 𝓑.mul_eq, pow_add]
  field_simp

private theorem witt_polynomial_data.product_expansion_height_bound (𝓑 : witt_polynomial_data F K) {n : ℕ} {h : ℝ} (l l' a : Fin (𝓑.m + 1))
    (hp : poly_bounded_degree_height n h (𝓑.table l l' a)) (hd : 𝓑.d l + 𝓑.d l' ≤ n) :
    poly_bounded_degree_height n h (𝓑.product_expansion_poly l l' a) := by
  refine ⟨natDegree_reflect_le.trans (max_le (by omega) hp.1), fun j => ?_⟩
  rw [witt_polynomial_data.product_expansion_poly, coeff_reflect]
  exact hp.2 _

omit [NumberField F] in
private theorem witt_polynomial_data.derivation_t_squared (𝓑 : witt_polynomial_data F K) :
    ((𝓑.t ^ 2) • 𝓑.D) 𝓑.t⁻¹ = algebraMap F K (-1) := by
  have height_of_finite_family_nonneg : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have h := 𝓑.D.leibniz_inv 𝓑.t
  rw [Derivation.smul_apply, h, 𝓑.det_t_eq_one, smul_eq_mul]
  simp only [map_neg, map_one, smul_eq_mul, mul_one]
  field_simp

omit [NumberField F] in
private theorem witt_polynomial_data.commutator_formula_heights_valuations_kahler (𝓑 : witt_polynomial_data F K) (a b : 𝓑.witt_polynomial_data_index_type) :
    𝓑.t ^ 6 * 𝓑.bracket_of_sections a b = 𝓑.t ^ 2 * 𝓑.s a * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s b) -
      𝓑.t ^ 2 * 𝓑.s b * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s a) := by
  simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow,
    𝓑.det_t_eq_one, witt_polynomial_data.bracket_of_sections]
  ring

private def witt_polynomial_data.construct_instance_forward (𝓑 : witt_polynomial_data F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : poly_bounded_degree_height n (c * A) q) (h_log_height_2 : ∀ l l' a, poly_bounded_degree_height n (c * A) (𝓑.table l l' a))
    (homogeneous_poly_deriv_at_zero : ∀ i, 𝓑.representable_with_height_bound n (c * A) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.basis_eval_none_gives_one i)) :
    algebraic_structure_data_height_bound_estimates F K (𝓑.m + 1) n c A where
  x := 𝓑.t
  b l := 𝓑.ω l
  T := 𝓑.table
  δ := 𝓑.D
  ε := 1
  Q := q
  e i a := (homogeneous_poly_deriv_at_zero i).choose a ()
  indep := 𝓑.basis_independence
  mul_eq := 𝓑.mul_eq
  delta_eq_adjoin_root_quadratic_presentation_3 := by rw [𝓑.det_t_eq_one, map_one]
  ε_eq := Or.inl rfl
  q_ne_zero_embedding_weighted_sum_approximation := hq
  minimal_poly_degree_equals_height i := by
    have h := (homogeneous_poly_deriv_at_zero i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    exact h
  poly_bounded_height_3 := h_log_height_2
  poly_bounded_height_2 := hqs
  poly_bounded_height i a := (homogeneous_poly_deriv_at_zero i).choose_spec.1 a ()

private def witt_polynomial_data.construct_instance_inverse (𝓑 : witt_polynomial_data F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : poly_bounded_degree_height n (c * A) q) (h_log_height_2 : ∀ l l' a, poly_bounded_degree_height n (c * A) (𝓑.product_expansion_poly l l' a))
    (homogeneous_poly_deriv_at_zero : ∀ i, 𝓑.representable_with_inverse_eval n (c * A) (fun _ : Unit => (1 : K))
      (aeval 𝓑.t⁻¹ q * 𝓑.basis_scaled_eval i)) :
    algebraic_structure_data_height_bound_estimates F K (𝓑.m + 1) n c A where
  x := 𝓑.t⁻¹
  b l := 𝓑.ω l / 𝓑.t ^ 𝓑.d l
  T := 𝓑.product_expansion_poly
  δ := (𝓑.t ^ 2) • 𝓑.D
  ε := -1
  Q := q
  e i a := (homogeneous_poly_deriv_at_zero i).choose a ()
  indep := 𝓑.independent_inversion
  mul_eq := 𝓑.mul_formula
  delta_eq_adjoin_root_quadratic_presentation_3 := 𝓑.derivation_t_squared
  ε_eq := Or.inr rfl
  q_ne_zero_embedding_weighted_sum_approximation := hq
  minimal_poly_degree_equals_height i := by
    have h := (homogeneous_poly_deriv_at_zero i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    rw [← h]
    cases i <;> simp [witt_polynomial_data.basis_scaled_eval, Derivation.smul_apply, smul_eq_mul]
  poly_bounded_height_3 := h_log_height_2
  poly_bounded_height_2 := hqs
  poly_bounded_height i a := (homogeneous_poly_deriv_at_zero i).choose_spec.1 a ()

end Instances

private theorem iterate_bound_heights_valuations_kahler (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) {g M : ℕ} (hg : 1 ≤ g) (hM : M ≤ g) :
    degree_bound_formula_height_bound_estimates M (G g) (G g) + 1 ≤ G^[2] g := by
  have h2 : G^[2] g = G (G g) := rfl
  rw [h2, degree_bound_formula_height_bound_estimates]
  set B := G g with hB
  have hgB : (g + 2) ^ (g + 2) ≤ B := hG.2 g
  have h_exp_lower_bound : 27 ≤ B := by
    have h1 : 3 ^ 3 ≤ 3 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ (g + 2) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    have : (3 : ℕ) ^ 3 = 27 := by norm_num
    omega
  have h_valuation_bound_2 : g ≤ B := by
    have : g < (g + 2) ^ (g + 2) := by
      calc g < g + 2 := by omega
        _ = (g + 2) ^ 1 := (pow_one _).symm
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlt : (M + B + B + 2) ^ 20 < (3 * (B + 2)) ^ 20 :=
    Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h3 : (3 : ℕ) ^ 20 ≤ (B + 2) ^ 9 := by
    calc (3 : ℕ) ^ 20 ≤ 29 ^ 9 := by norm_num
      _ ≤ (B + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
  have h4 : (B + 2) ^ 29 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc (M + B + B + 2) ^ 20 + 1 ≤ (3 * (B + 2)) ^ 20 := hlt
    _ = 3 ^ 20 * (B + 2) ^ 20 := by rw [mul_pow]
    _ ≤ (B + 2) ^ 9 * (B + 2) ^ 20 := Nat.mul_le_mul_right _ h3
    _ = (B + 2) ^ 29 := by rw [← pow_add]
    _ ≤ (B + 2) ^ (B + 2) := h4
    _ ≤ G B := hG.2 B

private theorem triple_iterate_bound_heights_valuations_kahler (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) {g Z : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (morphism_evaluation_at_points : Z + 1 ≤ G^[2] g) :
    (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A) ≤ (G^[3] g : ℝ) * A := by
  have h3 : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
  set G2 := G^[2] g
  have logHeight_nat_bound : (Z + 2) ^ (Z + 2) * (Z + 1) ≤ G^[3] g := by
    rw [h3]
    calc (Z + 2) ^ (Z + 2) * (Z + 1) ≤ (Z + 2) ^ (Z + 2) * (Z + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (Z + 2) ^ (Z + 3) := by rw [← pow_succ]
      _ ≤ (G2 + 2) ^ (Z + 3) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G2 + 2) ^ (G2 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G G2 := hG.2 G2
  have g_cubed_bound : (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1) ≤ (G^[3] g : ℝ) := by
    exact_mod_cast logHeight_nat_bound
  have hpos : (0 : ℝ) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) := by positivity
  have center_support_prop : 1 + (Z : ℝ) * A ≤ ((Z : ℝ) + 1) * A := by nlinarith
  calc (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A)
      ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (((Z : ℝ) + 1) * A) := mul_le_mul_of_nonneg_left center_support_prop hpos
    _ = ((((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1)) * A := by ring
    _ ≤ (G^[3] g : ℝ) * A := mul_le_mul_of_nonneg_right g_cubed_bound (by linarith)

private theorem element_in_bounded_poly_span.preimage_coeff {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {x : K} {M : ℕ} {b : Fin M → K} {n : ℕ} {h : ℝ} {f : K}
    (hf : element_in_bounded_poly_span F x b n h (fun _ : Unit => (1 : K)) f) :
    ∃ p : Fin M → F[X], (∀ a, poly_bounded_degree_height n h (p a)) ∧ f = ∑ a, aeval x (p a) * b a := by
  obtain ⟨c, hc, rfl⟩ := hf
  exact ⟨fun a => c a (), fun a => hc a (), by simp⟩

public theorem main_public_theorem : triple_iteration_bounded_approximation := by
  intro h_alg_indep_basis h_span_insert hS G hG hCD F K _ _ _ _ 𝓑 P y g H hs a b
  have hH : 0 ≤ H := by
    refine le_trans ?_ hs.height_le
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => height_nonneg_height_reduction_main_theorem _
  have hA : (1 : ℝ) ≤ 1 + H := by linarith
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hs.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]; exact hs.degree.1
  have hg : 1 ≤ g := le_trans (Nat.le_add_left 1 _) hm
  have h_thousand_le : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ h_thousand_le
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ (G g : ℝ) := by exact_mod_cast (by omega : 1 ≤ G g)
  obtain ⟨q, q', hq, hq', h_fourth_component, h_deriv_property, hqc, homogeneous_poly_deriv_at_zero, group_convolution_form⟩ := hCD F K 𝓑 P y g H hs
  have hsq : poly_bounded_degree_height (G g) (G g * (1 + H)) q := ⟨h_fourth_component, fun j => (hqc j).1⟩
  have hsq_sum : poly_bounded_degree_height (G g) (G g * (1 + H)) q' := ⟨h_deriv_property, fun j => (hqc j).2⟩
  have height_bound : H ≤ (G g : ℝ) * (1 + H) := by nlinarith
  have h_log_height_2 : ∀ l l' a, poly_bounded_degree_height (G g) (G g * (1 + H)) (𝓑.table l l' a) := by
    intro l l' a
    refine ⟨?_, fun j => (hs.table l l' a j).trans height_bound⟩
    by_cases h0 : 𝓑.table l l' a = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := 𝓑.hermite_degree_bound l l' a h0
      have := hs.degree_index_bound l; have := hs.degree_index_bound l'
      omega
  have poly_bounded_degree : ∀ l l' a, poly_bounded_degree_height (G g) (G g * (1 + H)) (𝓑.product_expansion_poly l l' a) := by
    intro l l' a
    refine 𝓑.product_expansion_height_bound l l' a (h_log_height_2 l l' a) ?_
    have := hs.degree_index_bound l; have := hs.degree_index_bound l'
    omega
  set 𝓒 := 𝓑.construct_instance_forward (G g) (G g) (1 + H) q hq hsq h_log_height_2 (fun i => (homogeneous_poly_deriv_at_zero i).1) with set_c
  set construct_inverse := 𝓑.construct_instance_inverse (G g) (G g) (1 + H) q' hq' hsq_sum poly_bounded_degree (fun i => (homogeneous_poly_deriv_at_zero i).2)
    with h_with
  set Z := degree_bound_formula_height_bound_estimates (𝓑.m + 1) (G g) (G g) with morphism_evaluation_at_points
  have h_le_to_nat : Z + 1 ≤ G^[2] g := iterate_bound_heights_valuations_kahler G hG hg hm
  have h_last_result_2 : Z ≤ G^[3] g := by
    have := (h_alg_indep_basis G hG).2.2.2.1 2 3 g g (by norm_num) le_rfl
    omega
  have hC := triple_iterate_bound_heights_valuations_kahler G hG hA h_le_to_nat
  have hM : 0 < 𝓑.m + 1 := Nat.succ_pos _
  obtain ⟨fa, bilinear_form_add_left_pointwise_product_bilinear_shift, hfa'⟩ := element_in_bounded_poly_span.preimage_coeff (group_convolution_form a).1
  obtain ⟨fb, hfb, h_second⟩ := element_in_bounded_poly_span.preimage_coeff (group_convolution_form b).1
  obtain ⟨ga, hga, h_bound_in_sphere⟩ := element_in_bounded_poly_span.preimage_coeff (group_convolution_form a).2
  obtain ⟨gb, hgb, h_gb_prop⟩ := element_in_bounded_poly_span.preimage_coeff (group_convolution_form b).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (𝓒.single_element_degree_bound hS hA hM (𝓑.s a) fa hfa' bilinear_form_add_left_pointwise_product_bilinear_shift (h_span_insert F K 𝓑 P y g H hs a b).1).mono h_last_result_2 hC
  · exact (construct_inverse.single_element_degree_bound hS hA hM (𝓑.t ^ 2 * 𝓑.s a) ga h_bound_in_sphere hga
      (h_span_insert F K 𝓑 P y g H hs a b).2.1).mono h_last_result_2 hC
  · exact (𝓒.commutator_degree_bound hS hA hM (𝓑.s a) (𝓑.s b) fa fb hfa' h_second bilinear_form_add_left_pointwise_product_bilinear_shift hfb
      (h_span_insert F K 𝓑 P y g H hs a b).2.2.1).mono h_last_result_2 hC
  · rw [𝓑.commutator_formula_heights_valuations_kahler a b]
    have h4 := (h_span_insert F K 𝓑 P y g H hs a b).2.2.2
    rw [𝓑.commutator_formula_heights_valuations_kahler a b] at h4
    exact (construct_inverse.commutator_degree_bound hS hA hM (𝓑.t ^ 2 * 𝓑.s a) (𝓑.t ^ 2 * 𝓑.s b) ga gb h_bound_in_sphere h_gb_prop hga hgb
      h4).mono h_last_result_2 hC

end valuation_height_bounds_4.heights_valuations_kahler
