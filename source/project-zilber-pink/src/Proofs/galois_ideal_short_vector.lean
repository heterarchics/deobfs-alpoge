module
public import Proofs.witt_vector_rat_approx

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

def Ext.ext_galois_basis {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (τ : L ≃ₐ[ℚ] L) :
    Module.Basis h.D ℤ (𝓞 L) :=
  h.ω.map (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ).toLinearEquiv

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (supported_by_K_only : ℝ) (m0 : ℕ)

def filtered_vector_height_bound : Prop := ∀ (x : path_x pair_index_type_entropy_decomposition_determinant) (δ θ : ℝ) (hδ : 0 < δ) (a : ℝ≥0), x.exact_normal_structure →
  h.finite_step_range_condition (((h.W.F x).quantize_step δ θ hδ).is_rat_trunc a) ∧
    h.conductor_sum (((h.W.F x).quantize_step δ θ hδ).is_rat_trunc a) ≤ supported_by_K_only * (p_adic_norm_formula (h.W.F x) + δ)

def local_error_decomposition : Prop := ∀ {k : ℕ} (E : h.matrix_family_structure k), ∃ energy_minus_max_def : transcendental_witness L → ℝ, (∀ p, 0 ≤ energy_minus_max_def p) ∧
  (∀ s : Finset (transcendental_witness L), ∑ p ∈ s, energy_minus_max_def p * h.normalized_log_norm_field_ext_galois_submodule p ≤
    2 * E.is_real_vector * (∑ v, h.conductor_sum (E.z v) + supported_by_K_only * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector))) ∧
  ∀ (p : transcendental_witness L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k), E.matrix_family_local_compat p E' →
    (∀ (q : L × L) (q' : algebraic_closure_zmod p.1.P × algebraic_closure_zmod p.1.P), q ≠ 0 → q' ≠ 0 →
      p_adic_norm_formula ((E'.h (h.A.res p.1.P).mass).box_sum_over_finite_set q') ^ 2 = p_adic_norm_formula ((E.h h.W.mass).box_sum_over_finite_set q) ^ 2 + 2 * energy_minus_max_def p) ∧
    ∀ q : 𝓞 L × 𝓞 L, E'.bounded_prime_predicate (p.1.ι q.1, p.1.ι q.2) →
      dist (h.field_map p (E.box_sum_over_finite_set ((q.1 : L), (q.2 : L)))) (E'.box_sum_over_finite_set (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤ 4 * E.is_real_vector * energy_minus_max_def p

def ideal_short_vector_existence : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (𝔞 : Ideal (𝓞 L)), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
  ∀ j, (|(h.ext_galois_basis τ).repr y j| : ℝ) ≤ supported_by_K_only * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D)

def house_magnitude_equivalence : Prop := ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L),
  (∀ j, (|(h.ext_galois_basis τ).repr a j| : ℝ) ≤ supported_by_K_only * NumberField.house (a : L)) ∧
    NumberField.house (a : L) ≤ supported_by_K_only * ∑ j, (|(h.ext_galois_basis τ).repr a j| : ℝ)

def ideal_generator_norm_bound : Prop := ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, ∃ 𝔪 : Ideal (𝓞 L),
  Ideal.span {π} = 𝔞 * 𝔪 ∧ Ideal.span {((m0 : ℕ) : 𝓞 L)} ≤ 𝔪 ∧ ∀ φ : L →+* ℂ,
    ‖φ π‖ ≤ supported_by_K_only * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ∧
      (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card h.D) ≤ supported_by_K_only * ‖φ π‖

end masking_structure

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def local_cross_term (p : transcendental_witness L) (y z : h.W.M.F) (R : ℝ) : ℝ :=
  (p_adic_norm_formula (h.field_map p y ⊞₂ h.field_map p z).is_rat_of ^ 2 -
    fin_sum_inclusion (h.field_map p (y ⊞₂ z)).is_rat_of (h.field_map p y ⊞₂ h.field_map p z).is_rat_of) / (4 * R)

def triangle_and_distance_bounds (supported_by_K_only : ℝ) : Prop :=
  ∀ (y z : h.W.M.F) (δ R : ℝ), 0 < δ → δ ≤ R → h.finite_step_range_condition y → h.finite_step_range_condition z → step_function_is_staircase y δ R → step_function_is_staircase z δ R →
    ∀ (ν : h.geometric_data) (s : Finset (transcendental_witness L)), (∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) →
      h.corrected_integral_def ν (y ⊞₂ z) + ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * h.local_cross_term p y z R ≤
        h.corrected_integral_def ν y + h.corrected_integral_def ν z + supported_by_K_only * R * Real.log (2 * R / δ)

def height_bound_for_special_vectors (supported_by_K_only : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.matrix_family_structure k),
    (∀ s : 𝓞 L, E.bounded_prime_predicate ((s : L), 1) → h.finite_step_range_condition (E.box_sum_over_finite_set ((s : L), 1)) ∧
      h.conductor_sum (E.box_sum_over_finite_set ((s : L), 1)) ≤ ∑ v, h.conductor_sum (E.z v) +
        supported_by_K_only * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * (E.H + NumberField.house (s : L)) * (E.is_real_vector + 1))) ∧
    ∀ p : ℤ × ℤ, IsCoprime p.1 p.2 → E.bounded_prime_predicate ((p.1 : L), (p.2 : L)) →
      h.finite_step_range_condition (E.box_sum_over_finite_set ((p.1 : L), (p.2 : L))) ∧
      h.conductor_sum (E.box_sum_over_finite_set ((p.1 : L), (p.2 : L))) ≤ ∑ v, h.conductor_sum (E.z v) +
        supported_by_K_only * (E.is_real_vector : ℝ) ^ 2 * (Real.log (2 * E.H * (E.is_real_vector + 1)) + ht p)

structure antitone_word_structure {k : ℕ} (E : h.matrix_family_structure k) (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, h.W.sub_module_closure_inductive (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

def word_height_bound (supported_by_K_only : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.matrix_family_structure k), 1 ≤ k → E.bounded_prime_predicate (0, 1) → ∀ (s : Fin k → ℕ) (W : ℤ → h.W.M.Sub Unit),
    h.antitone_word_structure E s W → ∀ m : ℕ, (∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (m * s v)) →
      h.conductor_sum (E.box_sum_over_finite_set (0, 1)) ≤ ∑ v, h.conductor_sum (E.z v) + supported_by_K_only * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
        supported_by_K_only * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ))

def unipotent_vector_height_bound (supported_by_K_only : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.matrix_family_structure k) {R Q : ℕ}, 1 ≤ k → 1 ≤ R → 1 ≤ Q → (∀ v, E.R v = R) → E.H = k →
    (∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) →
    h.conductor_sum (E.box_sum_over_finite_set ((Q : L), 1)) ≤ ∑ v, h.conductor_sum (E.z v) +
      Real.log Q * (∑ v, fin_sum_inclusion (E.z v) (E.prime_power_vanishing.box_sum_over_finite_set (-((v : ℕ) : L), 1)) - p_adic_norm_formula (E.box_sum_over_finite_set ((Q : L), 1)) ^ 2) +
      supported_by_K_only * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * Fintype.card h.D * (k : ℝ) ^ 2 * R)

def error_budget_field_ext_reduction_map (supported_by_K_only : ℝ) {k : ℕ} (E : h.matrix_family_structure k) (Hp : ℕ) : ℝ :=
  supported_by_K_only * ((E.is_real_vector : ℝ) + 1) ^ 2 * (∑ v, h.conductor_sum (E.z v) +
    ((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) + ((E.is_real_vector : ℝ) + 1) * Real.log Hp)

def global_error_decomposition_with_budget (supported_by_K_only : ℝ) : Prop :=
  ∀ {k : ℕ} (E : h.matrix_family_structure k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    h.finite_step_range_condition (E.prime_power_vanishing.box_sum_over_finite_set ((p.1 : L), (p.2 : L))) ∧
    h.conductor_sum (E.prime_power_vanishing.box_sum_over_finite_set ((p.1 : L), (p.2 : L))) ≤ h.error_budget_field_ext_reduction_map supported_by_K_only E Hp ∧
    ∃ err : transcendental_witness L → ℝ, (∀ q, 0 ≤ err q) ∧ (∀ s : Finset (transcendental_witness L), ∑ q ∈ s, err q * h.normalized_log_norm_field_ext_galois_submodule q ≤ h.error_budget_field_ext_reduction_map supported_by_K_only E Hp) ∧
      ∀ (q : transcendental_witness L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k), E.matrix_family_local_compat q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        dist (h.field_map q (E.prime_power_vanishing.box_sum_over_finite_set ((p.1 : L), (p.2 : L)))) (E'.prime_power_vanishing.box_sum_over_finite_set (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
          4 * E.is_real_vector * err q

end masking_structure


namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def weighted_log_distance (ν : h.geometric_data) : ℝ := ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o

def approximation_extension_property_field_ext_reduction_map (supported_by_K_only : ℝ) : Prop :=
  ∀ (y : h.W.M.F) (R B δ : ℝ) (I I₀ : Finset pair_index_type_entropy_decomposition_determinant), h.IsRat y R B → probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y → 1 ≤ R → 0 < δ →
    δ ≤ 1 → ∃ (y' : h.W.M.F) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint J I₀ ∧ probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) y' ∧
      h.IsRat y' (supported_by_K_only * R) (B + supported_by_K_only * R * Real.log (2 * R / δ)) ∧
      dist y' y ≤ supported_by_K_only * p_adic_norm_formula (probabilistic_independence_bounds.proj_onto_set y) + δ ∧ p_adic_norm_formula (probabilistic_independence_bounds.proj_onto_set y') ≤ δ ∧
      ∀ ν : h.geometric_data, h.corrected_integral_def ν y' ≤ h.corrected_integral_def ν y + supported_by_K_only * R * Real.log (2 * R / δ) + dist y' y * h.weighted_log_distance ν

def perturbation_existence_property_field_ext_reduction_map (supported_by_K_only : ℝ) : Prop :=
  ∀ (S₀ : h.W.M.F) (R B κ δ : ℝ) (J I' : Finset pair_index_type_entropy_decomposition_determinant), h.finite_step_range_condition S₀ → step_function_is_staircase S₀ δ R → probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J S₀ →
    h.conductor_sum S₀ ≤ B → Disjoint I' J → 1 ≤ R → 0 ≤ B → 0 < κ → κ ≤ 1 → 0 < δ → δ ≤ κ / (B + 3) →
    ∃ pure_shimura_bounds_composite_structure : h.W.M.F, h.finite_step_range_condition pure_shimura_bounds_composite_structure ∧ step_function_is_staircase pure_shimura_bounds_composite_structure δ (R + 1) ∧ (∃ J' : Finset pair_index_type_entropy_decomposition_determinant, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J' pure_shimura_bounds_composite_structure ∧ Disjoint J' I') ∧
      dist pure_shimura_bounds_composite_structure S₀ ≤ κ ∧ h.conductor_sum pure_shimura_bounds_composite_structure ≤ B + 1 ∧
      ∀ x : h.W.M.F, h.finite_step_range_condition x → step_function_is_staircase x δ R → probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' x → p_adic_norm_formula (probabilistic_independence_bounds.proj_onto_set x) ≤ κ / (B + 3) →
        h.conductor_sum pure_shimura_bounds_composite_structure - supported_by_K_only - supported_by_K_only * R * Real.log (2 * R / δ) ^ 2 ≤ h.conductor_sum (pure_shimura_bounds_composite_structure ⊞₂ x)

end masking_structure

structure entropy_admissibility {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (supported_by_K_only : ℝ) (m0 : ℕ) :
    Prop where
  hundred : 100 ≤ supported_by_K_only
  norm_le_total_norm : (Fintype.card h.D : ℝ) ≤ supported_by_K_only
  h_m0_pos_2 : 0 < m0
  supported_by_k_only : (m0 : ℝ) ≤ supported_by_K_only
  ring_component_def : h.filtered_vector_height_bound supported_by_K_only
  box : h.triangle_and_distance_bounds supported_by_K_only
  holds_scheme_height_bounds : h.height_bound_for_special_vectors supported_by_K_only
  scaled_y0_plus_theta : h.word_height_bound supported_by_K_only
  h_supported_by_k : h.unipotent_vector_height_bound supported_by_K_only
  node : h.global_error_decomposition_with_budget supported_by_K_only
  approx_ext_supported : h.approximation_extension_property_field_ext_reduction_map supported_by_K_only
  supported_by_k_2 : h.perturbation_existence_property_field_ext_reduction_map supported_by_K_only
  goodReduction : h.local_error_decomposition supported_by_K_only
  cover : h.ideal_short_vector_existence supported_by_K_only
  house : h.house_magnitude_equivalence supported_by_K_only
  short : h.ideal_generator_norm_bound supported_by_K_only m0

end additive_combinatorics_sieve.Field
