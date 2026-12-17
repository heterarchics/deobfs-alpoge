module
public import Proofs.degree_monotone_schwarz
public import Proofs.monotone_property_growth_bounds
public import Proofs.valuation_index_existence
public import Proofs.iterate_height_bounds_2
public import Proofs.algebraic_independent_ratios

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
  bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

variable {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ}

private theorem valuation_quotient_rule_schwarz_lemma_height_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) {n : ℕ}
    {K F : Type} [Field K] [CharZero K] [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y)
    {z : pointed_stalk_hom K F} {g : ℕ} (hz : exponent_bound_membership (G g) y z) {a b : K} (ha : bounded_dependence_with_constant g y a)
    (hb : bounded_dependence_with_constant g y b) (ha0 : a ≠ 0) (corollary_Q : b ≠ 0) :
    a / b ∈ z.A ∧ z.val (a / b) = z.val a / z.val b := by
  obtain ⟨h_succ_le_pow_two, -, -, -⟩ := valuation_nonzero_on_invertible_pair hG hS hy hz ha ha0
  obtain ⟨-, bound_le_t, hbv, -⟩ := valuation_nonzero_on_invertible_pair hG hS hy hz hb corollary_Q
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem h_succ_le_pow_two bound_le_t, by rw [valuation_preserves_multiplication_algebraic_independence_derivations_2 z h_succ_le_pow_two bound_le_t, hbv, div_eq_mul_inv]⟩

private theorem iterate_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    g ≤ triple_iterate_succ G g ∧ G (G g) ≤ triple_iterate_succ G g ∧ G (G (G g)) ≤ triple_iterate_succ G g ∧
      G g ≤ G (triple_iterate_succ G g) := by
  obtain ⟨h1, h2, -⟩ := helper_function_ordering hG (fun _ _ => 0) g 0
  have h3 := monotone_growth_bound hG (G (G g))
  exact ⟨by omega, by omega, h2, hG.1 (by omega)⟩

theorem schwarz_lemma_main_bound (k_div_r_nonneg : module_rank_equals_dimension) (hFE : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (hCF : form_wedge_decomposition)
    {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) (u_ne_zero_2 : lower_bound_with_archimedean_correction G) {g : ℕ}
    (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (h𝒜 : 𝒜.size_bound_class g) (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (𝒜.τ a) = if a = b then 1 else 0) {K : V.divisor_data} {φ κ : V.K}
    {i : Fin (q + 1)} (hK : K.good_kahler_form (φ • max_minors_matrix 𝒜.τ)) (hφ : bounded_dependence_with_constant g 𝒜.τ φ)
    (hκ : 𝒜.divisor_condition_divisor_valuation_covering_data g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1) {F : Type} [Field F] [NumberField F]
    (z : pointed_stalk_hom V.K F) (hz : exponent_bound_membership (G (triple_iterate_succ G g)) 𝒜.τ z) (w : theory_with_continuous_lub F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (bound_factorial (triple_iterate_succ G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, bounded_dependence_with_constant (G (triple_iterate_succ G g)) 𝒜.τ (u l)) ∧
      (construct_pair_from_basis 𝒜 shift_deriv).determinant_ratio u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) ≤
        Real.log (w.norm (z.val ((construct_pair_from_basis 𝒜 shift_deriv).determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u) +
          Real.log (w.bound (bound_factorial (G (triple_iterate_succ G g)))) := by
  obtain ⟨hg1, h_iso, -, h_thousand_le⟩ := iterate_bounds hG g
  have phi_bound : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_nonneg_expression : κ ≠ 0 := nonvanishing_on_dense hU hκ.1
  have hsize : bounded_dependence_with_constant (G (G g)) 𝒜.τ (κ / φ) :=
    (ratio_and_product_approximation hG hS 𝒜.independent hκ.2 hφ hφ).1
  have complex_sign_to_zmod2 :=
    (valuation_quotient_rule_schwarz_lemma_height_bounds hG hS 𝒜.independent (condition_antitone_in_exponent h_thousand_le hz) hκ.2 hφ h_nonneg_expression phi_bound).2
  obtain ⟨u, hu, left_kernel_of_one_minus_eps, hle⟩ :=
    u_ne_zero_2 (triple_iterate_succ G g) (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜) s (𝒜.t i) (κ / φ)
    (degree_bound_from_schwarz_lemma_height_bounds h𝒜 (helper_function_ordering hG (fun _ _ => 0) g 0).1 shift_deriv)
    (dual_basis_property_schwarz_lemma_height_bounds 𝒜 shift_deriv homogeneous_poly_deriv_at_zero)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => evaluation_divisibility_monotone hg1 (h𝒜.2 i j))
    (evaluation_divisibility_monotone h_iso hsize)
    (fun O hO => valuation_index_existence hFE k_div_r_nonneg hCF 𝒜 shift_deriv homogeneous_poly_deriv_at_zero hK hκ.1 hU O hO) F z w
    hz hb
  refine ⟨u, hu, left_kernel_of_one_minus_eps, ?_⟩
  rw [← complex_sign_to_zmod2]
  exact hle

theorem schwarz_lemma_extended_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) (cramer_rule_det : derivation_wronskian_in_arrangement G)
    (h_analytic_6 : lower_bound_on_determinant_valuation G) {g : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (h𝒜 : 𝒜.size_bound_class g)
    (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (𝒜.τ a) = if a = b then 1 else 0)
    {K D : V.divisor_data} {φ κ h : V.K} {i : Fin (q + 1)} (hK : K.good_kahler_form (φ • max_minors_matrix 𝒜.τ))
    (hφ : bounded_dependence_with_constant g 𝒜.τ φ) (hκ : 𝒜.divisor_condition_divisor_valuation_covering_data g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (hD : D.stalk_condition_at_closed_points)
    (hh : 𝒜.divisor_condition_divisor_valuation_covering_data g D i h) {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom V.K F)
    (hz : exponent_bound_membership (G (triple_iterate_succ G g)) 𝒜.τ z) (w : theory_with_continuous_lub F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (bound_factorial (triple_iterate_succ G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, bounded_dependence_with_constant (triple_iterate_succ G g) 𝒜.τ (u l)) ∧
      (construct_pair_from_basis 𝒜 shift_deriv).determinant_ratio u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ * z.val h)) ≤
        Real.log (w.norm (z.val ((construct_pair_from_basis 𝒜 shift_deriv).determinant_ratio u))) +
          Real.log (w.bound (bound_factorial (G (triple_iterate_succ G g)))) := by
  obtain ⟨hg1, h_iso, h_iterated_bound_4, h_thousand_le⟩ := iterate_bounds hG g
  have phi_bound : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_nonneg_expression : κ ≠ 0 := nonvanishing_on_dense hU hκ.1
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := nonvanishing_on_dense hU hh.1
  have h_z_pow_mem := condition_antitone_in_exponent h_thousand_le hz
  have hsize : bounded_dependence_with_constant (G (G (G g))) 𝒜.τ (κ / φ * h) :=
    (ratio_and_product_approximation hG hS 𝒜.independent hκ.2 hφ hh.2).2
  obtain ⟨h_coeff_bounded, hq⟩ := valuation_quotient_rule_schwarz_lemma_height_bounds hG hS 𝒜.independent h_z_pow_mem hκ.2 hφ h_nonneg_expression phi_bound
  obtain ⟨x_minus_base, -, -, -⟩ := valuation_nonzero_on_invertible_pair hG hS 𝒜.independent h_z_pow_mem hh.2 height_bound_with_discriminant_height_and_lattice_definitions
  have complex_sign_to_zmod2 : z.val (κ / φ * h) = z.val κ / z.val φ * z.val h := by
    rw [valuation_preserves_multiplication_algebraic_independence_derivations_2 z h_coeff_bounded x_minus_base, hq]
  have hfr : derivation_wronskian_valuation_condition (triple_iterate_succ G g) 𝒜.τ shift_deriv (𝒜.t i) (κ / φ * h) :=
    derivation_property_monotone_up (by have := monotone_growth_bound hG (G g); omega)
      (cramer_rule_det g k V q s 𝒜 shift_deriv K D φ κ h i h𝒜 homogeneous_poly_deriv_at_zero hU hK hκ.1 hD hh)
  obtain ⟨u, hu, left_kernel_of_one_minus_eps, hle⟩ :=
    h_analytic_6 (triple_iterate_succ G g) (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜) s (𝒜.t i) (κ / φ * h)
    (degree_bound_from_schwarz_lemma_height_bounds h𝒜 (helper_function_ordering hG (fun _ _ => 0) g 0).1 shift_deriv)
    (dual_basis_property_schwarz_lemma_height_bounds 𝒜 shift_deriv homogeneous_poly_deriv_at_zero)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => evaluation_divisibility_monotone hg1 (h𝒜.2 i j))
    (evaluation_divisibility_monotone h_iterated_bound_4 hsize) hfr F z w hz hb
  refine ⟨u, hu, left_kernel_of_one_minus_eps, ?_⟩
  rw [← complex_sign_to_zmod2]
  exact hle

end bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
