import Proofs.cross_ratio_height_bound

noncomputable section

open NumberField Height Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2

def valuation_bound_on_derivations_height_bound_conjectures_3_3 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ)
  (D : Basis (Fin n) K (Derivation k K K)) (y : Fin (d + 2) → K), Function.Injective y → y 0 = 0 → y 1 = 1 →
  FiniteDimensional (IntermediateField.adjoin k (Set.range y)) K → ∀ j : ℕ, ∃ f : K, f ≠ 0 ∧
    ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
      ((∀ a b, a ≠ b → O.valuation (y a - y b) = 1) → ∀ i, O.valuation (u i) = 1) ∧
        ∀ a, O.valuation (y a ^ j * f) ≤ O.valuation (log_sum_over_places D u) ^ (j + n + 3)

variable (d m r : ℕ) (ε B : ℝ)

def transfinite_diameter_bound_number_field : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ y : Fin d → F, Function.Injective y →
    pairwise_difference_log_height y ≤ (1 + ε) * (sum_log_abs_norm_places (minimal_difference_places y) + Real.log |(NumberField.discr F : ℝ)|) + B

def transfinite_diameter_bound_extension : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E), Function.Injective α →
    f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      pairwise_difference_log_height α / finrank F E ≤ (1 + ε) * (sum_log_abs_norm_places {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def integer_pairwise_distance_bound : Prop := ∀ y : Fin d → ℤ, Function.Injective y →
  (Finset.univ.gcd fun p : Fin d × Fin d => y p.1 - y p.2) = 1 →
    ∀ a b, |(y a - y b : ℝ)| ≤ B * max_distance (∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j)) ^ (1 + ε)

def root_separation_bound_general : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * discr_bound f * max_distance (f.leadingCoeff * f.discr) ^ ε ∧
    |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * max_distance f.leadingCoeff * min |(f.discr : ℝ)| (max_distance f.discr * √|(f.discr : ℝ)|) *
      max_distance (f.leadingCoeff * f.discr) ^ ε

def root_separation_bound_monic : Prop := ∀ f : ℤ[X], f.Monic → f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * discr_bound f ^ (1 + ε)

def root_rational_approximation_lower_bound : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ∀ q : ℚ, aeval q f ≠ 0 → ‖α - q‖ ≤ ‖α - β‖ →
    B / (discr_bound f * (q.den : ℝ) ^ 2 * (size f * q.den) ^ ε) ≤ ‖α - q‖

def homogenized_polynomial_coprime_bound : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ x y V : ℤ, IsCoprime x y → V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 →
    max |(x : ℝ)| |(y : ℝ)| ^ (d - 2) ≤
      B * max_distance V * min (max_distance f.discr) √|(f.discr : ℝ)| * size f ^ (d - 2) * max_distance (V * f.discr) ^ ε

def homogeneous_squarefree_coprime_bound : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x y : ℤ) (H : ℝ), IsCoprime x y → MvPolynomial.eval ![x, y] G ≠ 0 → H = max |(x : ℝ)| |(y : ℝ)| →
    H ^ (d - 2) ≤ B * max_distance (MvPolynomial.eval ![x, y] G) * L ^ (2 * d - 3) * (H * L) ^ ε

def transfinite_diameter_bound_extension_refined : Prop := ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E),
    Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      (pairwise_difference_log_height α - local_contribution α / m) / finrank F E ≤
        (1 + ε) * (sum_log_abs_norm_places {w | ¬ good_reduction_condition_height_bound_conjectures_3 m f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def homogeneous_power_coprime_bound : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ),
  G.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x z y : ℤ) (H : ℝ), IsCoprime x z → y ≠ 0 → y ^ m = MvPolynomial.eval ![x, z] G → H = max |(x : ℝ)| |(z : ℝ)| →
    H ^ (d - 2 - d / m : ℝ) ≤ B * L ^ (2 * d - 3 + 1 / m : ℝ) * (H * L) ^ ε

def transfinite_diameter_bound_normalized : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : Fin d → F), Function.Injective y →
  pairwise_difference_log_height y / finrank ℚ F ≤ (1 + ε) * (sum_log_abs_norm_places (minimal_difference_places y) / finrank ℚ F) +
    B * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ B)

def conjunction_all_bounds : Prop := transfinite_diameter_bound_number_field d r ε B ∧ transfinite_diameter_bound_extension d r ε B ∧ integer_pairwise_distance_bound d ε B ∧ root_separation_bound_general d ε B ∧
  root_separation_bound_monic d ε B ∧ root_rational_approximation_lower_bound d ε B⁻¹ ∧ (∀ m, m ∣ d → d < m * (d - 2) → transfinite_diameter_bound_extension_refined d m r ε B) ∧
    (3 ≤ d → homogenized_polynomial_coprime_bound d ε B ∧ homogeneous_squarefree_coprime_bound d ε B ∧ ∀ m, 0 < m → homogeneous_power_coprime_bound d m ε B)

def all_bounds_with_ackermann_constants : Prop := ∀ g d : ℕ, d ≤ g → conjunction_all_bounds d g (1 / (g + 1)) (ack 16 (g + 5))

def normalized_bound_with_ackermann_constants : Prop := ∀ g d : ℕ, d ≤ g → transfinite_diameter_bound_normalized d (1 / (g + 1)) (ack 16 (g + 5))

theorem dual_basis_of_independent : (injective_nonzero_galois_stable ↔ ∀ d r, ∀ ε > 0, ∃ B, transfinite_diameter_bound_number_field d r ε B) ∧
    (root_separation_bound_extension ↔ ∀ d r, ∀ ε > 0, ∃ B, transfinite_diameter_bound_extension d r ε B) ∧ (birch_swinnerton_dyer_conjecture ↔ ∀ d, ∀ ε > 0, ∃ B, integer_pairwise_distance_bound d ε B) ∧
    (root_separation_general ↔ ∀ d, ∀ ε > 0, ∃ B, root_separation_bound_general d ε B) ∧ (root_separation_monic ↔ ∀ d, ∀ ε > 0, ∃ B, root_separation_bound_monic d ε B) ∧
    (diophantine_approximation_bounds_2 ↔ ∀ d, ∀ ε > 0, ∃ c > 0, root_rational_approximation_lower_bound d ε c) ∧ (homogenized_bivariate_bound ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, homogenized_polynomial_coprime_bound d ε B) ∧
    (squarefree_homogeneous_bound ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, homogeneous_squarefree_coprime_bound d ε B) ∧
    (main_inequality_bound_height_bound_conjectures_3 ↔ ∀ d m r, m ∣ d → d < m * (d - 2) → ∀ ε > 0, ∃ B, transfinite_diameter_bound_extension_refined d m r ε B) ∧
    (binary_form_height_bound_height_bound_conjectures_3 ↔ ∀ d m, 3 ≤ d → 0 < m → ∀ ε > 0, ∃ B, homogeneous_power_coprime_bound d m ε B) :=
  ⟨.rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩

end bounded_height_framework.height_bound_conjectures_2
