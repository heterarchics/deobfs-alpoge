import Proofs.empty_module_placeholder_7

namespace bounded_height_framework_2.well_behaved_after_move

open NumberField IsDedekindDomain Module Polynomial Real diophantine_approximation_height_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {S : Finset (HeightOneSpectrum (𝓞 F))} {ε : ℝ} {A m n : ℕ} {f : F[X]}

noncomputable def mean_log_abs_norm (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def epsilon_admissible_condition (D : ℕ) (ε : ℝ) (A : ℕ) : Prop := 0 ≤ ε ∧ ε ≤ A ∧ ∀ d ≤ D, tale_point_data d ε A

def bounding_N_function (N : ℕ) : ℕ := 2 * (N ^ N) ^ 2 * (N ^ N + 1)

noncomputable def height_bound_expression_height_bounds_product_formula (F : Type) [Field F] [NumberField F] (D : ℕ) (ε : ℝ) (A : ℕ) (N : ℝ) : ℝ :=
  (1 + ε) * N + A * (1 + bounding_N_function D * (log |(discr F : ℝ)| + finrank ℚ F * N))

def complexity_bound_mnDA (m n D A : ℕ) : ℕ :=
  (2 * n + 2 * m * D) * (2 + A + A * bounding_N_function D * D) + m * D ^ 2 * (D + 2 + 2 * D * bounding_N_function D)

def exponential_complexity_bound_height_bounds_product_formula (m n d A : ℕ) : ℕ := 2 ^ n * (n * complexity_bound_mnDA m n (m * n.factorial * d) A + 1)

def separable_lift_condition (n : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (a b c d u : F) (g : (v.valuation F).valuationSubring[X]), a * d - b * c ≠ 0 ∧
    g.map (ValuationSubring.subtype _) =
      C u * ∑ i ∈ Finset.range (n + 1), C (f.coeff i) * (C a * X + C b) ^ i * (C c * X + C d) ^ (n - i) ∧
    (g.map (IsLocalRing.residue _)).Separable ∧ n ≤ (g.map (IsLocalRing.residue _)).natDegree + 1

noncomputable def sum_elim_scaled (m : ℕ) (f : F[X]) (t c : F) : F[X] :=
  C (t ^ (m * f.natDegree))⁻¹ * f.comp (C (t ^ m) * X + C c)

def is_good_reduction_poly (m : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ t c, t ≠ 0 ∧ (∀ i, v.valuation F ((sum_elim_scaled m f t c).coeff i) ≤ 1) ∧
    v.valuation F (sum_elim_scaled m f t c).discr = 1

def is_good_reduction_curve (W : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, (∀ a ∈ [(C • W).a₁, (C • W).a₂, (C • W).a₃, (C • W).a₄, (C • W).a₆],
    v.valuation F a ≤ 1) ∧ v.valuation F (C • W).Δ = 1

def cross_ratio_bound_statement : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (f : F[X]) (ε : ℝ) (A : ℕ) (x : Fin 4 → K),
  epsilon_admissible_condition (n ^ 4 * finrank ℚ F) ε A → f.natDegree ≤ n → (∀ v ∉ S, separable_lift_condition n f v) → Function.Injective x →
  (∀ i, aeval (x i) f = 0) → ht ((x 0 - x 2) * (x 1 - x 3) / ((x 0 - x 3) * (x 1 - x 2))) ≤
    height_bound_expression_height_bounds_product_formula F (n ^ 4 * finrank ℚ F) ε A (mean_log_abs_norm S)

def coefficient_height_bound_statement (B : ℕ → ℕ → ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (f : F[X]), P (f.natDegree.factorial * finrank ℚ F) → m ≠ 0 →
  f.Monic → (∀ v ∉ S, is_good_reduction_poly m f v) → ∃ t c, t ≠ 0 ∧ ∀ i, ht ((sum_elim_scaled m f t c).coeff i) ≤
    B m f.natDegree (finrank ℚ F) * (1 + mean_log_abs_norm S + log |(discr F : ℝ)|)

def curve_coefficient_height_bound_statement (B : ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), P (6 * finrank ℚ F) →
  (∀ v ∉ S, is_good_reduction_curve W v) → ∃ C : WeierstrassCurve.VariableChange F, (C • W).a₁ = 0 ∧ (C • W).a₃ = 0 ∧
    ∀ a ∈ [(C • W).a₂, (C • W).a₄, (C • W).a₆],
      ht a ≤ B (finrank ℚ F) * (1 + mean_log_abs_norm S + log |(discr F : ℝ)|)

def j_invariant_height_bound_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (W : WeierstrassCurve F) [W.IsElliptic] (ε : ℝ) (A : ℕ),
  (epsilon_admissible_condition (6 * finrank ℚ F) ε A → (∀ v ∉ S, is_good_reduction_curve W v) →
    ht W.j ≤ 6 * height_bound_expression_height_bounds_product_formula F (6 * finrank ℚ F) ε A (mean_log_abs_norm S + log 2) + 10) ∧
  (epsilon_admissible_condition (finrank ℚ F) ε A → W.twoTorsionPolynomial.toPoly.Splits → (∀ v ∉ S, v.valuation F W.j ≤ 1) →
    ht W.j ≤ 6 * ((1 + ε) * (mean_log_abs_norm S + log 2) + A * (1 + log |(discr F : ℝ)|)) + 10)

def main_conjunction_statement : Prop := cross_ratio_bound_statement ∧ j_invariant_height_bound_statement ∧
  (∀ ε A, coefficient_height_bound_statement (exponential_complexity_bound_height_bounds_product_formula · · · A) (epsilon_admissible_condition · ε A) ∧
    curve_coefficient_height_bound_statement (2 * exponential_complexity_bound_height_bounds_product_formula 2 3 · A) (epsilon_admissible_condition · ε A)) ∧
  (exists_computable_approximant_one_arg → ∃ B : ℕ → ℕ, Computable B ∧ coefficient_height_bound_statement (fun m n d => B (m + n + d)) (fun _ => True) ∧
    curve_coefficient_height_bound_statement B fun _ => True)

end bounded_height_framework_2.well_behaved_after_move
