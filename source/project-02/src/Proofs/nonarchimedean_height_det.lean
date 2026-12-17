module
public import Proofs.hensel_lift_interpolation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial NumberField IsDedekindDomain bounded_height_framework.One bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

def conjugate_matrix_def {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (ratio_mod_p x₀ (u a))

def height_one_spectrum_local_factor {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ) (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1 then 1 - 1 / (to_fin_conversion P (q : F) : ℝ) else 1

def poly_smul_distrib : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ) (u u' : Fin d → ℚ),
  ratio_mod_p x₀ (c • u + u') = (c : F) * ratio_mod_p x₀ u + ratio_mod_p x₀ u'

def det_multiplicativity : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ) (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (conjugate_matrix_def x₀ ψ (C * v)).det = (C.det : L) * (conjugate_matrix_def x₀ ψ v).det

def height_det_bound_nonarchimedean_height_main : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), Over w q → (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ normalized_valuation_ratio_core_diophantine_approximation w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ normalized_valuation_ratio_core_diophantine_approximation w q N.det

def perm_sign_norm : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def padic_height_inequality : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → Over w q → x₀ ≠ 0 → x₀ ≠ 1 → power_series_interpolation_condition (charpoly_coefficient_map d x₀) u γ → ratio_mod_p x₀ u ≠ 0 →
  let 𝒮 := reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (mv_polynomial_log_derivative (charpoly_coefficient_map d x₀) u f) ≤ 1) →
    truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) (ψ x₀) - d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)) ≤
      normalized_valuation_ratio_core_diophantine_approximation w q (ψ (ratio_mod_p x₀ u)) ∧
    (d < q → truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) (ψ x₀) ≤ normalized_valuation_ratio_core_diophantine_approximation w q (ψ (ratio_mod_p x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (charpoly_coefficient_map d x₀) f ≠ 0 →
      padicNorm q (mv_polynomial_log_derivative (charpoly_coefficient_map d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (charpoly_coefficient_map d x₀) f)) < 1) →
      w.valuation L (ψ x₀) = 1 → ∀ P : HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
        1 / (to_fin_conversion P (q : F) : ℝ) ≤ normalized_valuation_ratio_core_diophantine_approximation w q (ψ (ratio_mod_p x₀ u)))

def matrix_interpolation_condition {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, power_series_interpolation_condition (charpoly_coefficient_map d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.eval (charpoly_coefficient_map d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : ℚ) ^ e * MvPolynomial.eval (charpoly_coefficient_map d x₀) f ∧
      ∀ b, V b l / x l = mv_polynomial_log_derivative (charpoly_coefficient_map d x₀) (v b) f

def height_sum_det_lower_bound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  matrix_interpolation_condition d s e x₀ v x V → Over w q → d < q → (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (conjugate_matrix_def x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, padic_valuation_condition q x ((C * V) a)) →
    ∑ a', (truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) (ψ a' x₀) - height_one_spectrum_local_factor (P a') q x₀) ≤ normalized_valuation_ratio_core_diophantine_approximation w q (conjugate_matrix_def x₀ ψ (C * v)).det

def height_sum_det_bound_with_correction : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  matrix_interpolation_condition d s e x₀ v x V → Over w q → (conjugate_matrix_def x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, padic_valuation_condition q x ((C * V) a)) →
    ∑ a', truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) (ψ a' x₀) - s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
      normalized_valuation_ratio_core_diophantine_approximation w q (conjugate_matrix_def x₀ ψ (C * v)).det

def archimedean_height_det_bound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L)) (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), matrix_interpolation_condition d s e x₀ v x V → (conjugate_matrix_def x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', truncated_valuation_sum (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (conjugate_matrix_def x₀ ψ (C * v)).det‖

def height_decomposition_formula_nonarchimedean_height_main : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F) (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧ (w q).valuation L (1 - g (σ x)) = 1) →
    diophantine_approximation_height_bounds.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation (w q) q) (g (σ x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, truncated_valuation_sum (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def galois_closure_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def padic_valuation_bounds : Prop := galois_closure_existence → matrix_nonsingularity_existence → det_multiplicativity → height_sum_det_lower_bound → height_sum_det_bound_with_correction → archimedean_height_det_bound → height_decomposition_formula_nonarchimedean_height_main →
  averaged_height_vanishes_algebraic_height_bounds_5_2 → valuation_degree_formula_algebraic_height_bounds_5_2 → height_bound_with_discriminant_algebraic_height_bounds_5 → height_lower_bound_hensel_lift_main_2

def valuation_properties_3 : Prop := padic_valuation_row_ops → poly_smul_distrib → det_multiplicativity → padic_height_inequality → height_det_bound_nonarchimedean_height_main → height_sum_det_lower_bound
def padic_norm_height_spectrum : Prop := poly_smul_distrib → det_multiplicativity → padic_height_inequality → height_det_bound_nonarchimedean_height_main → height_sum_det_bound_with_correction
def eval_matrix_height_bound : Prop := det_multiplicativity → norm_and_recursive_inequality_bounds → perm_sign_norm → archimedean_height_det_bound
def adic_absolute_value : Prop := norm_and_recursive_inequality_bounds → padic_height_inequality
def avg_prop_definition : Prop := averaged_height_vanishes_algebraic_height_bounds_5_2 → valuation_degree_formula_algebraic_height_bounds_5_2 → height_upper_bound_via_embedding_algebraic_height_bounds_5_2 → height_decomposition_formula_nonarchimedean_height_main
def mul_prop_implies_det_multiplicativity : Prop := poly_smul_distrib → det_multiplicativity

structure valuation_axioms_nonarchimedean_height_main : Prop where
  linear : poly_smul_distrib
  mul : mul_prop_implies_det_multiplicativity
  order : height_det_bound_nonarchimedean_height_main
  arch : perm_sign_norm
  place : adic_absolute_value
  chain_from_atTop_convergence : valuation_properties_3
  holds_scheme_height_bounds : padic_norm_height_spectrum
  infinity : eval_matrix_height_bound
  avg : avg_prop_definition
  frame : galois_closure_existence
  modified_energy_functional : padic_valuation_bounds

theorem valuation_main_theorem_conclusion (s : valuation_axioms_nonarchimedean_height_main) (hP : averaged_height_vanishes_algebraic_height_bounds_5_2) (hC : valuation_degree_formula_algebraic_height_bounds_5_2) (hH : height_upper_bound_via_embedding_algebraic_height_bounds_5_2) (hR : height_bound_with_discriminant_algebraic_height_bounds_5) :
    main_implication_chain_b_hensel_lift_main_2 := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.modified_energy_functional s.frame hM mul (s.chain_from_atTop_convergence hL s.linear mul place s.order) (s.holds_scheme_height_bounds s.linear mul place s.order) (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
