import Proofs.hensel_lift_transcendence
import Proofs.galois_height_valuation_bound

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open Polynomial NumberField IsDedekindDomain witt_vector_height_assembly.hensel_lift_transcendence

def evaluation_matrix_schanuel_height_assembly {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (hensel_lift_transcendence.ratio_mod_p x₀ (u a))

def local_correction_factor {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
              1 then 1 - 1 / (number_field_height_closure.height_one_valuation_log P (q : F) : ℝ) else 1

def poly_smul_distrib : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ)
  (u u' : Fin d → ℚ), hensel_lift_transcendence.ratio_mod_p x₀ (c • u + u') = (c : F) * hensel_lift_transcendence.ratio_mod_p x₀ u + hensel_lift_transcendence.ratio_mod_p x₀ u'

def determinant_multiplicativity : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v)).det = (C.det : L) * (evaluation_matrix_schanuel_height_assembly x₀ ψ v).det

def determinant_height_inequality_schanuel_height_assembly_3 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), number_field_height_closure.prime_in_valuation_ideal w q →
      (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ number_field_height_closure.valuation_ratio w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ number_field_height_closure.valuation_ratio w q N.det

def perm_sign_norm : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def height_lower_bound_p_adic : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → number_field_height_closure.prime_in_valuation_ideal w q → x₀ ≠ 0 → x₀ ≠ 1 → power_series_interpolation_condition (number_field_height_closure.charpoly_coefficient_map d
      x₀) u γ →
      hensel_lift_transcendence.ratio_mod_p x₀ u ≠ 0 →
  let 𝒮 := reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) u f) ≤ 1) →
    number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio w q) (ψ x₀) - d * (padicValNat q d.factorial +
        Real.logb q (4 * d * 4 ^ d)) ≤
      number_field_height_closure.valuation_ratio w q (ψ (hensel_lift_transcendence.ratio_mod_p x₀ u)) ∧
    (d < q → number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio w q) (ψ x₀) ≤ number_field_height_closure.valuation_ratio
        w q (ψ (hensel_lift_transcendence.ratio_mod_p x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f ≠
        0 →
      padicNorm q (mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) u f - ρ * padicValRat q
      (MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f)) < 1) → w.valuation L (ψ x₀) = 1 → ∀ P :
        HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
            1 / (number_field_height_closure.height_one_valuation_log P (q : F) : ℝ) ≤ number_field_height_closure.valuation_ratio w q (ψ (hensel_lift_transcendence.ratio_mod_p
                x₀ u)))

def evaluation_data_conditions {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, power_series_interpolation_condition (number_field_height_closure.charpoly_coefficient_map d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f ∧ ∀ b, V b l / x l =
          mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) (v b) f

def height_sum_inequality_with_local_correction : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ)
  (C : Matrix (Fin s) (Fin s) ℚ),
  evaluation_data_conditions d s e x₀ v x V → number_field_height_closure.prime_in_valuation_ideal w q → d < q →
      (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (evaluation_matrix_schanuel_height_assembly x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, padic_valuation_condition q x ((C * V) a)) →
    ∑ a', (number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio w q) (ψ a' x₀) - local_correction_factor (P a') q x₀) ≤
        number_field_height_closure.valuation_ratio w q (evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v)).det

def height_sum_inequality_basic : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  evaluation_data_conditions d s e x₀ v x V → number_field_height_closure.prime_in_valuation_ideal w q → (evaluation_matrix_schanuel_height_assembly x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
    (∀ a, padic_valuation_condition q x ((C * V) a)) → ∑ a', number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio w q) (ψ
        a' x₀) - s *
      (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
          number_field_height_closure.valuation_ratio w q (evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v)).det

def archimedean_height_inequality_schanuel_height_assembly : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), evaluation_data_conditions d s e x₀ v x V → (evaluation_matrix_schanuel_height_assembly x₀ ψ v).det ≠ 0 →
      C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', number_field_height_closure.truncated_valuation_sum (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v)).det‖

def absolute_height_decomposition : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F)
  (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, number_field_height_closure.prime_in_valuation_ideal (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧
    (w q).valuation L (1 - g (σ x)) = 1) → diophantine_approximation_height_bounds.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio (w q) q) (g (σ
          x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, number_field_height_closure.truncated_valuation_sum
            (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def galois_closure_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def padic_valuation_bounds : Prop := galois_closure_existence → determinant_nonsingularity_property → determinant_multiplicativity → height_sum_inequality_with_local_correction → height_sum_inequality_basic →
  archimedean_height_inequality_schanuel_height_assembly → absolute_height_decomposition → number_field_height_closure.averaged_log_height_vanishes_number_field_height_closure_3 → number_field_height_closure.valuation_count_identity_number_field_height_closure_3 → number_field_height_closure.height_upper_bound_with_discriminant_number_field_height_closure →
      height_lower_bound_property_hensel_lift_transcendence

def valuation_properties_2 : Prop := padic_valuation_row_ops → poly_smul_distrib → determinant_multiplicativity → height_lower_bound_p_adic → determinant_height_inequality_schanuel_height_assembly_3 → height_sum_inequality_with_local_correction
def padic_norm_height_spectrum : Prop := poly_smul_distrib → determinant_multiplicativity → height_lower_bound_p_adic → determinant_height_inequality_schanuel_height_assembly_3 → height_sum_inequality_basic
def eval_matrix_height_bound : Prop := determinant_multiplicativity → norm_and_recursive_inequality_bounds → perm_sign_norm → archimedean_height_inequality_schanuel_height_assembly
def adic_absolute_value : Prop := norm_and_recursive_inequality_bounds → height_lower_bound_p_adic
def valuation_height_bounds_3 : Prop := number_field_height_closure.averaged_log_height_vanishes_number_field_height_closure_3 → number_field_height_closure.valuation_count_identity_number_field_height_closure_3 → number_field_height_closure.height_lower_bound_number_field_height_closure → absolute_height_decomposition
def mul_prop_implies_det_multiplicativity : Prop := poly_smul_distrib → determinant_multiplicativity

structure valuation_axioms_nonarchimedean_height_main : Prop where
  linear : poly_smul_distrib
  mul : mul_prop_implies_det_multiplicativity
  order : determinant_height_inequality_schanuel_height_assembly_3
  arch : perm_sign_norm
  place : adic_absolute_value
  chain_from_atTop_convergence : valuation_properties_2
  holds_scheme_height_bounds : padic_norm_height_spectrum
  infinity : eval_matrix_height_bound
  avg : valuation_height_bounds_3
  frame : galois_closure_existence
  power_param : padic_valuation_bounds

theorem theorem_from_height_hypotheses (s : valuation_axioms_nonarchimedean_height_main) (hP : number_field_height_closure.averaged_log_height_vanishes_number_field_height_closure_3) (hC : number_field_height_closure.valuation_count_identity_number_field_height_closure_3) (hH :
    number_field_height_closure.height_lower_bound_number_field_height_closure)
    (hR : number_field_height_closure.height_upper_bound_with_discriminant_number_field_height_closure) :
    main_implication_chain_b_hensel_lift_main_2 := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.power_param s.frame hM mul (s.chain_from_atTop_convergence hL s.linear mul place s.order) (s.holds_scheme_height_bounds s.linear mul place s.order)
      (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
