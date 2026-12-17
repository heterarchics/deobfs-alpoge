import Proofs.growth_tower_bounds

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
open NumberField Height MvPolynomial Module

def power_r_n (r n : ℕ) : ℕ := ((r + 1) * n) ^ r

def scaled_power_r_n (r n : ℕ) : ℕ := (r + 1) * n * power_r_n r n

def tau_at_rho (r n : ℕ) : ℕ := (scaled_power_r_n r n + 1) ^ r

def coeff_magnitude_bound (n : ℕ) : ℕ := n * (n + 1) ^ n

def height_bound_expression_nonarchimedean_coefficient_bounds (r n : ℕ) : ℕ :=
  tau_at_rho r n ^ tau_at_rho r n * ((n + 1) ^ r * coeff_magnitude_bound n) ^ (r * power_r_n r n * tau_at_rho r n)

def dimension_product_formula (r n : ℕ) : ℕ := n * r * power_r_n r n * tau_at_rho r n

def coefficient_matrix_nonarchimedean_coefficient_bounds {F : Type} [Field F] {r : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (D M : ℕ) :
    Matrix (Fin r → Fin (M + 1)) ((Fin r → Fin (D + 1)) × Fin (D + 1)) F :=
  Matrix.of fun γ col => ((∏ i, f i ^ (col.1 i : ℕ)) * X j ^ (col.2 : ℕ)).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))

def substituted_polynomial {κ τ F : Type} [Field F] [DecidableEq τ] {r : ℕ} (c : κ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s})
    (R : κ ⊕ τ → MvPolynomial (κ ⊕ τ) ℤ) (i : Fin r) : MvPolynomial (Fin r) F :=
  aeval (Sum.elim (fun k => C (c k)) fun t => if h : t = s then 1 else X (e.symm ⟨t, h⟩)) (R (.inr (e i).1))

def height_bound_statement_nonarchimedean_coefficient_bounds : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (s : τ),
  Fintype.card (κ ⊕ τ) ≤ n → z s = 1 → (c = 0 ∨ ∃ k, c k = 1) → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    logHeight z ≤ tower_exp_bound_height_bound_growth_functions n * (logHeight c + finrank ℚ F)

def reduction_proposition : Prop := height_bound_statement_nonarchimedean_coefficient_bounds → nonarchimedean_coefficient_bounds

def subst_aeval_chain_rule : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  z s = 1 → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    (∀ i, eval (fun i => z (e i).1) (substituted_polynomial c s e S.R i) = 0) ∧
      (Matrix.of fun i j => eval (fun i => z (e i).1) (pderiv j (substituted_polynomial c s e S.R i))).det ≠ 0

def aeval_degree_bound : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i, (substituted_polynomial c s e S.R i).totalDegree ≤ n

def coefficient_bound_statement : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s})
  (v : AbsoluteValue F ℝ), Fintype.card (κ ⊕ τ) ≤ n → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i γ,
    v ((substituted_polynomial c s e S.R i).coeff γ) ≤ coeff_magnitude_bound n * max 1 (⨆ k, v (c k)) ^ n ∧
      (IsNonarchimedean v → v ((substituted_polynomial c s e S.R i).coeff γ) ≤ max 1 (⨆ k, v (c k)) ^ n)

def binomial_coefficient_bounds_2 : Prop := ∀ r n : ℕ, 1 ≤ n →
  Fintype.card (Fin r → Fin (scaled_power_r_n r n + 1)) < Fintype.card ((Fin r → Fin (power_r_n r n + 1)) × Fin (power_r_n r n + 1))

def coefficient_determinant_representation : Prop := ∀ (F : Type) [Field F] (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F) (a : Fin r → F)
  (j : Fin r), 1 ≤ n → (∀ i, (f i).totalDegree ≤ n) → (∀ i, eval a (f i) = 0) →
  (Matrix.of fun i k => eval a (pderiv k (f i))).det ≠ 0 →
    ∃ p : Polynomial F, p ≠ 0 ∧ p.eval (a j) = 0 ∧ ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (prodLift_x : Fin m → Fin r → Fin (scaled_power_r_n r n + 1))
        (sup_map_matrix : Fin m → (Fin r → Fin (power_r_n r n + 1)) × Fin (power_r_n r n + 1)), m ≤ tau_at_rho r n ∧
        (p.coeff k = ((coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)).submatrix prodLift_x sup_map_matrix).det ∨
          p.coeff k = -((coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)).submatrix prodLift_x sup_map_matrix).det)

def main_conjunction_implication_chain : Prop := binomial_coefficient_bounds_2 → submatrix_determinant_properties → option_poly_coefficient_lemmas → coefficient_determinant_representation

def weighted_coeff_sum_bounds : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (A : ℝ), 1 ≤ A → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ A) → ∀ γ col,
    v (coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n) γ col) ≤ ((n + 1) ^ r * A) ^ (r * power_r_n r n)

def nonarch_coeff_bounds : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ)
  (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (A : ℝ), IsNonarchimedean v → 1 ≤ A → (∀ i γ, v ((f i).coeff γ) ≤ A) →
    ∀ γ col, v (coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n) γ col) ≤ A ^ (r * power_r_n r n)

def nonarch_sum_and_sign_bounds : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (m : ℕ) (M : Matrix (Fin m) (Fin m) F)
  (x : ℝ), IsNonarchimedean v → 1 ≤ x → (∀ i j, v (M i j) ≤ x) → v M.det ≤ x ^ m

def submatrix_det_bound_nonarchimedean_coefficient_bounds : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (B : ℝ), 1 ≤ n → 1 ≤ B → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ coeff_magnitude_bound n * B ^ n) →
  ∀ (m : ℕ) (prodLift_x : Fin m → Fin r → Fin (scaled_power_r_n r n + 1))
    (sup_map_matrix : Fin m → (Fin r → Fin (power_r_n r n + 1)) × Fin (power_r_n r n + 1)), m ≤ tau_at_rho r n →
    v ((coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)).submatrix prodLift_x sup_map_matrix).det ≤ height_bound_expression_nonarchimedean_coefficient_bounds r n * B ^ dimension_product_formula r n ∧
      (IsNonarchimedean v → (∀ i γ, v ((f i).coeff γ) ≤ B ^ n) →
        v ((coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)).submatrix prodLift_x sup_map_matrix).det ≤ B ^ dimension_product_formula r n)

def second_conjunction_prop : Prop := weighted_coeff_sum_bounds → nonarch_coeff_bounds → nonarch_sum_and_sign_bounds → submatrix_det_bound_nonarchimedean_coefficient_bounds

def log_height_bounds_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (a : F), p ≠ 0 → p.eval a = 0 →
  logHeight ![a, 1] ≤ logHeight (fun k : Fin (p.natDegree + 1) => p.coeff k) + finrank ℚ F * Real.log 2

def absval_sup_support_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (u : ι → F)
  (b : κ → F) (A : ℝ) (E : ℕ), 1 ≤ A →
  (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), ∀ k, v (u k) ≤ A * max 1 (⨆ i, v (b i)) ^ E) →
  (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), ∀ k, v (u k) ≤ max 1 (⨆ i, v (b i)) ^ E) →
    logHeight u ≤ finrank ℚ F * Real.log A + E * logHeight (Sum.elim (fun _ : Unit => (1 : F)) b)

def height_sum_elim_eq : Prop := ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (b : κ → F),
  (b = 0 ∨ ∃ k, b k = 1) → logHeight (Sum.elim (fun _ : Unit => (1 : F)) b) = logHeight b

def indicator_selection : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : Type) [Fintype τ] (z : τ → F) (s : τ), z s = 1 →
  logHeight z ≤ ∑ t, logHeight ![z t, 1]

def log_coefficient_growth_bound_nonarchimedean_coefficient_bounds_2 : Prop := ∀ r n : ℕ, 1 ≤ n → r + 1 ≤ n →
  Real.log (height_bound_expression_nonarchimedean_coefficient_bounds r n) ≤ (tau_at_rho r n * (r * (scaled_power_r_n r n + 1)) + r * power_r_n r n * tau_at_rho r n * (2 * n * (n + 1)) : ℕ)

def exponent_growth_bound : Prop := ∀ n r : ℕ, 1 ≤ n → r + 1 ≤ n →
  r * dimension_product_formula r n ≤ tower_exp_bound_height_bound_growth_functions n ∧
    r * (tau_at_rho r n * (r * (scaled_power_r_n r n + 1)) + r * power_r_n r n * tau_at_rho r n * (2 * n * (n + 1)) + 1) ≤ tower_exp_bound_height_bound_growth_functions n

def final_conjunction_prop : Prop := subst_aeval_chain_rule → aeval_degree_bound → coefficient_bound_statement → coefficient_determinant_representation → submatrix_det_bound_nonarchimedean_coefficient_bounds → log_height_bounds_2 →
  absval_sup_support_bounds → height_sum_elim_eq → indicator_selection → log_coefficient_growth_bound_nonarchimedean_coefficient_bounds_2 → exponent_growth_bound → height_bound_statement_nonarchimedean_coefficient_bounds

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
