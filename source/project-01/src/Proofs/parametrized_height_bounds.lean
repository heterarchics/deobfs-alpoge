import Proofs.auxiliary_height_bounds
import Proofs.uniform_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
open NumberField Height MvPolynomial Module bounded_height_framework_2.V
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions has_small_degree_annihilator zero_preserving_map trivial_square_zero_spec cauchy_determinant pair_good_condition construction_good_condition)

variable (G : ℕ → ℕ)

def auxiliary_height_bound_multivariable : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_number_field_conditions g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), trivial_square_zero_spec ρ x v →
      has_small_degree_annihilator (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (G g) F

def determinant_height_bound_statement : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, elimination_height_bounds.choice_admissibility β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), trivial_square_zero_spec ρ x v →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ elimination_height_bounds.choice_admissibility (β ∘ .inl) (G n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, elimination_height_bounds.log_height_by_label β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, elimination_height_bounds.log_height_by_label β x b +
            finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (G n) F

def auxiliary_height_bound_single : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), has_small_degree_annihilator (G g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), affine_cover_data_matrix_quadratic_forms.mean_log_abs_norm w) +
      finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (G g) F

def auxiliary_singularity_bound : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → bounded_height_number_field_conditions g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ bounded_height_number_field_conditions (G g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (G g) F

def main_auxiliary_statement : Prop :=
  ∀ (g : ℕ) (P : diophantine_approximation_height_bounds.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : affine_cover_data_matrix_quadratic_forms.abelian_variety_data P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), pair_good_condition g P T → construction_good_condition g 𝒞 →
    (∀ i, bounded_height_number_field_conditions g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), zero_preserving_map P.x y → has_small_degree_annihilator (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.defect_sum y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + auxiliary_bound_gaussian_theta_transformations (G g) F

def all_height_bounds_conjunction_parametrized_height_bounds_3 : Prop := auxiliary_height_bound_multivariable G ∧ determinant_height_bound_statement G ∧ auxiliary_height_bound_single G ∧ auxiliary_singularity_bound G ∧ main_auxiliary_statement G

end bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
