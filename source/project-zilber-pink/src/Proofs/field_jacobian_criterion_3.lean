import Proofs.height_defect_jacobian
import Proofs.nonarchimedean_height_det

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial NumberField Module bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

def is_upper_bound_valuation {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B) (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def determinant_construction_field_jacobian_criterion_main {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (sc_bound_coefficient x₀ (v b))).det

open Classical in
def local_height_contribution_field_jacobian_criterion_main_2 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def auxiliary_bound_condition_field_jacobian_criterion_main (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F)
    (lift_scale_factor : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), place_compatibility P w →
    (∀ t : k, ∃ γ, is_gamma_transform_of (charpoly_coeff_vector k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
      w (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)) ≤ 1) →
    P (sc_bound_coefficient x₀ u) ≤ Real.exp (lift_scale_factor P) * min (P x₀) (P (1 - x₀))

def good_configuration_field_jacobian_criterion_main (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, is_gamma_transform_of (charpoly_coeff_vector k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ∧
      ∀ b, V b l / x l = partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) (v b) f

def place_extension_ramification : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, is_upper_bound_valuation ι W w) ∧ (∀ W w w', is_upper_bound_valuation ι W w → is_upper_bound_valuation ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def finite_place_value_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def residue_char_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ, q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def finite_place_log_product : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def place_sum_scaling : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W = finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def main_inequality_field_jacobian_criterion_main : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ), finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → place_compatibility P w → order w π = 1 → (∀ t : k, ∃ γ, is_gamma_transform_of (charpoly_coeff_vector k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
    w (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)) ≤ 1) →
  P (sc_bound_coefficient x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (sc_bound_coefficient x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (sc_bound_coefficient x₀ u) * P (algebraMap k F π) < 1)

def place_order_realization_field_jacobian_criterion_main_2 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), place_compatibility P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P

def finite_place_norm_bounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), place_order_realization_field_jacobian_criterion_main_2 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), local_height_contribution_field_jacobian_criterion_main_2 d x₀ e P ≤ finrank ℚ F * (10 * (d + 1) ^ 3)

def trivial_factorial_height_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 → place_order_realization_field_jacobian_criterion_main_2 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), local_height_contribution_field_jacobian_criterion_main_2 d x₀ e P ≤ finrank ℚ F * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F)

def height_finiteness : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → place_order_realization_field_jacobian_criterion_main_2 k e →
    (Function.support (local_height_contribution_field_jacobian_criterion_main_2 d x₀ e)).Finite

def finite_place_exponential_bound : Prop := place_extension_ramification → finite_place_value_bounds → residue_char_property → main_inequality_field_jacobian_criterion_main → finite_place_norm_bounds → trivial_factorial_height_bound → height_finiteness →
  local_bound_with_weights

def nonarchimedean_determinant_bound_field_jacobian_criterion_main_3 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ) (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def place_decomposition_bound : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (lift_scale_factor : FinitePlace F → ℝ) (W : FinitePlace L) (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k), good_configuration_field_jacobian_criterion_main k d s e x₀ v x V →
  auxiliary_bound_condition_field_jacobian_criterion_main k d x₀ lift_scale_factor → is_upper_bound_valuation (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, padic_valuation_condition w x ((C * V) a)) →
    W (determinant_construction_field_jacobian_criterion_main x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (lift_scale_factor (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def height_bound_with_matrix_transform_field_jacobian_criterion_main : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k),
  good_configuration_field_jacobian_criterion_main k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (determinant_construction_field_jacobian_criterion_main x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def auxiliary_sum_bound_from_place_conditions : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), is_upper_bound_valuation (algebraMap k L) W w → (∀ a, padic_valuation_condition w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → green_function_bound x V G

def ramification_aware_height_bound_field_jacobian_criterion_main_2 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (lift_scale_factor : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F) (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, lift_scale_factor P = 0) → ∑ P ∈ S, lift_scale_factor P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (lift_scale_factor (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def log_factorial_growth_bounds : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤ degree_factorial_bound d

def padic_valuation_bounds : Prop := auxiliary_embedding_existence → place_extension_sum_identity → local_bound_with_weights → place_decomposition_bound → height_bound_with_matrix_transform_field_jacobian_criterion_main → auxiliary_sum_bound_from_place_conditions →
  ramification_aware_height_bound_field_jacobian_criterion_main_2 → log_factorial_growth_bounds → height_lower_bound_hensel_lift_main_2

def subchain_one_dependencies : Prop := schanuel_absolute_value_bound → finite_place_value_bounds → main_inequality_field_jacobian_criterion_main
def subchain_two_dependencies : Prop := ramification_log_inequality → trivial_factorial_height_bound
def ramification_finiteness : Prop := ramification_log_inequality → height_finiteness
def subchain_four_dependencies : Prop := nonarchimedean_determinant_bound_field_jacobian_criterion_main_3 → place_extension_ramification → place_decomposition_bound
def place_bound_linear_eval : Prop := schanuel_absolute_value_bound → bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly.perm_sign_norm → height_bound_with_matrix_transform_field_jacobian_criterion_main
def subchain_six_dependencies : Prop := place_extension_sum_identity → finite_place_log_product → place_sum_scaling → auxiliary_sum_bound_from_place_conditions
def finite_support_log_min : Prop := place_extension_sum_identity → place_sum_scaling → sum_log_min_bound → ramification_aware_height_bound_field_jacobian_criterion_main_2

end bounded_height_framework.field_jacobian_criterion_main
