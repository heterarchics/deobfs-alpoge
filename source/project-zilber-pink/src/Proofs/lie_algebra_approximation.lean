import Proofs.bounded_representations
import Proofs.polynomial_growth_bounds_2
import Proofs.theta_series_local_chart
import Proofs.height_theta_series_approximation
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds
open approximation_growth_bounds (E growth_param_conditions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def linear_diophantine_approximation_bound : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, growth_param_conditions R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 5 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def lie_algebra_integral_approximation : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, bounded_element_condition c T → compatible_tau_lie 𝔩 T → spectral_gap_data 𝔩 N →
  ∃ (q : ℕ) (v₀ : is_product_function g r ℤ) (s₀ : neighborhood_structure r ℤ) (coset_elem : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    compatible_data (six_zero_instance 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) coset_elem 𝔩 ∧ central_element g r ∈ coset_elem.normalizer ∧
    (good_sequence_properties 𝔩 T → central_element g r ∈ coset_elem) ∧ bounded_rational_submodule (zeta_eval_pair coset_elem).toSubmodule ((N + 2) ^ e) ∧ bounded_rational_submodule (poly_q_is coset_elem) ((N + 2) ^ e) ∧
    bounded_rational_submodule (p_ne_two_jet_integral_uniqueness coset_elem) ((N + 2) ^ e)
def lie_algebra_dual_basis_bound : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔥 : Lie (g + r)) T N, bounded_element_condition c T → good_sequence_properties 𝔥 T → spectral_gap_data 𝔥 N →
  ∃ (h l : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → matrix_over (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    cons_bit 𝔥 = Submodule.span ℂ (Set.range fun k => toC (omega_is_good (h k))) ∧
    ∀ Y, Y ∈ cons_bit 𝔥 ↔ ∀ k, (toC (omega_is_good (l k)) * Y).trace = 0
namespace height_bounds_and_theta_series_approximation
def valuation_inequality_exponent_bound : Prop := ∃ e : ℕ, e = 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), bounded_by_s_class j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
theorem algebraic_closure_interpolation_property.mono {g r M b b' : ℕ} (h : algebraic_closure_interpolation_property g r M b) (e : b ≤ b') : algebraic_closure_interpolation_property g r M b' := fun m n R hR hb =>
  h m n R hR (e.trans hb)
end height_bounds_and_theta_series_approximation
end theta_series_lie_algebra

namespace good_triples_height.R
open matrix_quadratic_form_bounds approximation_growth_bounds
variable {g r M a b R₀ : ℕ} (hB₀ : growth_param_conditions R₀)
include hB₀
theorem sum_k_n_le_F_R (ha : a ≤ R₀) (hb : b ≤ R₀) : a + b ≤ E 1 R₀ := approximate_function (k := 0) hB₀ (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide))
theorem card_fintype_bounded_by_E (hg : g ≤ R₀) : Fintype.card (fin_g_coproduct g) ≤ E 1 R₀ := approximate_function (k := 0) hB₀ (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide))
theorem card_product_bounded_by_E (hg : g ≤ R₀) : Fintype.card (fin_g_coproduct g × fin_g_coproduct g) ≤ E 1 R₀ := le_one_of_le_enum hB₀ (Le.le_step_two_product_cardinality (Le.le_of_le_R hg))
theorem card_double_product_bounded_by_E (hg : g ≤ R₀) : Fintype.card ((fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g)) ≤ E 1 R₀ := le_one_of_le_enum hB₀ (Le.le_step_three_product_cardinality (Le.le_of_le_R hg))
theorem card_bounded_by_E (hg : g ≤ R₀) (hM : M ≤ R₀) : Fintype.card (separating_model_data g M) ≤ E 1 R₀ :=
  approximate_function (k := 0) hB₀ (by simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide))
theorem card_triple_param_bounded_by_E (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) : Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M) ≤ E 1 R₀ := by
  have : Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ((Fintype.card_subtype_le _).trans (by simp)) 1)
  exact this.trans (approximate_function (k := 0) hB₀ (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)))
theorem shift {j B c X Y : ℕ} (hb : b ≤ R₀) (hc : c ≤ R₀) (hY : Y ≤ 2 ^ X ^ c) (h : B ≤ E j (b + Y)) :
    B ≤ E (j + 1) (R₀ + X) := by
  have h1 := hb.trans (Nat.le_add_right R₀ X)
  have h2 := hc.trans (Nat.le_add_right R₀ X)
  have h3 := Nat.le_add_left X R₀
  replace hB₀ := hB₀.mono (Nat.le_add_right R₀ X)
  generalize R₀ + X = R at *
  rw [← E_add_cancel]
  exact h.trans (E_monotone j ((Nat.add_le_add_left hY b).trans (approximate_function (k := 0) hB₀ (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)))))
omit hB₀ in
theorem exists_power_bound (C k : ℕ) : ∃ c : ℕ, c = C + k ∧ ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, rfl, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
end good_triples_height.R
