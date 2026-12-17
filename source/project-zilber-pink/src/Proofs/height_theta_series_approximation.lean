import Proofs.lie_ideal_theta_series
import Proofs.lie_algebra_section_bound

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex NumberField
open bilinear_form_shift_operator (exp_decay_factor alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure smooth_decay_condition four_theta_identity_degree_g unit_factor_two extremal_vector_structure Dual)

section
variable {κ : Type} [Fintype κ]
def height_realization_at_t (v : κ → ℂ) (t : ℝ) : Prop := ∃ (K : vector_field_and_frame_conditions) (_ : NumberField K) (x : κ → K) (s : ℂ), s ≠ 0 ∧ x ≠ 0 ∧
  (∀ i, v i = s * x i) ∧ Height.logHeight x = t * Module.finrank ℚ K
def polynomial_data_structure (v : κ → ℂ) : Prop := ∃ t, height_realization_at_t v t
def minimal_height_height_bounds_and_theta_series_approximation (v : κ → ℂ) : ℝ := sInf {t | height_realization_at_t v t}
end
def quotient_ker_one_minus_sigma_mod_range : Prop := (∀ (κ : Type) [Fintype κ] (v : κ → ℂ), (∀ t, height_realization_at_t v t → minimal_height_height_bounds_and_theta_series_approximation v = t ∧ 0 ≤ t) ∧
    (polynomial_data_structure v ↔ v ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (v i / v j)) ∧ (∀ σ : ℂ ≃+* ℂ, minimal_height_height_bounds_and_theta_series_approximation (fun i => σ (v i)) = minimal_height_height_bounds_and_theta_series_approximation v) ∧
    ∀ (k : vector_field_and_frame_conditions) [NumberField k] (y : κ × κ → k), v ≠ 0 → (∀ i, (y i : ℂ) = scaling_factor_existence v i) →
      minimal_height_height_bounds_and_theta_series_approximation v ≤ ht y ∧ ht y ≤ Fintype.card κ ^ 2 * minimal_height_height_bounds_and_theta_series_approximation v) ∧
  ∀ (K : vector_field_and_frame_conditions) [NumberField K] (ι : Type) [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (x : ∀ i, κ i → K) (a : ι → ℤ)
    (c : ℝ), (∀ i, x i ≠ 0) → (∀ v : AbsoluteValue K ℝ, ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ c) →
    (∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ 0) →
      ∑ i, a i * minimal_height_height_bounds_and_theta_series_approximation (fun j => (x i j : ℂ)) ≤ c

structure bounded_by_s_class {𝔸 Λ Γ : Type} [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
    (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ) : Prop where
  one : 1 ≤ K ∧ 1 ≤ lam
  even : ∀ a, φ (-a) = φ a
  base_case_trivial_2 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m, φ a * φ b * φ c * φ d ≤
    K * (φ (a + y + H • j m) * φ (b + y + H • j m) * φ (c + y + H • j m) * φ (d + y + H • j m))
  le : ∀ a m, φ (a + j m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + j m) = ψ a
  up : ψ 0 ≤ lam
  cls : ∀ m, ∃ m', 1 ≤ lam * φ (j (m + (2 : ℤ) • m'))
def lie_algebra_padic_definitions : Prop := ∃ e : ℕ, ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), bounded_by_s_class j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def definable_x (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (P : ι → ℝ) (a : ι → Fin N) : ℂ :=
  structure_morphism_data E (apply_group_element_at_index N fun i => ((a i : ℕ) : ℤ)) θ P
def triangular_action_conditions : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, section_retraction_structure E J θ → four_theta_identity_degree_g g E θ →
  (∀ P, ∃ c, structure_morphism_data E (unit_factor_two c) θ P ≠ 0) ∧ ∀ (M : ℕ) (b : ℝ), 4 ∣ M → 0 < M → 1 ≤ b →
    (∀ a a', definable_x E θ M 0 a ≠ 0 → ‖definable_x E θ M 0 a'‖ ≤ b * ‖definable_x E θ M 0 a‖) →
    ∀ P x, ∃ c, ‖θ x‖ ≤ (2 ^ Fintype.card ι * b) ^ 100 * ‖structure_morphism_data E (unit_factor_two c) θ P‖
def height_bound_implications : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ (E : Matrix ι ι ℤ) J θ g,
  section_retraction_structure E J θ → four_theta_identity_degree_g g E θ → g ≤ Fintype.card ι → polynomial_data_structure (definable_x E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ polynomial_data_structure (definable_x E θ M P)) ∧ (∀ a, evaluate_over_D a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → polynomial_data_structure (definable_x E θ N P) ∧
      minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ N P) ≤ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M P) + c * (minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M (P + Q)) + minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M (P - Q)) - 2 * minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M P) - 2 * minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M Q)| ≤
        c * (minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M 0) + 1)
def range_el_three_inr : Prop := ∀ (A : Type) [AddCommGroup A] [Module ℚ A] (h : A → ℝ) (C : ℝ), (∀ x, 0 ≤ h x) →
  (∀ x y, |h (x + y) + h (x - y) - 2 * h x - 2 * h y| ≤ C) → ∃ B : A →ₗ[ℚ] A →ₗ[ℚ] ℝ, (∀ x y, B x y = B y x) ∧
    ∀ x, 0 ≤ B x x ∧ |B x x - h x| ≤ C
def projective_three_points : Prop := ∀ g (A : matrix_quadratic_form_bounds.matrix_over g ℤ) (D : ℕ), 0 < D → Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ →
  ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, ∀ τ' ∈ matrix_quadratic_form_bounds.symm_implies g, matrix_quadratic_form_bounds.toR (matrix_quadratic_form_bounds.omega_is_good A) * matrix_quadratic_form_bounds.cast_to_complex τ = matrix_quadratic_form_bounds.cast_to_complex τ' * matrix_quadratic_form_bounds.toR (matrix_quadratic_form_bounds.omega_is_good A) →
  ∃ (s : ℂ) (n : (matrix_quadratic_form_bounds.fin_g_coproduct g → Fin (2 * D)) → ℤ) (x : (matrix_quadratic_form_bounds.fin_g_coproduct g → Fin (2 * D)) → matrix_quadratic_form_bounds.fin_g_coproduct g → ℤ), s ≠ 0 ∧ ∀ y,
    s * matrix_quadratic_form_bounds.gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ' ((D : ℝ)⁻¹ • matrix_quadratic_form_bounds.toR (matrix_quadratic_form_bounds.omega_is_good A) *ᵥ y) =
      ∑ m, exp_decay_factor (n m / (8 * D ^ 4)) * structure_morphism_data (-J (Fin g) ℤ) (apply_group_element_at_index (2 * D ^ 2) (x m)) (matrix_quadratic_form_bounds.gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) y
def bilinear_trace_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒜 : Submodule ℚ (ι → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ)
  (f f' : 𝒜 →ₗ[ℚ] 𝒜) (φ φ' : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ), (∀ x y, B x y = B y x) → (∀ x, 0 ≤ B x x) →
  (∀ x, (f x : ι → ℝ) = bilinear_form_shift_operator.map_to_real_x φ *ᵥ x ∧ (f' x : ι → ℝ) = bilinear_form_shift_operator.map_to_real_x φ' *ᵥ x) → (∀ x y, B x (f y) = B (f' x) y) →
  Q.PosDef → (bilinear_form_shift_operator.map_to_real_x φ)ᵀ * Q = Q * bilinear_form_shift_operator.map_to_real_x φ' → ∀ x, B (f x) (f x) ≤ ((φ' * φ).trace : ℚ) * B x x
def height_submodule_with_symplectic_action : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, polynomial_data_structure (matrix_quadratic_form_bounds.rational_theta_series M τ) →
  ∃ (𝒜 : Submodule ℚ (matrix_quadratic_form_bounds.fin_g_coproduct g → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ), (∀ P, P ∈ 𝒜 ↔ polynomial_data_structure (witt_index_inr_inr_inr_inl M τ P)) ∧ (∀ x y, B x y = B y x) ∧
    (∀ a, ∃ h : evaluate_over_D a ∈ 𝒜, B ⟨_, h⟩ ⟨_, h⟩ = 0) ∧ ∀ x : 𝒜, 0 ≤ B x x ∧ B x x ≤ minimal_height_height_bounds_and_theta_series_approximation (witt_index_inr_inr_inr_inl M τ x) + c * (minimal_height_height_bounds_and_theta_series_approximation (matrix_quadratic_form_bounds.rational_theta_series M τ) + 1) ∧
      (∀ N, 0 < N → M ∣ N → polynomial_data_structure (witt_index_inr_inr_inr_inl N τ x) ∧ minimal_height_height_bounds_and_theta_series_approximation (witt_index_inr_inr_inr_inl N τ x) ≤ B x x + c * (minimal_height_height_bounds_and_theta_series_approximation (matrix_quadratic_form_bounds.rational_theta_series M τ) + 1)) ∧
      ∀ φ : matrix_quadratic_form_bounds.matrix_over g ℤ, matrix_quadratic_form_bounds.cast_to_complex τ * matrix_quadratic_form_bounds.toR (matrix_quadratic_form_bounds.omega_is_good φ) = matrix_quadratic_form_bounds.toR (matrix_quadratic_form_bounds.omega_is_good φ) * matrix_quadratic_form_bounds.cast_to_complex τ → ∃ y : 𝒜,
        (y : matrix_quadratic_form_bounds.fin_g_coproduct g → ℝ) = matrix_quadratic_form_bounds.toR (matrix_quadratic_form_bounds.omega_is_good φ) *ᵥ x ∧ B y y ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * B x x

def poly_q : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (f : (ι → ℝ) → ℂ) (β a : ℝ) (q w : ι → ℝ) (R : ℕ),
  smooth_decay_condition E J f → (∀ x, ‖f x‖ ≤ β) → 0 ≤ norm_sq_of_bounded_degree E J w → 60 * R * norm_sq_of_bounded_degree E J w ≤ 1 →
  (∀ j : ℤ, |a + j| ≤ R → f (q + (a + j) • w) = 0) → ∀ t : ℝ, |t| ≤ R → ‖f (q + t • w)‖ ≤ β * Real.exp (-(R / 2))
def lie_adjoint_and_bilinear_forms : Prop := ∀ (K : vector_field_and_frame_conditions) [NumberField K] [IsGalois ℚ K] (G R : Type) [Group G] [Fintype G] [Fintype R]
  (s : G →* (K ≃ₐ[ℚ] K)) (d r : ℕ) (x : Fin r → R → K) (A : Matrix (Fin r) (Fin r) K) (η : ℝ) (γ : G → ℝ),
  Module.finrank ℚ K ≤ d * Nat.card s.range → A.det ≠ 0 → 0 ≤ η →
  (∀ i j (v : AbsoluteValue K ℝ), v (A i j) ≤ ⨆ a, v (x j a)) → (∀ j, minimal_height_height_bounds_and_theta_series_approximation (fun a => (x j a : ℂ)) ≤ η) →
  (∀ σ, ‖(s σ A.det : ℂ)‖ ≤ r ^ r * Real.exp (-γ σ) * ∏ j, ⨆ a, ‖(s σ (x j a) : ℂ)‖) →
    ∑ σ, γ σ ≤ d * Nat.card G * (r * (η + Real.log r))
def equivariance_condition_height_bounds_and_theta_series_approximation (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) (w : ι → ℝ) (c : ι → ℤ) : Prop :=
  (∀ j : ℤ, ∃ s : ℂ, ∀ a, σ (structure_morphism_data E (apply_group_element_at_index N a) θ (((j : ℝ) / N) • w)) =
    s * structure_morphism_data E (apply_group_element_at_index N (u *ᵥ a)) θ (((j : ℝ) / N) • (w + evaluate_over_D c))) ∧
  ∀ a b, σ (exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N a) (apply_group_element_at_index N b) / 2)) = exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N (u *ᵥ a)) (apply_group_element_at_index N (u *ᵥ b)) / 2)
def gaussian_sum_period_domain : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : vector_field_and_frame_conditions) [NumberField k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℝ), section_retraction_structure E J θ → 0 < N' → 1 ≤ η →
  (∀ a : ι → ℤ, N' • a ∈ L) → (∀ i, Dual E L (y i)) → 60 * R * norm_sq_of_bounded_degree E J w ≤ 1 →
  (∀ σ : ℂ ≃+* ℂ, (∀ x ∈ k, σ x = x) → ∀ N, 0 < N → ∃ u, ∃ b ∈ L, equivariance_condition_height_bounds_and_theta_series_approximation E θ N σ u w b ∧ ∀ a ∈ L, u *ᵥ a ∈ L) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → polynomial_data_structure (definable_x E θ N ((t : ℝ) • w)) ∧ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ h, ‖θ x‖ ≤ Real.exp η * ‖structure_morphism_data E (unit_factor_two h) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a ∈ L, ∑ i, ξ i * structure_morphism_data E (y i) θ (((j : ℝ) / 2 ^ n) • w + evaluate_over_D a) = 0
def least_value_vanishing : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
  (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) W, 0 < N → (∀ a : ι → ℤ, N • a ∈ L) → (∀ i, smooth_decay_condition E J (f i)) →
  IsLeast (extremal_vector_structure J w) W → (∀ n : ℕ, ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L,
    ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + evaluate_over_D a) = 0) → ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ x ∈ W, ∑ i, ξ i * f i x = 0
def definable_lattice_transfer : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def torsion_bound_number_field : Prop := ∃ c : ℕ, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
def unit_adjoin_hypothesis : Prop := matrix_quadratic_form_bounds.divisibility_base_property → matrix_quadratic_form_bounds.self_referential_property → matrix_quadratic_form_bounds.gaussian_sum_period_domain.h_main_conjunction → matrix_quadratic_form_bounds.gaussian_sum_period_domain.ad_cubed_eq_ad → matrix_quadratic_form_bounds.gaussian_sum_period_domain.dvr_uniformizer_order → bilinear_form_shift_operator.A_succ2_E1 → bilinear_form_shift_operator.functor_preserves_fn → compatibility_closure_properties → quotient_ker_one_minus_sigma_mod_range → triangular_action_conditions → height_submodule_with_symplectic_action → gaussian_sum_period_domain → least_value_vanishing → gaussian_lipschitz_bound

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
