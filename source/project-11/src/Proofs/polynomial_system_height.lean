import Proofs.witt_poly_transfer
import Proofs.homogeneous_polynomial_vanishing

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module _root_.diophantine_approximation_height_bounds
open multivariate_polynomial_homogeneous.number_field_height_closure (witt_polynomial_ring witt_divisibility_property witt_poly_algebra_map witt_poly_invertibility_element witt_coeff_power
    witt_poly_element)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def auxiliary_existence_condition_height_function_properties (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (witt_polynomial_ring K n (α ⊕ β)), 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => n) K 1 k,
      witt_poly_invertibility_element p K n den ^ E * (Q - witt_coeff_power p K n u ^ a * B) ∈
        bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k (witt_poly_element p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      witt_poly_invertibility_element p K n den ^ E * map_stab p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k (witt_poly_element p K n den num)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k

def finite_family_existence_condition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → witt_polynomial_ring K n (α ⊕ β)) (A : Fin m → witt_polynomial_ring K n α)
      (h : MvPolynomial σ K),
    (∀ i, P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ ∧ P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ R i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
      witt_divisibility_property p K n den num (P i - witt_coeff_power p K n u * R i)) ∧
    h ≠ 0 ∧ h.IsHomogeneous κ ∧
    witt_divisibility_property p K n den num
      (witt_poly_invertibility_element p K n den * map_stab p _ K (rename (fun s => Sum.inl (e s)) h) -
        ∑ i, witt_poly_algebra_map p K n .inl (A i) * P i)

structure number_field_solution_data {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) : Prop where
  discr : bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ ρ * J
  small : ∀ g, bounded_height_framework.height_bound_monomial_system.log_house (c g) ≤ ρ * J
  size : ∀ l, bounded_height_framework.height_bound_monomial_system.log_house (z l) ≤ τ l * J ∧ τ l ≤ k
  positive_det_nonzero_entry : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z ∘ .inl) den ≠ 0
  rel : ∀ l, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z ∘ .inl) den * z (.inr l) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ bounded_height_framework.negation_vector M ≤ k * J

def homogeneous_vanishing_with_coefficient_bound {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧
    (∀ a, bounded_height_framework.height_bound_monomial_system.log_house (H.coeff a) ≤ r) ∧ eval y H = 0

abbrev variable_index_type_height_function_properties (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def polynomial_system_construction {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    β ⊕ Bool ⊕ μ × μ → MvPolynomial (variable_index_type_height_function_properties α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev secondary_index_type (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2

abbrev numerator_index_type_height_function_properties (ζ φ : Type) : Type := Option (φ × Bool × ζ)

def secondary_index_type.secondary_index_pair {ι φ : Type} (f : φ) (s : Bool) : secondary_index_type ι φ :=
  .inr (.inl (f, if s then 1 else 0))

def secondary_index_type.witt_index_singleton {σ ν φ : Type} (o : Option σ) : secondary_index_type (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def weighted_sum_expression_height_function_properties {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : secondary_index_type ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4) (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (secondary_index_type.secondary_index_pair f s) ^ A * D *
    ∏ f' ∈ Finset.univ.erase f, β f'

def unit_equivalence_and_divisibility_condition {γ ι ζ φ : Type} [Fintype φ] (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ secondary_index_type ι φ) ℤ)
    (num : numerator_index_type_height_function_properties ζ φ → MvPolynomial (Option γ ⊕ secondary_index_type ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : secondary_index_type ι φ → R),
    (IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → polynomial_eval_via_hom c t Θ 𝒜.W = 0 →
      let D := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D
      let β := fun f => polynomial_eval_via_hom c t Θ (𝒜.β f)
      (IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
        (∀ f, IsUnit (β f)) ∧ (∀ f s, IsUnit (x (secondary_index_type.secondary_index_pair f s))) ∧
        (∀ j, IsUnit (x (.inr (.inr j)))) ∧ IsUnit (weighted_sum_expression_height_function_properties A x D β 2 true)) ∧
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x den * x (.inl none) ^ e * ∏ f, β f =
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) *
          weighted_sum_expression_height_function_properties A x D β 2 true ∧
      (IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x den) → ∀ w : numerator_index_type_height_function_properties ζ φ → R,
        (∀ l, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x den * w l = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (num l)) ↔
          (∀ f s i, D * w (some (f, s, i)) =
              x (secondary_index_type.secondary_index_pair f s) * polynomial_eval_via_hom c t Θ (𝒜.z f i)) ∧
          x (.inr (.inr 1)) * weighted_sum_expression_height_function_properties A x D β 2 true =
            x (.inr (.inr 0)) *
              (weighted_sum_expression_height_function_properties A x D β 3 false + w none * weighted_sum_expression_height_function_properties A x D β 2 true))

def minkowski_lattice_point_existence_height_function_properties_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F

def denominator_clearing_existence_height_function_properties_2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ bounded_height_framework.height_bound_monomial_system.log_house (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
