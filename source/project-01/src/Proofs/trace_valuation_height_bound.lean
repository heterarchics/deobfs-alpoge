import Proofs.charpoly_trace_height_bound

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.height_bound_main_2
open MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

def linear_map_s_operation : Prop := ∀ (F E γ σ : Type) [Field F] [Field E] [Algebra F E] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] (s r : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (π : E →ₗ[F] F)
  (c : γ → F) (t : Fin s → F) (ϑ : F),
  (∀ (w : γ ⊕ Fin s → E) l,
    π (𝒮.partial_derivative_log_ratio (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w l) = 𝒮.partial_derivative_log_ratio c t ϑ (π ∘ w) l) ∧
  ∀ w : γ → E, 𝒮.pderivative_vanishing_condition ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w →
    𝒮.pderivative_vanishing_condition ρ c t ϑ (π ∘ w)

def integral_dependence_existence_property : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] [Field E] [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ (c : γ → F)
  (B : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ h_total_degree_bound_6 (D : 𝓞 F),
  𝒮.integral_dependence_condition ρ (algebraMap F E ∘ c) n z q t₀ h_total_degree_bound_6 → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → (∀ φ : F →+* ℂ, ‖φ (D : F)‖ ≤ Real.exp B) →
  (∀ x ∈ y, IsIntegral ℤ (algebraMap F E (D : F) * x) ∧
    ∀ τ : E →+* ℂ, ‖τ (algebraMap F E (D : F) * x)‖ ≤ 2 * Real.exp B) →
  ∀ (t : Fin s → F) (ϑ : F), 𝒮.analytic_extension_into_cone c t ϑ → ∀ b I (u : Fin s → E), 𝒮.det_update_col_def c t ϑ I ≠ 0 →
    (∀ j, 𝒮.partial_derivative_log_ratio (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) (I j) = 0) →
    ∀ l, ∃ (e : Fin n → Fin N → E) (f : Fin n → Fin N → F),
      (∀ k j, IsIntegral ℤ (e k j) ∧ ∀ τ : E →+* ℂ, ‖τ (e k j)‖ ≤ 2 * Real.exp ((n - k : ℕ) * B)) ∧
      (∀ k j (w : FinitePlace F), (∀ I', w (𝒮.det_update_col_def c t ϑ I') ≤ w (𝒮.det_update_col_def c t ϑ I)) → w (f k j) ≤ 1) ∧
      (∀ k j (w : InfinitePlace F), (∀ I', w (𝒮.det_update_col_def c t ϑ I') ≤ w (𝒮.det_update_col_def c t ϑ I)) → w (f k j) ≤ 1) ∧
      (algebraMap F E (D : F) *
          𝒮.partial_derivative_log_ratio (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l) ^ n +
        ∑ k, (∑ j, e k j * algebraMap F E (f k j)) * (algebraMap F E (D : F) *
          𝒮.partial_derivative_log_ratio (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l) ^ (k : ℕ) = 0

def trace_valuation_bound_property : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E] (s r n N : ℕ)
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ (c : γ → F) (B R : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ h_total_degree_bound_6 (D : 𝓞 F)
  (ω : E), 𝒮.integral_dependence_condition ρ (algebraMap F E ∘ c) n z q t₀ h_total_degree_bound_6 → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
  (∀ φ : F →+* ℂ, ‖φ (D : F)‖ ≤ Real.exp B) →
  (∀ x ∈ y, IsIntegral ℤ (algebraMap F E (D : F) * x) ∧
    ∀ τ : E →+* ℂ, ‖τ (algebraMap F E (D : F) * x)‖ ≤ 2 * Real.exp B) →
  IsIntegral ℤ ω → (∀ τ : E →+* ℂ, ‖τ ω‖ ≤ R) →
  ∀ (t : Fin s → F) (ϑ : F), 𝒮.analytic_extension_into_cone c t ϑ → ∀ b,
    𝒮.pderivative_vanishing_condition ρ c t ϑ (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) ∧
    ∀ I v, 𝒮.det_update_col_def c t ϑ I ≠ 0 →
      (∀ j, 𝒮.partial_derivative_log_ratio c t ϑ
        (Sum.elim (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.det_update_col_def c t ϑ I') ≤ w (𝒮.det_update_col_def c t ϑ I)) →
        w (𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) v) l) ≤
          1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.det_update_col_def c t ϑ I') ≤ w (𝒮.det_update_col_def c t ϑ I)) →
        w (𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) v) l) ≤
          finrank F E * (R * (2 * (2 * N * Real.exp B)))

def inner_product_norm : Prop := linear_map_s_operation → integral_dependence_existence_property → finite_place_trace_bound → geometric_sum_root_bounds → trace_valuation_bound_property

def trace_replacement_property : Prop := ∀ (F γ σ E : Type) [Field F] [CharZero F] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] [Field E] [Algebra F E] [FiniteDimensional F E] (s r : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → F)
  (y : Finset E) (z : Fin (card σ) → γ → E) (t₀ : Fin s → E) (h_total_degree_bound_6 : E) (Ω : Finset E), (∀ b k, z b k ∈ y) →
  (∀ ω ∈ Ω, ω ∈ Algebra.adjoin F (y : Set E)) →
  Subalgebra.toSubmodule (Algebra.adjoin F (y : Set E)) ≤ Submodule.span F (Ω : Set E) →
  𝒮.bounded_basis_structure (algebraMap F E ∘ c) t₀ h_total_degree_bound_6 z → ∃ if_then_pick : Fin (card σ) → Option (E × Fin (card σ)),
    (∀ b p, if_then_pick b = some p → p.1 ∈ Ω) ∧ 𝒮.bounded_basis_structure (algebraMap F E ∘ c) t₀ h_total_degree_bound_6 fun b k =>
      algebraMap F E ((if_then_pick b).elim 0 fun p => Algebra.trace F E (p.1 * z p.2 k))

def secondary_hypothesis_chain : Prop := trace_span_decomposition → trace_replacement_property

def final_hypothesis_chain : Prop := norm_degree_bound → height_field_embedding → adjoin_power_span_bound → trace_replacement_property → trace_valuation_bound_property →
  bounded_height_framework_2.additive_point_functor.algebraic_integer_approximation

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.height_bound_main_2
