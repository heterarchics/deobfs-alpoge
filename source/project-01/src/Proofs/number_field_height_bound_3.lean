import Proofs.lattice_height_reduction
import Proofs.iterate_growth_bounds_4

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.number_field_height_bound
open MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.field_jacobian_criterion_main (tale_point_data conductor_sum existence_of_auxiliary_data_solution_point_auxiliary_data sub_equiv_mapped_inductive)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

def height_bound_prop_number_field_height_bound : Prop := ∀ (K γ σ τ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ → K) (l : σ ⊕ Fin r) (w : τ → K)
  (g₀ : ℕ) (φ : γ ⊕ Fin s → τ), w ∘ φ = Sum.elim c t → ∀ ζ : γ → τ, w ∘ ζ = z → ∀ i : τ,
  bounded_univariate_poly_of_mv g₀ 𝒮.W → bounded_univariate_poly_of_mv g₀ 𝒮.B → bounded_univariate_poly_of_mv g₀ (𝒮.A l) → bounded_rational_expression g₀ w ϑ → 𝒮.analytic_extension_into_cone c t ϑ →
  bounded_rational_expression (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z 0) l)

def house_of_one_basic : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (r : ℕ) (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), tale_point_data 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ,
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → ∀ (𝒮 : structure_submodule_embedding_data γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.coeff_in_W_of_sum_mem c t ϑ = x →
  (∀ j l, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ (z' : Fin (card σ) → γ → F) (Λ : ℝ), 0 ≤ Λ → 𝒮.bounded_basis_structure c t ϑ z' →
  (∀ b, 𝒮.pderivative_vanishing_condition ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.det_update_col_def c t ϑ I ≠ 0 →
    (∀ j, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.det_update_col_def c t ϑ I') ≤ w (𝒮.det_update_col_def c t ϑ I)) →
        w (𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.det_update_col_def c t ϑ I') ≤ w (𝒮.det_update_col_def c t ϑ I)) →
        w (𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ) →
  sub_equiv_mapped_inductive 𝓛 c₀ x A (fun b l => x l * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) 0) l) Λ

def witness_descent_evaluation : Prop := option_elimination_reduction.transcendence_height_bounds → ∀ (a : ℕ) (G G' : ℕ → ℕ), matrix_reduction_relation a G G' →
  existence_of_integral_dependence_data a G → definability_of_solution_set a G → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] [Fintype ι] [Fintype κ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (ϑ : F) (x : σ ⊕ Fin r → F)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card σ + r ≤ a → 𝒮.size_bound_class ρ (G g) → 𝒮.good_hypotheses ρ c e →
  𝒮.analytic_extension_into_cone c (fun i => x (.inl (e i))) ϑ → 𝒮.coeff_in_W_of_sum_mem c (fun i => x (.inl (e i))) ϑ = x →
  card ι ≤ G (G (G g)) → (∀ i, bounded_height_number_field_conditions (G (G (G g))) (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (z : Fin (card σ) → γ → S) q t₀ h_total_degree_bound_6,
    𝒮.integral_dependence_condition ρ c (G (G g)) z q t₀ h_total_degree_bound_6 → option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz Y c) →
  has_small_degree_annihilator (2 ^ G' g) (x ∘ .inl) ∨ option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz Y (algebraMap F (AlgebraicClosure F) ∘ c)

def bounded_degree_extension_prop : Prop := option_elimination_reduction.diophantine_vanishing → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (s r n M : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, bounded_height_number_field_conditions M (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (y : ι → S), (∀ i, aeval (Sum.elim c y) (Y i) = 0) →
    ∃ (z : Fin (card σ) → γ → S) (q : _) (t₀ : _) (h_total_degree_bound_6 : S), 𝒮.integral_dependence_condition ρ c n z q t₀ h_total_degree_bound_6 ∧
      (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)) →
  option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (y : Finset E) (z : Fin (card σ) → γ → E)
    (q : _) (t₀ : _) (h_total_degree_bound_6 : E), 𝒮.integral_dependence_condition ρ (algebraMap F E ∘ c) n z q t₀ h_total_degree_bound_6 ∧
    finrank F E ≤ option_elimination_reduction.aux_bound_exp M M ^ M ∧ y.card ≤ M ∧
    (∀ u ∈ y, ht u ≤ option_elimination_reduction.aux_bound_exp M M ^ 3 * (1 + ∑ j, ht (c j))) ∧ (∀ b k, z b k ∈ y) ∧
    ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def tower_bound_exponent_number_field_height_bound (G : ℕ → ℕ) (g m r s : ℕ) : ℕ :=
  option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g))) ^ G (G (G g)) + G (G (G g)) +
    (G (G g) + 1) ^ ((m + r) ^ s + 1)

def height_bound_real_value (G : ℕ → ℕ) (g m r s : ℕ) (S e₀ : ℝ) : ℝ :=
  ((tower_bound_exponent_number_field_height_bound G g m r s : ℝ) + 2) ^ 6 *
    ((option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) + e₀)

def coefficient_product_bounds_2 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), matrix_reduction_relation a G G' → ∀ (g m r s : ℕ) (H e₀ S : ℝ), s ≤ m →
  (m + r + 1) ^ (m + 1) ≤ a → 1 ≤ H → 0 ≤ e₀ → 0 ≤ S → S ≤ G g * (G g * H) →
  height_bound_real_value G g m r s S e₀ ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * (H + |height_bound_real_value G g m r s S e₀|) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * H ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀)

def main_number_field_estimate : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), matrix_reduction_relation a G G' → ∀ (F γ σ : Type) [Field F] [NumberField F]
  [Fintype γ] [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), (card σ + r + 1) ^ (card σ + 1) ≤ a →
  tale_point_data 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ, (∀ i, 𝓛.ρ i = rename .inr (ρ i)) →
  ∀ (𝒮 : structure_submodule_embedding_data γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F) (Λ₀ Λ : ℝ),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.size_bound_class ρ (G g) → 0 ≤ Λ₀ → Λ₀ ≤ Λ → (∀ k, ht (c k) ≤ Λ) → 𝒮.analytic_extension_into_cone c t ϑ →
  𝒮.coeff_in_W_of_sum_mem c t ϑ = x → bounded_rational_expression (G g) (Sum.elim c x) ϑ →
  (∀ j l, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ z' : Fin (card σ) → γ → F, (∀ b k, ht (z' b k) ≤ Λ₀) → 𝒮.bounded_basis_structure c t ϑ z' →
  (∀ b, 𝒮.pderivative_vanishing_condition ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.det_update_col_def c t ϑ I ≠ 0 →
    (∀ j, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.det_update_col_def c t ϑ I') ≤ w (𝒮.det_update_col_def c t ϑ I)) →
        w (𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.det_update_col_def c t ϑ I') ≤ w (𝒮.det_update_col_def c t ϑ I)) →
        w (𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ₀) →
  existence_of_auxiliary_data_solution_point_auxiliary_data 𝓛 c₀ x A (G' g) Λ

def main_result_bundle : Prop := main_number_field_estimate → witness_descent_evaluation → bounded_degree_extension_prop → coefficient_product_bounds_2 →
  bounded_height_framework_2.additive_point_functor.number_field_height_bound

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.number_field_height_bound
