import Proofs.gauss_norm_height_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical

section

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def eta_set_definition {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type) (w : Ω) : Set F :=
  {η | η ∈ X.R 2 0 ∧ frame_sup_norm_reduced_basis_valuation X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ e, b e ≤ b w ∧ ∃ a ∈ M.computable_with_exp_bound β, ∃ a' ∈ M.computable_with_exp_bound β,
    η * M.gen X β ^ 2 - algebraMap Ω F e = M.par β * a + M.par (S.H_dominates_image β) * a'}

variable (L) in
def approximability_condition {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S)
  (P : Finset S.dependent_pair_type) (w : Ω), good_model_structure_scheme_height_bounds X b M P ∧ (∀ β ∈ P, M.approx_condition_D b β w) ∧
    (2 * genus_2 Ω F - 2) * drop (norm_closure b (eta_set_definition X b M P w))
      (norm_closure b (eta_set_definition X b M P w) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
        3 * ∑ β ∈ P, neg_log (b w) ^ 2 / M.edge_length β ≤ y + ε

end

def main_conjecture_statement_scheme_height_bounds_2 : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω)
  (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → good_element_condition_growth_sequence_moments d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → frame_deriv_sum C.X a η = 0) →
    ∀ φ : ring_hom_data L t → ℝ, finite_dg_structure φ → (∀ b, approximability_condition L C.X b.1 ξ (φ b)) → C.scaled_la_minus_delta ≤ step_mean φ

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K)

def represents {n : ℕ} (e : Fin n → K) (ν : ℕ) (t : ℕ → ℝ) (φ : K) : Prop :=
  ∃ c : Fin n → k, φ = ∑ j, c j • e j ∧ ∀ j : Fin n, j < ν → v (c j) ≤ t j

structure section_data {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ) (m : ℕ → ℕ) (δ : ℝ) : Prop where
  wr : ∀ i i' l, represents v (G (2 * n₀ + n₁ + 1)) ν (fun j => Real.exp δ * v q ^ m j)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, ν ≤ i → represents v (G (2 * n₀ + n₁ + 1)) ν (fun _ => Real.exp δ * v q)
    (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

def linear_functional_approximation_property : Prop := uniform_statement_scheme_scheme_height_bounds fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = prod_mk_2 X b (u a) η) →
    approximability_condition L X β ξ ((2 * genus_2 Ω F - 2) * sup_det_log_bound (fun a => β a) b u r)

def main_inductive_bound_property_scheme_height_bounds : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  uniform_statement_scheme_scheme_height_bounds fun L Ω F _ _ _ _ _ X β s b => genus_2 Ω F = g → ∀ (r ν : ℕ) (m : ℕ → ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (α δ θ : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    0 ≤ α → α ≤ 1 → 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = prod_mk_2 X b (u a) η) →
    step_case (fun a => β a) X b n₀ n₁ G q ν u δ θ → section_data (fun a => β a) X n₀ n₁ G q ν m δ →
      approximability_condition L X β ξ ((2 * g - 2) * (max θ (sup_det_log_bound (fun a => β a) b u 1 - α * power_ring_hom (fun a => β a) q) +
        sup_det_log_bound (fun a => β a) b u r - sup_det_log_bound (fun a => β a) b u 1) +
          3 * (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * power_ring_hom (fun a => β a) q + A * δ)

def hypotheses_conjunction_scheme_height_bounds : Prop := base_case_property_scheme_height_bounds ∧ norm_compatibility_property ∧ linear_functional_approximation_property ∧ main_inductive_bound_property_scheme_height_bounds

end bounded_height_framework.scheme_height_bounds
