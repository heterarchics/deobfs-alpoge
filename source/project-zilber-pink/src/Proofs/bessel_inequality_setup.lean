import Proofs.zero_locus_degree_bound
import Proofs.linear_form_interpolation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H
open MvPolynomial W V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

section
variable {κ : Type} [Fintype κ]
abbrev int_weight_to_lie (v : κ → ℂ) : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra →+* ℂ := eval₂Hom combined_structural_conditions_analytic_coordinate_subalgebra.subtype v
abbrev twisted_eval_hom (σ : ℂ ≃+* ℂ) (v : κ → ℂ) : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra →+* ℂ := eval₂Hom (σ.toRingHom.comp combined_structural_conditions_analytic_coordinate_subalgebra.subtype) v
def spectral_gap_data (B : ℝ) (Q : ℕ) (f : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) : Prop := f.totalDegree ≤ Q ∧ ∀ σ v, ‖twisted_eval_hom σ v f‖ ≤ Real.exp B * (1 + ‖v‖) ^ Q
def bounded_height_algebraic_element (B : ℝ) (k : ℕ) (a : ℂ) (x : κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra), P.Monic ∧ P.eval₂ (int_weight_to_lie x) a = 0 ∧
  ∀ σ v t, P.eval₂ (twisted_eval_hom σ v) t = 0 → ‖t‖ ≤ Real.exp B * (1 + ‖v‖) ^ k
end
def valuation_embedding_counting : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Q k k' : ℕ) (B : ℝ)
  (a a' p h : MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra) (b b' : Λ → MvPolynomial κ combined_structural_conditions_analytic_coordinate_subalgebra), Fintype.card κ ≤ n → Fintype.card Λ ≤ Q → k ≤ Q → 0 < k → 0 ≤ B →
  AlgebraicIndependent algebraic_closure_Q_in_C (ω ∘ j) → (∀ o, triangular_group_structure Q (ω ∘ j) (ω o) ∧ bounded_height_algebraic_element B Q (ω o) (ω ∘ j)) → spectral_gap_data B Q a → spectral_gap_data B Q a' → int_weight_to_lie ω a' ≠ 0 →
  int_weight_to_lie ω p ≠ 0 → (∀ l, spectral_gap_data B Q (b l) ∧ spectral_gap_data B Q (b' l) ∧ int_weight_to_lie ω (b' l) ≠ 0) →
  (∀ i, ∃ l l', int_weight_to_lie ω (b l') ≠ 0 ∧ (int_weight_to_lie ω (b l') / int_weight_to_lie ω (b' l') - int_weight_to_lie ω (b l) / int_weight_to_lie ω (b' l)) * ω (j i) = int_weight_to_lie ω (b l') / int_weight_to_lie ω (b' l')) →
  (∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, int_weight_to_lie v a' ≠ 0 → int_weight_to_lie v p ≠ 0 → ∀ ρ : ℝ, 1 ≤ ρ →
    (∀ l, int_weight_to_lie v (b' l) ≠ 0 ∧ ‖int_weight_to_lie v (b l) / int_weight_to_lie v (b' l)‖ ≤ ρ) →
      ‖int_weight_to_lie v a / int_weight_to_lie v a'‖ ^ N * ‖int_weight_to_lie v p‖ ≤ K * ρ ^ (k * N + k') * ‖int_weight_to_lie v h‖) →
  ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((Q + B + 2) ^ c) d ∧ Le ((Q + B + 2) ^ c) k (d * (int_weight_to_lie ω a / int_weight_to_lie ω a'))
    fun o : Option Λ => o.elim 1 fun l => int_weight_to_lie ω (b l) / int_weight_to_lie ω (b' l)
def ratio_sequence {e : ℕ} (s : Fin (e + 1) → ℂ) (j : Fin e) : ℂ := s j.succ / s 0
def auxiliary_integral_condition : Prop := universal_tuple_predicate fun c D _ M w z Δ => ∀ A (M' k : ℕ) a y, symmetric_matrix_def z A → 0 < M' → M ∣ M' → D.symplectic_change_of_basis M' (w * k) a →
  vector_entries_in_subalgebra D.X (fun x (o : Option _) => o.elim (a x) (sc_from_ack_two z A x)) y → sc_from_ack_two z A y 0 ≠ 0 ∧ AlgebraicIndependent algebraic_closure_Q_in_C (ratio_sequence (sc_from_ack_two z A y)) ∧
    (IsIntegral (main_structure_holds (ratio_sequence (sc_from_ack_two z A y))) (a y / sc_from_ack_two z A y 0 ^ k) → triangular_group_structure ((Δ + M' + k + 2) ^ c) (ratio_sequence (sc_from_ack_two z A y)) (a y / sc_from_ack_two z A y 0 ^ k) ∧
      Int (Set.univ : Set Unit) algebraic_closure_Q_in_C k (fun _ => a y / sc_from_ack_two z A y 0 ^ k) fun _ => (Fin.cons 1 (ratio_sequence (sc_from_ack_two z A y)) : Fin (derivation_as_end D + 1) → ℂ))
def main_implies_auxiliary : Prop := m_def_5 → auxiliary_integral_condition

section
variable {e : ℕ} (q : Fin e → MvPolynomial (Fin e) combined_structural_conditions_analytic_coordinate_subalgebra) (x : Fin e → ℂ)
def kl_pair_conditions (f : Fin e → ℂ) : Prop := ∀ j, int_weight_to_lie (x + Pi.single j (f j)) (q j) = 0
def auxiliary_structure_hypotheses_transcendence_flatness_framework (B : ℝ) (w : ℕ) (a : ℂ) : Prop := (∀ O : ValuationSubring ℂ, ∃ f, kl_pair_conditions q x f ∧ a * (∏ j, f j) ^ w ∈ O) ∧
  ∀ φ : ℂ ≃+* ℂ, ∃ f, kl_pair_conditions q x f ∧ ‖φ (a * (∏ j, f j) ^ w)‖ ≤ Real.exp B
end
def covering_map_height_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M w : ℕ) β (s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ) a (𝒰 : Set _) (N : ℕ), 0 < M → 3 ∣ M → cartan_matrix_condition D β →
  (∀ j, D.symplectic_change_of_basis M w (s · j)) → D.symplectic_change_of_basis M w a → IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) 𝒰 →
  (∀ y ∈ D.X, ∀ l : ℂ, l • s y ∈ 𝒰 → taylor_determinant D β s y ≠ 0) → ∃ K ≥ 0, ∀ y ∈ D.X, ∀ ψ : (Fin (derivation_as_end D) → ℂ) → Fin (derivation_as_end D) → ℂ, s y 0 ≠ 0 →
    ψ 0 = ratio_sequence (s y) → DifferentiableOn ℂ ψ (Metric.ball 0 1) → (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) →
      ‖a y‖ ^ (N * (derivation_as_end D + 1)) * ‖s y 0 ^ (derivation_as_end D + 1) * (fderiv ℂ ψ 0).det‖ ^ (w * (N + 1) * (derivation_as_end D + 1) + 1) ≤
        K * ‖taylor_determinant D β s y‖ ^ (w * (N + 1) * (derivation_as_end D + 1))
def main_hypothesis_implication : Prop := m_def_5 → matrix_determinant_diophantine_approximation.compact_escape_bound → jacobian_determinant_bound_smoothness_elimination_density → covering_map_height_bound

end almost_complex_lattice_automorphic.smoothness_elimination_density.H
