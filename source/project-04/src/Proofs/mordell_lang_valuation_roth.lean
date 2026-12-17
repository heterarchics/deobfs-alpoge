import Proofs.iterate_alg_hom_derivations
import Proofs.approximation_data_structure
import Proofs.roth_valuation_reduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

def generic_freeness_condition_reduction_valuation_roth : Prop := ∀ (S : graded_system dual_algebraic_closure_Q) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] (T : differential_structure S Ω),
  (∀ β, multivariate_ideal_membership {u | ¬ T.separates_points_by_algebra_maps u β}) ∨ ∃ s E m β, T.good_set_condition_tower_derivations s E m β
def bounded_height_condition_reduction_valuation_roth : Prop := ∀ t, ∃ C : ℕ, ∀ (S : graded_system dual_algebraic_closure_Q) (x) (σ : ultrafilter_limit_structure_reduction_valuation_roth) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω]
  (T : dynamical_system_data S x σ Ω), S.strong_nondegeneracy x → T.t = t → ∀ (u n : ℕ) (ι : Type) [Fintype ι] (a : ι → Ω), (∀ i, a i ∈ T.A u n) →
    σ.norm_tuple (T.e.val ∘ a) ≤ C * n * σ.norm_tuple (T.e.val ∘ T.w u)
def local_data_structure_discriminant_height_main : Prop := ∀ (S : graded_system dual_algebraic_closure_Q) (x) (σ : ultrafilter_limit_structure_reduction_valuation_roth) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω]
  (T : dynamical_system_data S x σ Ω), S.strong_nondegeneracy x → (∀ β, multivariate_ideal_membership {u | ¬ T.separates_points_by_algebra_maps u β}) → ∀ (l : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
    multivariate_ideal_membership {u | ¬ σ.nested_eliminate.mass {q | ∃ τ : Ω ≃ₐ[dual_algebraic_closure_Q] Ω, (∀ a ∈ T.field_tower_derivations u, τ a = a) ∧ ∃ a ∈ quotient_set_of_family (τ ∘ T.w (u + l)),
      T.e.val a ∉ σ.nested_eliminate.entropy_condition q} ≤ ε * σ.norm_tuple (T.e.val ∘ T.w u)}
def valuation_lower_bound_condition_reduction_valuation_roth : Prop := ∀ (S : graded_system dual_algebraic_closure_Q) (x) (D), S.strong_nondegeneracy x → S.is_good_prime D → Hom D → ¬ S.finite_preimage_x D → ∃ (i₁ : ℕ) (c : ℝ≥0∞), c ≠ 0 ∧
  ∀ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (n : σ.I → ℕ), σ.ultraproduct_valuation_hierarchy S.d n →
    (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.iterate_eval S x n) P = 0 → P ∈ S.I) → c * σ.norm_tuple (σ.iterate_eval S x n) ≤
      σ.nested_eliminate.mass {q | ∃ i ≤ i₁, ∀ P ∈ D, (σ.nested_eliminate.O q).valuation (aeval (S.ack_le_add_iter^[i] (σ.iterate_eval S x n)) P) < 1}
def uniqueness_from_valuation_condition : Prop := ∀ (S : graded_system dual_algebraic_closure_Q) (x) (σ : ultrafilter_limit_structure_reduction_valuation_roth) (n : σ.I → ℕ) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω]
  (e : σ.valuation_ring_structure Ω) (y y' : ℤ → S.ι → Ω), S.strong_nondegeneracy x → σ.ultraproduct_valuation_hierarchy S.d n → S.is_shift_invariant_sequence y → S.is_shift_invariant_sequence y' → (∃ a, y a = y' a) →
  (∀ b i, y b i ∈ e.O ∧ e.val (y b i) = σ.iterate_eval S x (fun j => (n j - b).toNat) i) →
  (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.iterate_eval S x n) P = 0 → P ∈ S.I) →
  (∀ b, ∀ a ∈ quotient_set_of_family (y' b), σ.choice_admissibility (e.val a)) → S.single_map_equivalence_data y y'
def periodic_approximation_uniqueness : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : geometric_setup_reduction_valuation_roth k), S.chain_and_tails_property → ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (z : ℤ → S.ι → k) (π : ℕ), S.compatible_shift_sequences y y' → Over k O →
  0 < π → (∀ b, z (b + π) = z b) → S.nondegenerate_shift_orbit (z 0) →
  (∀ b i, O.valuation (y b i - algebraMap k Ω (z b i)) < 1 ∧ O.valuation (y' b i - algebraMap k Ω (z b i)) < 1) → y = y'
def GoodValuationFamily : Prop := ∀ (S : graded_system dual_algebraic_closure_Q) (x), S.strong_nondegeneracy x → ∃ m : ℕ, 0 < m ∧ ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω]
  (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (p : ℕ), p.Prime → ¬ p ∣ m → O.valuation (p : Ω) < 1 → S.compatible_shift_sequences y y' →
  (∀ b, ∃ n, ∀ i, O.valuation (y b i - algebraMap dual_algebraic_closure_Q Ω (S.ack_le_add_iter^[n] x i)) < 1 ∧
    O.valuation (y' b i - algebraMap dual_algebraic_closure_Q Ω (S.ack_le_add_iter^[n] x i)) < 1) → y = y'
def mordell_lang_condition : Prop := ∀ (K : IntermediateField ℚ dual_algebraic_closure_Q) [FiniteDimensional ℚ K] (O : ValuationSubring dual_algebraic_closure_Q), O ≠ ⊤ →
  ∀ (ι : Type) [Fintype ι] (G : ι → MvPolynomial ι dual_algebraic_closure_Q) (ζ : ℤ → ι → dual_algebraic_closure_Q) (N : ℕ → ℕ),
  (∀ i α, (G i).coeff α ∈ K ∧ (G i).coeff α ∈ O) → (∀ b i, eval (ζ b) (G i) = ζ (b + 1) i) →
  (∀ i, ζ 0 i ∈ K ∧ ζ 0 i ∈ O) → (∀ b i, O.valuation (ζ b i - ζ 0 i) < 1) →
  (∀ b : ℕ, {z | ∃ ρ : dual_algebraic_closure_Q ≃ₐ[K] dual_algebraic_closure_Q, (∀ a ∈ O, O.valuation (ρ a - a) < 1) ∧ z = ρ ∘ ζ (-b)}.ncard ≤ N b) →
  (∀ c r : ℕ, ∃ b, c * N (r * b) < 2 ^ b) → ∀ H : MvPolynomial ι dual_algebraic_closure_Q, {j : ℕ | eval (ζ j) H = 0}.Infinite →
    ∃ a b : ℕ, 0 < b ∧ ∀ j : ℕ, eval (ζ (a + b * j : ℕ)) H = 0

def main_conclusion_prop_reduction_valuation_roth : Prop := v_condition_univ_linear_bound → bounded_height_condition_reduction_valuation_roth → descent_data_frobenius_lifting → local_data_structure_discriminant_height_main
def intermediate_implication_prop_reduction_valuation_roth : Prop := v_condition_univ_linear_bound → bounded_height_condition_reduction_valuation_roth
def valuation_implication_prop : Prop := v_condition_univ_linear_bound → valuation_lower_bound_condition_reduction_valuation_roth
def prop_chain_a_reduction_valuation_roth : Prop := v_condition_univ_linear_bound → generic_freeness_condition_reduction_valuation_roth → local_data_structure_discriminant_height_main → valuation_lower_bound_condition_reduction_valuation_roth → uniqueness_from_valuation_condition
def prop_chain_b_reduction_valuation_roth : Prop := periodic_approximation_uniqueness → GoodValuationFamily
def prop_chain_c_reduction_valuation_roth : Prop := generic_freeness_condition_reduction_valuation_roth → local_data_structure_discriminant_height_main → uniqueness_from_valuation_condition → GoodValuationFamily → mordell_lang_condition → ∀ S : graded_system dual_algebraic_closure_Q, S.finite_vanishing_set_homogeneous_scaling_prime_ideals
def prop_chain_d_reduction_valuation_roth : Prop := (∀ S : graded_system dual_algebraic_closure_Q, S.finite_vanishing_set_homogeneous_scaling_prime_ideals) → normalization_structure

theorem main_conclusion_reduction_valuation_roth (hV : v_condition_univ_linear_bound) (c : generic_freeness_condition_reduction_valuation_roth) (s : descent_data_frobenius_lifting) (a : intermediate_implication_prop_reduction_valuation_roth) (p : main_conclusion_prop_reduction_valuation_roth) (w : valuation_implication_prop) (x : prop_chain_a_reduction_valuation_roth) (z : periodic_approximation_uniqueness)
    (r : prop_chain_b_reduction_valuation_roth) (l : mordell_lang_condition) (t : prop_chain_c_reduction_valuation_roth) (f : prop_chain_d_reduction_valuation_roth) : normalization_structure :=
  f (t c (p hV (a hV) s) (x hV c (p hV (a hV) s) (w hV)) (r z) l)

end
end reduction_valuation_roth
