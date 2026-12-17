module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

def nonvanishing_point_exists_bounded_complexity_framework_2 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] (P : MvPolynomial σ F) (D : ℕ),
  P ≠ 0 → P.totalDegree ≤ D → ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ eval (fun i => (n i : F)) P ≠ 0

def integrality_shift_condition : Prop := ∀ (k K σ : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] (t : K)
  (z : σ → K) (P : MvPolynomial (Option σ) k) (D : ℕ), P ≠ 0 → P.totalDegree ≤ D →
    aeval (fun o : Option σ => o.elim t z) P = 0 →
      ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ IsIntegral (Algebra.adjoin k (Set.range fun i => z i - (n i : K) * t)) t

def nonvanishing_implies_integrality : Prop := nonvanishing_point_exists_bounded_complexity_framework_2 → integrality_shift_condition

variable (G : ℕ → ℕ)

def germ_integrality_shift : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K) (j : ι), E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z → ¬ AlgebraicIndependent (gen c) z →
    ∃ n : ι → ℕ, (∀ i, n i ≤ G g ∧ bounded_dependence_with_constant (G g) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)

def lift_preserves_integrality_shift : Prop :=
  ∀ G G', Lift G G' → inverse_and_integer_relation_preservation G → exists_nonzero_deriv_poly G → integrality_shift_condition → germ_integrality_shift G'

def monotone_bound_integral_basis : Prop := ∀ (F : ℕ → ℕ), Monotone F → (∀ b, b ≤ F b) → ∀ E : alg_indep_data_algebraic_independence_bounding,
  (∀ (b : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (j : ι), E.good_tuple_structure_truncated_gauge_approximation b c → E.good_tuple_structure_truncated_gauge_approximation b z →
    ¬ AlgebraicIndependent (gen c) z → ∃ n : ι → ℕ, (∀ i, n i ≤ F b ∧ bounded_dependence_with_constant (F b) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)) →
  ∀ (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z →
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.good_tuple_structure_truncated_gauge_approximation (F^[Fintype.card ι] g) (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def main_implication_chain_bounded_complexity_framework : Prop :=
  nonvanishing_point_exists_bounded_complexity_framework_2 → nonvanishing_implies_integrality → lift_preserves_integrality_shift → monotone_bound_integral_basis → lift_preserves_prop_o

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
