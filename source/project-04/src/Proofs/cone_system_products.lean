import Proofs.system_encoding_descent

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.Cone

def symm {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) (n : ℕ) (k : Fin n) : R :=
  (Finset.univ.val.map a).esymm (k + 1) ^ (n.factorial / (k + 1))

def cone_symm_property : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [Nonempty ι] (a : ι → L) (n : ℕ), Fintype.card ι ≤ n →
  (∀ O : ValuationSubring L, (∀ i, ∃ k, O.valuation (a i) ^ n.factorial ≤ O.valuation (symm a n k)) ∧
    ∀ k, ∃ i, O.valuation (symm a n k) ≤ O.valuation (a i) ^ n.factorial) ∧
  ∀ (K : Type) [Field K] [Algebra K L] [IsGalois K L], (∀ σ : L ≃ₐ[K] L, ∃ e : ι ≃ ι, σ ∘ a = a ∘ e) →
    ∀ k, symm a n k ∈ (algebraMap K L).range

namespace System
variable (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)

def cone_system_weighted_z (i : ι) (p : Fin Q.N) : R := if p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds then z i p ^ (Q.W / (Q.wt p).toNat) else 0
def valuation_log_sup (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) : R :=
  p.1.elim 1 (z i) * p.2.elim 1 fun l => aeval (z i) (Q.δ (S i) l)
def le_of_le_default (t : ι → Fin Q.N) : R := ∏ i, Q.cone_system_weighted_z z i (t i)
def den (t : ι × (ι → Fin Q.N)) : R := ∏ i ∈ Finset.univ.erase t.1, Q.cone_system_weighted_z z i (t.2 i)
def bad_place_set (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) : R := ∏ i, Q.valuation_log_sup S z i (t i)
def support_constraint (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) : R :=
  aeval (z t.1.1) (Q.δ (S t.1.1) t.1.2) * ∏ i ∈ Finset.univ.erase t.1.1, Q.valuation_log_sup S z i (t.2 i)

end System

def cone_valuation_axiom : Prop := ∀ (Q : System) (L ι : Type) [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
  (S : ι → Fin Q.r) (z : ι → Fin Q.N → L) (x : Fin Q.N → L), Q.entropy_admissibility → Q.is_cone_point x →
  Q.triple_from_pair x = Set.range (fun i => (S i, z i)) → (∃ t, Q.le_of_le_default z t ≠ 0) ∧ (∃ t, Q.den z t ≠ 0) ∧ (∃ t, Q.support_constraint S z t ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ t, ∃ t', O.valuation (Q.support_constraint S z t) ≤ O.valuation (Q.bad_place_set S z t')) ∧
      (∀ a, Q.equiv_structure x O a ↔ ∀ t', ∃ t, O.valuation (a ^ Q.W * Q.den z t') ≤ O.valuation (Q.le_of_le_default z t)) ∧
      (Q.good_function_structure_probabilistic_independence_bounds x O ↔ ∃ t', ∀ t, O.valuation (Q.bad_place_set S z t) ≤ O.valuation (Q.support_constraint S z t'))

def cone_finite_generation_axiom : Prop := ∀ (Q : System) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin Q.N → K), Q.entropy_admissibility →
  Q.is_cone_point x → (Q.triple_from_pair x).Finite ∧ ∃ T : Finset K, ∀ R : Subalgebra ℚ K, (T : Set K) ⊆ R → ∃ (x' : Fin Q.N → R)
    (z : Q.triple_from_pair x → Fin Q.N → R), (∀ p, (x' p : K) = x p) ∧ (∀ i p, (z i p : K) = i.1.2 p) ∧
      ∀ (L : Type) [Field L] (ρ : R →+* L), Q.is_cone_point (ρ ∘ x') ∧ Q.triple_from_pair (ρ ∘ x') = Set.range fun i => (i.1.1, ρ ∘ z i)

def cone_algebraic_extension_axiom : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [Algebra.IsAlgebraic K L] (T₀ : Finset K) (T : Finset L), ∃ (R₀ : Subalgebra ℚ K) (R : Subalgebra ℚ L) (j : R₀ →+* R),
    R₀.FG ∧ (T₀ : Set K) ⊆ R₀ ∧ (T : Set L) ⊆ R ∧ (∀ a, (j a : L) = algebraMap K L a) ∧
      ∀ (M : Type) [Field M] [IsAlgClosed M] (ρ₀ : R₀ →+* M), ∃ ρ : R →+* M, ρ.comp j = ρ₀

def cone_ring_hom_compatibility_cone_fundamental_theory_2 : Prop := ∀ (Q : System) (L M : Type) [Field L] [Field M] (ρ : L →+* M) (x : Fin Q.N → L),
  (Q.is_cone_point (ρ ∘ x) ↔ Q.is_cone_point x) ∧ (∀ z ∈ Q.triple_from_pair x, (z.1, ρ ∘ z.2) ∈ Q.triple_from_pair (ρ ∘ x)) ∧
  (Q.is_local_section_tuple x → Q.is_local_section_tuple (ρ ∘ x) ∧ (Q.triple_from_pair (ρ ∘ x)).encard = (Q.triple_from_pair x).encard ∧ ∀ O : ValuationSubring M,
    (∀ a, Q.equiv_structure (ρ ∘ x) O (ρ a) ↔ Q.equiv_structure x (O.comap ρ) a) ∧ (Q.good_function_structure_probabilistic_independence_bounds (ρ ∘ x) O ↔ Q.good_function_structure_probabilistic_independence_bounds x (O.comap ρ)))

def cone_main_implication_cone_fundamental_theory_2 : Prop := integral_covering_and_lifting.nonarchimedean_coefficient_bounds → cone_finite_generation_axiom
def cone_membership_from_axiom_chain : Prop := cone_symm_property → cone_valuation_axiom → cone_finite_generation_axiom → cone_algebraic_extension_axiom → cone_ring_hom_compatibility_cone_fundamental_theory_2 → integral_covering_and_lifting.descent_to_finitely_generated_subalgebra_integral_covering_and_lifting

end bounded_height_framework.height_bound_conjectures_2.Cone
