import Proofs.bounded_degree_varieties
import Proofs.valuation_degree_transcendence

set_option autoImplicit false
noncomputable section
namespace valuation_height_framework
open MvPolynomial IntermediateField E291425 derivation_approximation_framework GT Set

section feasible_set_def
variable (k E : Type) [Field k] [Field E] [Algebra k E] {Ω R ι α : Type} [Field Ω] [Field R] [Algebra Ω R] {n : ℕ}
def defect_of_curve : ℕ :=
  sInf {g | ∀ D : surjective_valuation_structure k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : surjective_valuation_structure k E), v.valuation_bound_by_exp (f i) (-D v)}
variable {E}
def valuation_ring_structure (Λ : Type) [CommRing Λ] [Algebra Λ R] [Algebra Λ E] (G : Finset R) (p : R → E) : Prop :=
  ∃ φ : Algebra.adjoin Λ (G : Set R) →ₐ[Λ] E, ∀ a, φ a = p a
def exists_nonvanishing_homogeneous {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] (J : Set ι) (w : Valuation E Γ) (x : ι → E) : Prop := ∃ j ∈ J, ∀ i, w (x i) ≤ w (x j)
def fiber_card (J : Set ι) (y : ι → E) : ℕ := {v : surjective_valuation_structure k E | ¬ exists_nonvanishing_homogeneous J v.val y}.ncard
def represents (z : Fin n → R) (D : Fin n → Derivation Ω R R) : Prop :=
  (⊤ : IntermediateField Ω R).FG ∧ IsTranscendenceBasis Ω z ∧ (Matrix.of fun i j => D i (z j)) = 1
def cone_bound_implication_chain (D : Fin n → Derivation Ω R R) (J : Set ι) (x : ι → R) (m : ℕ) (a : α → R) (f : R) : Prop :=
  ∀ O : ValuationSubring R, IsDiscreteValuationRing O → (∀ c : Ω, algebraMap Ω R c ∈ O) → ∃ (l : α) (u : Fin n → R),
    (exists_nonvanishing_homogeneous J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation f ≤ O.valuation (a l * (Matrix.of fun i j => D i (u j) / u j).det ^ m)
variable (Ω) in
def derivation_system_property (J : Set ι) (x : ι → R) : Prop := ∃ (n : ℕ) (z : Fin n → R) (D : Fin n → Derivation Ω R R) (m : ℕ) (g : R),
  represents z D ∧ 0 < m ∧ g ≠ 0 ∧ cone_bound_implication_chain D J x m ![1] g ∧ ∀ i, cone_bound_implication_chain D J x m ![1] (g * z i)
variable (R) in
def heights_valuations_kahler [Algebra k R] (q : ℕ → ∀ (E : Type) [Field E] [Algebra k E], (R → E) → Prop) : Prop :=
  ∃ (G : Finset R) (C : ℕ), ∀ (E : Type) [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E] (p : R → E), valuation_ring_structure k G p → q C E p
end feasible_set_def

def height_data_structure_ultrafilter_limit_independence (q : ∀ (k Ω R ι β : Type) [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] [Fintype ι] [Fintype β], Set ι → (ι → R) → (β → R) → Prop) : Prop :=
  entropy_method_data fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
    (∃ j ∈ J, x j ≠ 0) → Algebra.IsAlgebraic (adjoin k (range b)) Ω → q k Ω R ι β J x (algebraMap Ω R ∘ b)

def approximation_teichmuller : Prop := height_data_structure_ultrafilter_limit_independence fun k Ω R _ _ _ _ _ _ _ _ _ J x b => Algebra.IsAlgebraic (adjoin Ω {c | ∃ i j, c = x i / x j}) R →
  ∀ n z (D : Fin n → Derivation Ω R R), represents z D → ∀ m > 0, ∀ (r s : ℕ) (a : Fin r → R) (f : Fin s → R), a ≠ 0 → (∀ i, cone_bound_implication_chain D J x m a (f i)) → ∀ ε > (0 : ℝ),
    heights_valuations_kahler k R fun C E _ _ p => (ht k (p ∘ f) : ℝ) ≤ m * fiber_card k J (p ∘ x) + ht k (p ∘ a) + ε * ht k (p ∘ x) + (C * (defect_of_curve k E + ∑ i, max_fiber_cardinality k (p (b i))) : ℕ)
def simplified_height_bound : Prop := height_data_structure_ultrafilter_limit_independence fun k Ω R _ _ _ _ _ _ _ _ _ J x b => derivation_system_property Ω J x →
  heights_valuations_kahler k R fun C E _ _ p => ht k (p ∘ x) ≤ (C * (2 * defect_of_curve k E + fiber_card k J (p ∘ x) - 2 + ∑ i, max_fiber_cardinality k (p (b i))) : ℕ)
def main_multivariable_approximation : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ : ℕ), ∃ B : ℕ, ∀ X : Set (Fin N → k), span_relation_weighted_sum_generators.main_sieve_estimate δ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → transcendence_basis_derivation_property k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, max_fiber_cardinality k (y i) ≤ B * (defect_of_curve k E - 1)
def homogeneous_polynomial_height_bound_valuation_height_framework : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ) (F : MvPolynomial (Fin N) k), F.IsHomogeneous d →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → ∀ ε > (0 : ℝ), ∃ (P : MvPolynomial (Fin N) k) (C : ℕ), P ≠ 0 ∧
    ∀ (E : Type) [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E] (y : Fin N → E), aeval y P ≠ 0 →
      (d - N - ε) * ht k y ≤ {v : surjective_valuation_structure k E | d * v.neg_log_sup_val y < v.to_fin_conversion (aeval y F)}.ncard + C * defect_of_curve k E

def property_v_valuation_ring_extension : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG → transcendence_basis_derivation_property Ω R →
  (∀ G : Finset R, ∃ p : R → Ω, valuation_ring_structure Ω G p) → ∃ K : IntermediateField k R, transcendence_basis_derivation_property k K ∧ adjoin Ω (K : Set R) = ⊤ ∧
    Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, valuation_ring_structure Ω G p → p a ∈ range (algebraMap k Ω)
def squarefree_transcendental_property : Prop := (∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E], alg_hom_eval k E = 2 - 2 * defect_of_curve k E) ∧
  ∀ (Ω R ι : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] [Fintype ι] [Nonempty ι] (x : ι → R), derivation_system_property Ω univ x ↔ transcendence_basis_derivation_property Ω R

def field_galois_approximation : Prop := approximation_teichmuller ∧ simplified_height_bound ∧ main_multivariable_approximation ∧ homogeneous_polynomial_height_bound_valuation_height_framework ∧ property_v_valuation_ring_extension ∧ squarefree_transcendental_property

end valuation_height_framework
