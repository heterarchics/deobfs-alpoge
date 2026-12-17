import Proofs.homogeneous_polynomial_grading
import Proofs.valuation_subring_hom_2
import Proofs.valuation_rank_bound
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)

section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {N : ℕ}
def cons_one_prefix {R : Type} [One R] (a : Fin N → R) : Fin (N + 1) → R := Fin.cons 1 a
def den (f : E291425.homogeneous_injective_system k N) (a : Fin N → Ω) : Ω := f.primrec_fst_of_tuple (cons_one_prefix a) 0
def H_det_one (f : E291425.homogeneous_injective_system k N) (a : Fin N → Ω) : Fin N → Ω := fun l => f.primrec_fst_of_tuple (cons_one_prefix a) l.succ / den f a
variable (k) in
def rank_in_subset (z : ι → Ω) : ℕ∞ := (AlgebraicIndependent.matroid k Ω).eRk (Set.range z)
variable (k) in
def polynomial_data_structure (z : ι → Ω) (a : Ω) : Prop := IsAlgebraic (Algebra.adjoin k (Set.range z)) a
def is_pull_family (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := ∀ q ∈ S, aeval z q = 0
def filtered_ring_structure_witt_verschiebung_filtration (S : Set (MvPolynomial ι k)) (T : ℕ) : Prop := ∀ q ∈ S, q.totalDegree ≤ T
def Top (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := is_pull_family S z ∧ ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω']
  (z' : ι → Ω'), is_pull_family S z' → witt_ideal k z' ≤ witt_ideal k z → rank_in_subset k z' ≤ rank_in_subset k z
variable (k) in
def lattice_reindexing_linear_maps [Fintype ι] (z : ι → Ω) (D : ℕ) (a : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, Over k O → O.valuation a ≤ max 1 (value_group_of_family O z) ^ D
variable (k) in
def polarization_compatibility_structure (ξ η : Fin N → Ω) (p q : ℕ) : Submodule k Ω := Submodule.span k
  {a | ∃ A B : MvPolynomial (Fin N) k, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ a = aeval ξ A * aeval η B}
end
abbrev poly_q (N : ℕ) := MvPolynomial (Fin N) dual_algebraic_closure_Q
abbrev lie_adjoint_and_bilinear_forms (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) dual_algebraic_closure_Q
abbrev period_lift_condition {Ω ι : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ : ι → Ω) : Prop := AlgebraicIndependent dual_algebraic_closure_Q ξ
def CompatibleResidueMapClass {ι : Type} (E : IntermediateField ℚ dual_algebraic_closure_Q) (A : MvPolynomial ι dual_algebraic_closure_Q) : Prop := ∀ m, A.coeff m ∈ E

def field_torsion_bound : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι dual_algebraic_closure_Q)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω), Top S z → witt_ideal dual_algebraic_closure_Q z ∈ Ps) ∧ ∀ a : ι → dual_algebraic_closure_Q, is_pull_family S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q a
def scaled_convexity_bound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)) (Ω : Type) [Field Ω]
  [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω) (q : κ → MvPolynomial ι dual_algebraic_closure_Q), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ period_lift_condition (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ dual_algebraic_closure_Q, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def ideal_dimension_formula : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)) (Ω : Type) [Field Ω]
  [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → Top S z → ∃ r : MvPolynomial ι dual_algebraic_closure_Q, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → dual_algebraic_closure_Q, is_pull_family S a → eval a r ≠ 0 → witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q a
def zilber_pink_proof : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)) (Ω : Type) [Field Ω]
  [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι dual_algebraic_closure_Q), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → Top S z →
  (∀ i, polynomial_data_structure dual_algebraic_closure_Q (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ dual_algebraic_closure_Q, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, lattice_reindexing_linear_maps dual_algebraic_closure_Q (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      lattice_reindexing_linear_maps dual_algebraic_closure_Q (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def property_with_bound : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ : Fin N → Ω), 2 ≤ T →
  filtered_ring_structure_witt_verschiebung_filtration S T → period_lift_condition ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, polynomial_data_structure dual_algebraic_closure_Q ξ (η l)}.encard ≤ (T ^ c : ℕ)
def bounded_nonvanishing_pair_for_split_system_algebraic_independence_heights_3_2 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → ∃ q q' : poly_q N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → dual_algebraic_closure_Q, is_pull_family S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), period_lift_condition ξ ∧ period_lift_condition η ∧
      is_pull_family S (Sum.elim ξ η) ∧ witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b)
def filter_map_eval_ratio : Prop := ∀ N (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] (η : Fin N → Ω),
  den Φ η ≠ 0 → ∀ l, polynomial_data_structure dual_algebraic_closure_Q (H_det_one Φ η) (η l)
def cocycle_vanishing : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField dual_algebraic_closure_Q Ω), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (H_det_one Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, polynomial_data_structure dual_algebraic_closure_Q ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (H_det_one Φ η))) → (∃ l, ¬ polynomial_data_structure dual_algebraic_closure_Q ξ (H_det_one Φ η l)) → Φ.d ≤ T ^ c
def unique_fixed_point_nearby : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (a : Ω), IsAlgebraic F a →
  (∀ g : Ω ≃ₐ[F] Ω, g a = a) → a ∈ (algebraMap F Ω).range
def height_property_from_product_bound : Prop := ∀ N (E : IntermediateField ℚ dual_algebraic_closure_Q) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] (η : Fin N → Ω)
  (s : Ω) (A B : poly_q N) (T : ℕ), period_lift_condition η → B ≠ 0 → A.totalDegree ≤ T → B.totalDegree ≤ T → aeval η B * s = aeval η A →
  (∀ g : Ω ≃+* Ω, (∀ c ∈ E, g (algebraMap dual_algebraic_closure_Q Ω c) = algebraMap dual_algebraic_closure_Q Ω c) → (∀ l, g (η l) = η l) → g s = s) →
    ∃ A' B' : poly_q N, CompatibleResidueMapClass E A' ∧ CompatibleResidueMapClass E B' ∧ B' ≠ 0 ∧ A'.totalDegree ≤ T ∧ B'.totalDegree ≤ T ∧ aeval η B' * s = aeval η A'
def extension_rank_statement : Prop := ∀ N (Ω Ω' : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (ξ : Fin N → Ω)
  (index_map_x η' : Fin N → Ω'), period_lift_condition ξ → period_lift_condition index_map_x → (∀ l, polynomial_data_structure dual_algebraic_closure_Q index_map_x (η' l)) →
    ∃ η : Fin N → Ω, witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) = witt_ideal dual_algebraic_closure_Q (Sum.elim index_map_x η')
def hilbert_irreducibility_property_algebraic_independence_heights_3_2 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  filtered_ring_structure_witt_verschiebung_filtration S T → Top S (Sum.elim ξ η) → period_lift_condition ξ → (∀ l, polynomial_data_structure dual_algebraic_closure_Q ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q ξ η p a) ∧
      finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def canonical_measure_zero_on_analytic_variety : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

end height_chain_conjectures.K
