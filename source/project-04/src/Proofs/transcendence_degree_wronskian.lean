module
public import Proofs.geometric_height_statements
public import Proofs.derivation_valuation_extension
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds
open diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.main_implication_framework

theorem derivation_valuation_preservation_transcendence_degree_wronskian_bounds {G : ℕ → ℕ} (alg : derivation_extension_algebraic_approximation_derivation_extension G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)}
    (h_equivariant_perm : IsTranscendenceBasis ℚ (algebraMap P.K (AlgebraicClosure P.K) ∘ P.x ∘ T))
    (O : ValuationSubring P.K) (O' : ValuationSubring (AlgebraicClosure P.K))
    (h_comap_bound : ∀ a : P.K, algebraMap P.K _ a ∈ O' ↔ a ∈ O) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) {g : ℕ}
    (hn : P.n ≤ g) (hM : P.M + 1 ≤ g) (hx : ∀ l, bounded_dependence_with_constant g (P.x ∘ T) (P.x l))
    (θ : Derivation ℚ P.K P.K) (hθ : ∀ a, bounded_dependence_with_constant (G g) (P.x ∘ T) a → θ a / a ∈ O)
    (D : Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K))
    (hD : ∀ a, D (algebraMap P.K _ a) = algebraMap P.K _ (θ a)) (z : AlgebraicClosure P.K)
    (hz : bounded_dependence_with_constant g (algebraMap P.K _ ∘ P.x ∘ T) z) : D z / z ∈ O' := by
  let E : alg_indep_data_algebraic_independence_bounding := ⟨AlgebraicClosure P.K, Fin P.n, algebraMap P.K _ ∘ P.x ∘ T, h_equivariant_perm.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = algebraMap P.K _ q from (map_ratCast _ q).symm, h_comap_bound]
    exact hQ q
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation g (algebraMap P.K E.K ∘ P.x) := by
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩
    exact (derivation_valuation_main.gaussian_space_structure.bounded_dependence_invariant_under_algebra_map _ _ _).2 (hx l)
  have hB : derivation_vanishes_on_set E O' False D (gen (algebraMap P.K E.K ∘ P.x)) (G g) := by
    intro a ha hs
    obtain ⟨a₀, rfl⟩ := derivation_valuation_main.gaussian_space_structure.gen_element_comes_from_base_field P ha
    refine ⟨?_, fun h => h.elim⟩
    rw [hD, ← map_div₀, O'.valuation_le_one_iff, h_comap_bound]
    exact hθ a₀ ((derivation_valuation_main.gaussian_space_structure.bounded_dependence_invariant_under_algebra_map _ _ _).1 hs)
  have h := (alg E O' g (Fin (P.M + 1)) (algebraMap P.K E.K ∘ P.x) hQ' bounded_submodule_family False D hB z
    (derivation_valuation_main.gaussian_space_structure.pair_generated_field_is_algebraic P z) hz).1
  exact (O'.valuation_le_one_iff _).1 h

theorem algebraic_over_subalgebra_with_units {M : Type} [Field M] [CharZero M] {s : ℕ} {y : Fin s → M}
    (hy : IsTranscendenceBasis ℚ y) (R : Subalgebra ℚ M) (hR : ∀ c, y c ∈ R ∨ (y c)⁻¹ ∈ R)
    (x : M) : IsAlgebraic R x := by
  set F := IntermediateField.adjoin ℚ (R : Set M)
  have primitive_recursive_primitive_recursive_approximation_3 : ∀ c, y c ∈ F := by
    intro c
    rcases hR c with h | h
    · exact IntermediateField.subset_adjoin ℚ _ h
    · simpa using F.inv_mem (IntermediateField.subset_adjoin ℚ (R : Set M) h)
  have hle : IntermediateField.adjoin ℚ (Set.range y) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 primitive_recursive_primitive_recursive_approximation_3)
  have h₁ := hy.isAlgebraic_field
  let : Algebra (IntermediateField.adjoin ℚ (Set.range y)) F :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (IntermediateField.adjoin ℚ (Set.range y)) F M :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h₂ : Algebra.IsAlgebraic F M :=
    Algebra.IsAlgebraic.tower_top (K := IntermediateField.adjoin ℚ (Set.range y)) F
  have h₃ : Algebra.IsAlgebraic (Algebra.adjoin ℚ (R : Set M)) M :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 h₂
  rw [Algebra.adjoin_eq] at h₃
  exact h₃.isAlgebraic x

theorem transcendence_degree_well_defined {M ι κ : Type} [Field M] [CharZero M] [Fintype ι] [Fintype κ]
    {x : ι → M} {y : κ → M} (hx : IsTranscendenceBasis ℚ x) (hy : IsTranscendenceBasis ℚ y) :
    Fintype.card ι = Fintype.card κ := by
  have h := hx.cardinalMk_eq hy
  simpa [Cardinal.mk_fintype] using h

theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra {M : Type} [Field M] (O : ValuationSubring M) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M) (h : ∀ i j, A i j ∈ O) : A.det ∈ O := by
  let B : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨_, h i j⟩
  have hB : A = O.subtype.mapMatrix B := by
    ext i j
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

theorem det_integral_over_subalgebra {M : Type} [Field M] [CharZero M] (R : Subalgebra ℚ M) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M) (h : ∀ i j, IsIntegral R (A i j)) : IsIntegral R A.det := by
  let S := integralClosure R M
  let B : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨_, h i j⟩
  have hB : A = S.val.toRingHom.mapMatrix B := by
    ext i j
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds
