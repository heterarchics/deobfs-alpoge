module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

namespace cramer_rule_determinant

theorem exists_linear_independent_spanning_subset_linear_independence_and_matrix_rank {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, h_deformation, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, h_deformation]

theorem exists_nonsingular_sigma {K μ ι : Type*} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, h_deformation⟩ := exists_linear_independent_spanning_subset_linear_independence_and_matrix_rank (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, h_ring_extension, h_b_prime⟩ := exists_linear_independent_spanning_subset_linear_independence_and_matrix_rank (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card h_ring_extension
    rw [h_b_prime, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := h_ring_extension
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [h_deformation]
    exact Submodule.subset_span ⟨m, rfl⟩

theorem det_in_valuation_ring {K n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n] (L : IntermediateField ℚ K)
    (N : Matrix n n K) (h : ∀ i j, N i j ∈ L) : N.det ∈ L := by
  let N' : Matrix n n L := fun i j => ⟨N i j, h i j⟩
  have hN : N = L.val.mapMatrix N' := by
    ext i j
    rfl
  rw [hN, ← AlgHom.map_det]
  exact N'.det.2

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, ?_⟩
  · rw [totalDegree_X]
    exact hg
  · simpa [support_X] using Nat.one_le_two_pow
  · simp

theorem growth_fn_self_le {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_self_pow (by omega) (b + 2)).trans' (by omega)).trans (hG.2 b)

theorem lift_triple_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G (G (G b)) ≤ G^[99] b := by
  have fiber_product_construction : id ≤ G := fun c => growth_fn_self_le hG c
  have h := Function.id_le_iterate_of_id_le fiber_product_construction 96 (G^[3] b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact h

end cramer_rule_determinant

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
