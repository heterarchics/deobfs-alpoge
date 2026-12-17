module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

namespace cramer_rule_determinant

theorem exists_linear_independent_spanning_subset_height_bound_roth_theorem {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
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

theorem independent_rows_have_nonsingular_submatrix {K μ ι : Type*} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, h_deformation⟩ := exists_linear_independent_spanning_subset_height_bound_roth_theorem (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, h_ring_extension, h_b_prime⟩ := exists_linear_independent_spanning_subset_height_bound_roth_theorem (K := K) B.col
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

theorem property_monotone_degree_transcendence_basis_existence_3_3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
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

theorem grow_function_dominates_power {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_self_pow (by omega) (b + 2)).trans' (by omega)).trans (hG.2 b)

theorem lift_triple_iteration_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G (G (G b)) ≤ G^[99] b := by
  have fiber_product_construction : id ≤ G := fun c => grow_function_dominates_power hG c
  have h := Function.id_le_iterate_of_id_le fiber_product_construction 96 (G^[3] b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact h

end cramer_rule_determinant

theorem lift_preserves_prop_f_bounded_complexity_framework_3 : lift_preserves_prop_f_bounded_complexity_framework_2 := by
  intro G G' hGG' h_extra_19 hR E g L μ ι _ A b hι prod_in_weight_submodule h_solution_exists
  classical
  obtain ⟨c', hc'⟩ := h_solution_exists
  obtain ⟨r, f, e, det_bound_divisibility, h_deformation⟩ := cramer_rule_determinant.independent_rows_have_nonsingular_submatrix A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' degree_le_x
    by_contra kernel_nonzero
    exact det_bound_divisibility (Matrix.det_zero_of_column_eq kernel_nonzero fun i => by simp [M, degree_le_x])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have height_bound_bilinear : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ det_bound_divisibility]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · have hG := hGG'.1
    have htop : G (G (G g)) ≤ G' g := (cramer_rule_determinant.lift_triple_iteration_bound hG g).trans (hGG'.2 g)
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have mem_and_bounded_dep : ∀ k₁ k₂, M k₁ k₂ ∈ L ∧ bounded_dependence_with_constant g E.y (M k₁ k₂) := fun k₁ k₂ => (prod_in_weight_submodule (f k₁)).2 (e k₂)
      have hentry : ∀ k₁ k₂, M.updateCol k (b ∘ f) k₁ k₂ ∈ L ∧
          bounded_dependence_with_constant g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact (prod_in_weight_submodule (f k₁)).1
        · exact mem_and_bounded_dep k₁ k₂
      have complex_sign_to_zmod2 : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [complex_sign_to_zmod2]
      have hd := (hR E g (Fin r)).2 M hcard fun k₁ k₂ => (mem_and_bounded_dep k₁ k₂).2
      have hn := (hR E g (Fin r)).2 _ hcard fun k₁ k₂ => (hentry k₁ k₂).2
      have hinv := (h_extra_19 E (G g) _ _ hd hd).2.2.2.1
      have hn' := cramer_rule_determinant.property_monotone_degree_transcendence_basis_existence_3_3 (cramer_rule_determinant.grow_function_dominates_power hG (G g)) hn
      have H_product_rule := (h_extra_19 E (G (G g)) _ _ hinv hn').2.1
      exact ⟨L.mul_mem (L.inv_mem (cramer_rule_determinant.det_in_valuation_ring L M fun k₁ k₂ => (mem_and_bounded_dep k₁ k₂).1))
        (cramer_rule_determinant.det_in_valuation_ring L _ fun k₁ k₂ => (hentry k₁ k₂).1), cramer_rule_determinant.property_monotone_degree_transcendence_basis_existence_3_3 htop H_product_rule⟩
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      have h1 : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
      exact ⟨L.zero_mem, cramer_rule_determinant.divisibility_at_zero_divisibility_degree_wronskian_bound _
        (h1.trans (((cramer_rule_determinant.grow_function_dominates_power hG _).trans (cramer_rule_determinant.grow_function_dominates_power hG _)).trans htop))⟩
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (h_deformation m)
    have h_linear_map_3 : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [h_linear_map_3, ← hc', h_linear_map_3]
    simp only [height_bound_bilinear, hc']

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
