import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem det_of_triangular_matrix {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] (o : monomial_order_type σ)
    (A : Matrix σ σ K) (h : ∀ i j, monomial_order_lt_single o i j → A i j = 0) : A.det = ∏ i, A i i := by
  let _ : LinearOrder σ := LinearOrder.lift' (fun i => o.toSyn (Finsupp.single i 1))
    fun i j hij => Finsupp.single_left_injective one_ne_zero (o.toSyn.injective hij)
  convert Matrix.det_of_isLowerTriangular A (fun i j hij => h i j hij)

theorem det_valuation_bounded_by_one {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] (V : ValuationSubring K)
    (C : Matrix σ σ K) (h : ∀ i j, C i j ∈ V) : V.valuation C.det ≤ 1 := by
  have hC : C = V.subtype.mapMatrix (Matrix.of fun i j => (⟨C i j, h i j⟩ : V)) := by
    ext i j; rfl
  rw [hC, ← RingHom.map_det]
  exact V.valuation_le_one _

theorem det_valuation_monotone_under_change_of_basis {K W σ : Type} [Field K] [AddCommGroup W] [Module K W] [Fintype σ]
    [DecidableEq σ] (V : ValuationSubring K) (e : Basis σ K W) (u u' : σ → W)
    (h : ∀ i, ∃ c : σ → K, (∀ j, c j ∈ V) ∧ u' i = ∑ j, c j • u j) :
    V.valuation (Matrix.of fun i j => e.repr (u' i) j).det ≤
      V.valuation (Matrix.of fun i j => e.repr (u i) j).det := by
  choose c hc hu using h
  have hm : (Matrix.of fun i j => e.repr (u' i) j) =
      Matrix.of c * Matrix.of fun i j => e.repr (u i) j := by
    ext i k
    simp [Matrix.mul_apply, hu i, map_sum, Finsupp.finsetSum_apply]
  rw [hm, Matrix.det_mul, map_mul]
  exact mul_le_of_le_one_left' (det_valuation_bounded_by_one V _ fun i j => hc i j)

theorem det_valuation_equals_sum_of_valuations {K W σ : Type} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    [Fintype σ] [DecidableEq σ] (V : ValuationSubring K) (e : Basis σ K W) (o : monomial_order_type σ)
    (M : σ → lattice_integral_closure K)
    (u : σ → W) (h1 : ∀ i j, monomial_order_lt_single o i j → e.repr (u i) j = 0)
    (h2 : ∀ i, V.valuation (e.repr (u i) i) = weight_function_sieve_bilinear_intersection_axioms (M i) V) :
    V.valuation (Matrix.of fun i j => e.repr (u i) j).det = weight_function_sieve_bilinear_intersection_axioms (∑ i, M i) V := by
  rw [det_of_triangular_matrix o _ (fun i j hij => by simpa using h1 i j hij), map_prod, valuation_finset_sum_divisor]
  simp [h2]

theorem main_implication_h : prop_a_implies_prop_e := by
  intro hF L Ω K _ _ _ _ _ t x hL hx W σ _ _ _ o G e M hC o' M' hC' V hV
  have := hx.closed
  obtain ⟨w, hw, hg⟩ := hF L Ω K t x hL hx W σ o G e M hC V hV
  obtain ⟨w', hw', hg'⟩ := hF L Ω K t x hL hx W σ o' G e M' hC' V hV
  rw [← det_valuation_equals_sum_of_valuations V e o M w (fun i j => (hw i).2.1 j) (fun i => (hw i).2.2),
    ← det_valuation_equals_sum_of_valuations V e o' M' w' (fun i j => (hw' i).2.1 j) (fun i => (hw' i).2.2)]
  exact le_antisymm (det_valuation_monotone_under_change_of_basis V e w' w fun i => hg' (w i) (hw i).1)
    (det_valuation_monotone_under_change_of_basis V e w w' fun i => hg (w' i) (hw' i).1)

end bounded_height_framework.scheme_height_bounds.integral_element_structure
