module
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def jacobian_matrix_schmidt_bunnell_jacobian {A : Type} [CommRing A] [Algebra ℤ A] (T : Finset ι) (poly_ring : ι → MvPolynomial ι ℤ)
    (x : ι → A) :
    Matrix {i // i ∉ T} {i // i ∉ T} A :=
  Matrix.of fun i l => aeval x (pderiv l.1 (poly_ring i.1))

private lemma aeval_ring_hom_commute_polynomial_size_bounds {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (φ : A →+* B) (w : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (φ ∘ w) p = φ (aeval w p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private lemma sum_eq_sum_outside_finset {M : Type} [AddCommMonoid M] (T : Finset ι)
    (f : ι → M) (hf : ∀ l ∈ T, f l = 0) :
    ∑ l, f l = ∑ l : {l // l ∉ T}, f l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f,
    Finset.sum_eq_zero (fun l _ => hf l.1 l.2), zero_add]

private lemma nonsingular_jacobian_iff {F : Type} [Field F] [Algebra ℤ F] (T : Finset ι)
    (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) :
    jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x ↔ (∀ i ∉ T, aeval x (poly_ring i) = 0) ∧ (jacobian_matrix_schmidt_bunnell_jacobian T poly_ring x).det ≠ 0 := by
  refine and_congr_right fun _ => ⟨fun h det_bound_divisibility => ?_, fun det_bound_divisibility v frame_derivative_formula hs => ?_⟩
  · obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det_bound_divisibility
    let v : ι → F := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have frame_derivative_formula : v = 0 := by
      refine h v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
      rw [sum_eq_sum_outside_finset T _ (fun l hl => by simp [v, hl])]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, jacobian_matrix_schmidt_bunnell_jacobian, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    exact hu0 (funext fun d => by simpa [v, d.2] using congrFun frame_derivative_formula d.1)
  · by_contra kernel_nonzero
    let u : {i // i ∉ T} → F := fun d => v d.1
    have hu : (jacobian_matrix_schmidt_bunnell_jacobian T poly_ring x).mulVec u = 0 := by
      funext i
      have := hs i.1 i.2
      rw [sum_eq_sum_outside_finset T _ (fun l hl => by simp [frame_derivative_formula l hl])] at this
      simp only [Matrix.mulVec, dotProduct, jacobian_matrix_schmidt_bunnell_jacobian, Matrix.of_apply, Pi.zero_apply, u]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 : u ≠ 0 := by
      intro h0
      refine kernel_nonzero (funext fun l => ?_)
      by_cases hl : l ∈ T
      · exact frame_derivative_formula l hl
      · exact congrFun h0 ⟨l, hl⟩
    exact det_bound_divisibility (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, hu⟩)

theorem nonsingular_jacobian_power_series_lift {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) :
    jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring
      (fun i => algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F)) (w i)) := by
  classical
  set φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hW : (fun i => φ (w i)) = φ ∘ w := rfl
  have hx0 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) ∘ w = x := funext hw0
  rw [nonsingular_jacobian_iff] at hx ⊢
  refine ⟨fun i hi => by rw [hW, aeval_ring_hom_commute_polynomial_size_bounds, hw i hi, map_zero], ?_⟩
  have pow_j_le_w : jacobian_matrix_schmidt_bunnell_jacobian T poly_ring (φ ∘ w) = φ.mapMatrix (jacobian_matrix_schmidt_bunnell_jacobian T poly_ring w) := by
    ext i l
    simp [jacobian_matrix_schmidt_bunnell_jacobian, aeval_ring_hom_commute_polynomial_size_bounds]
  have j_eq_x : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F).mapMatrix
      (jacobian_matrix_schmidt_bunnell_jacobian T poly_ring w) = jacobian_matrix_schmidt_bunnell_jacobian T poly_ring x := by
    ext i l
    simp [jacobian_matrix_schmidt_bunnell_jacobian, ← hx0, aeval_ring_hom_commute_polynomial_size_bounds]
  rw [hW, pow_j_le_w, ← RingHom.map_det]
  intro h0
  apply hx.2
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  rw [← j_eq_x, ← RingHom.map_det, hinj (h0.trans (map_zero φ).symm), map_zero]

end valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
