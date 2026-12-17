module
public import Proofs.valuation_log_sum_conditions

@[expose] public section

namespace valuation_height_bounds_4

open NumberField Height Module diophantine_approximation_height_bounds Ideal

variable {F : Type} [Field F] [NumberField F]

private lemma abs_norm_invariant_under_ring_equiv (σ : 𝓞 F ≃+* 𝓞 F) (I : Ideal (𝓞 F)) :
    (I.map σ).absNorm = I.absNorm := by
  rw [absNorm_eq_index, absNorm_eq_index, ← comap_symm]
  exact AddSubgroup.index_comap_of_surjective I.toAddSubgroup (f := (σ.symm : 𝓞 F →+ 𝓞 F))
    σ.symm.surjective

private lemma infinite_place_product_invariant_under_galois {ι : Type} (τ : F ≃ₐ[ℚ] F) (y : ι → F) :
    ∏ w : InfinitePlace F, (⨆ i, w (τ (y i))) ^ w.mult =
      ∏ w : InfinitePlace F, (⨆ i, w (y i)) ^ w.mult := by
  refine Fintype.prod_equiv (MulAction.toPerm τ.symm) _ _ fun w ↦ ?_
  change _ = (⨆ i, (τ.symm • w) (y i)) ^ (τ.symm • w).mult
  rw [InfinitePlace.mult, InfinitePlace.mult, InfinitePlace.isReal_smul_iff]
  simp

private lemma product_formula_finite_infinite_places {ι : Type} [Finite ι] {z : ι → 𝓞 F}
    (hz : z ≠ 0) :
    ∏ᶠ v : FinitePlace F, ⨆ i, v (z i) = ((span (Set.range z)).absNorm : ℝ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (absNorm_mul_finprod_finitePlace_eq_one hz)

private lemma mul_height_invariant_under_galois {ι : Type} [Finite ι] (τ : F ≃ₐ[ℚ] F) {y : ι → 𝓞 F}
    (hy : y ≠ 0) :
    mulHeight (fun i ↦ τ (y i : F)) = mulHeight (fun i ↦ (y i : F)) := by
  set σ := RingOfIntegers.mapRingEquiv (τ : F ≃+* F)
  have hσ : σ ∘ y ≠ 0 :=
    fun h ↦ hy (funext fun i ↦ σ.injective (by simpa using congrFun h i))
  have h₁ : (fun i ↦ τ (y i : F)) = fun i ↦ ((σ ∘ y) i : F) := rfl
  have kernel_nonzero {z : ι → 𝓞 F} (hz : z ≠ 0) : (fun i ↦ (z i : F)) ≠ 0 := fun h ↦
    hz (funext fun i ↦ RingOfIntegers.coe_injective (by simpa using congrFun h i))
  rw [h₁, NumberField.mulHeight_eq (kernel_nonzero hσ), NumberField.mulHeight_eq (kernel_nonzero hy),
    product_formula_finite_infinite_places hσ, product_formula_finite_infinite_places hy, Set.range_comp, ← map_span,
    abs_norm_invariant_under_ring_equiv]
  congr 1
  exact infinite_place_product_invariant_under_galois τ fun i ↦ (y i : F)

theorem height_galois_invariance_theorem : height_galois_invariance := by
  intro F _ _ τ x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hy : ![a, b] ≠ 0 := fun h ↦
    mem_nonZeroDivisors_iff_ne_zero.mp hb (by simpa using congrFun h 1)
  have key := mul_height_invariant_under_galois τ hy
  simp only [ht, logHeight₁_eq_log_mulHeight₁, map_div₀, mulHeight₁_div_eq_mulHeight]
  congr 2
  convert key using 2 <;> ext i <;> fin_cases i <;> rfl

end valuation_height_bounds_4
