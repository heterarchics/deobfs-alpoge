module
public import Proofs.valuation_extension_complex

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped NNReal

namespace determinant_valuation_bounds

theorem determinant_bound_by_T {g : ℕ} (w : Valuation ℂ ℝ≥0) (β : ℝ≥0) (M : Matrix (Fin g) (Fin g) ℂ)
    (h : ∀ i j, w (M i j) ≤ β) : w M.det ≤ β ^ g := by
  rw [Matrix.det_apply]
  refine w.map_sum_le fun σ _ => ?_
  have hp : w (∏ i, M (σ i) i) ≤ β ^ g := by
    rw [map_prod]
    simpa using Finset.prod_le_pow_card Finset.univ (fun i => w (M (σ i) i)) β fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, Valuation.map_neg]

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem gen_sub_iterate {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (χ : F →+* ℂ)
    (D : Fin g → Derivation dual_algebraic_closure_Q ℂ ℂ) (hL : ∀ k c, D k (χ (algebraMap L F c)) = 0) :
    ∃ Λ : ⋀[F]^g Ω[F⁄L] →+ ℂ, ∀ (a : F) (f : Fin g → F),
      Λ (a • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D L F (f i)) =
        χ a * (Matrix.of fun k j => D k (χ (f j))).det := by
  let : Algebra F ℂ := χ.toAlgebra
  let : Algebra L ℂ := (χ.comp (algebraMap L F)).toAlgebra
  have : IsScalarTower L F ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let δ : Fin g → Derivation L F ℂ := fun k => Derivation.mk'
    { toFun := fun y => D k (χ y)
      map_add' := fun y z => by simp
      map_smul' := fun c y => by
        simp only [Algebra.smul_def, map_mul, Derivation.leibniz, hL, Algebra.algebraMap_self, RingHom.id_apply,
          mul_zero, add_zero]
        rfl }
    fun y z => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, Algebra.smul_def]
      rfl
  let ℓ : Ω[F⁄L] →ₗ[F] (Fin g → ℂ) := LinearMap.pi fun k => (δ k).liftKaehlerDifferential
  let det : (Fin g → ℂ) [⋀^Fin g]→ₗ[F] ℂ :=
    { (Matrix.detRowAlternating : (Fin g → ℂ) [⋀^Fin g]→ₗ[ℂ] ℂ).toMultilinearMap.restrictScalars F with
      map_eq_zero_of_eq' := fun v i j h hij => Matrix.detRowAlternating.map_eq_zero_of_eq v h hij }
  refine ⟨(exteriorPower.alternatingMapLinearEquiv (det.compLinearMap ℓ)).toAddMonoidHom, fun a f => ?_⟩
  rw [LinearMap.toAddMonoidHom_coe, LinearMap.map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Algebra.smul_def, ← Matrix.det_transpose]
  change χ a * Matrix.detRowAlternating (fun j k => (δ k).liftKaehlerDifferential (KaehlerDifferential.D L F (f j))) = _
  simp only [Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem determinant_expansion_via_derivations {F : Type} [Field F] {g G : ℕ} (χ : F →+* ℂ) (x : Fin g → F)
    (D : Fin g → Derivation dual_algebraic_closure_Q ℂ ℂ) (E : Fin G → Derivation dual_algebraic_closure_Q ℂ ℂ) (c : Fin g → Fin G → ℂ)
    (hD : ∀ k j, D k (χ (x j)) = ∑ i, c k i * E i (χ (x j))) :
    (Matrix.of fun k j => D k (χ (x j))).det =
      ∑ I : Fin g → Fin G, (∏ k, c k (I k)) * (Matrix.of fun k j => (E ∘ I) k (χ (x j))).det := by
  have hM : (Matrix.of fun k j => D k (χ (x j))) = fun k => ∑ i, c k i • fun j => E i (χ (x j)) := by
    ext k j
    simp [hD, Finset.sum_apply]
  rw [hM]
  change Matrix.detRowAlternating _ = _
  rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

end determinant_valuation_bounds

theorem dual_dual_space_heights : dual_uniqueness_and_galois := by
  intro _ L F _ _ _ g φ x χ D w β
  refine ⟨fun hL => ?_, fun G E c hc hD => ?_⟩
  · obtain ⟨Λ, hΛ⟩ := determinant_valuation_bounds.gen_sub_iterate χ D hL
    have ratio_le_sum_cross : ∀ φ' x', pullback_section_to_ring φ' x' χ D = Λ (eval_2 L φ' x') := fun φ' x' => (hΛ φ' x').symm
    refine ⟨fun φ' x' h => by rw [ratio_le_sum_cross, ratio_le_sum_cross, h], fun O hO ⟨n, a, f, hmem, hω⟩ => ?_⟩
    rw [ratio_le_sum_cross, hω, map_sum]
    refine w.map_sum_le fun j _ => ?_
    rw [hΛ, map_mul]
    calc _ ≤ 1 * β ^ g := mul_le_mul' (hO _ (hmem j).1).1
          (determinant_valuation_bounds.determinant_bound_by_T w β _ fun k i => (hO _ ((hmem j).2 i)).2 k)
      _ = β ^ g := one_mul _
  · have hs : pullback_section_to_ring φ x χ D = ∑ I : Fin g → Fin G, (∏ k, c k (I k)) * pullback_section_to_ring φ x χ (E ∘ I) := by
      simp only [pullback_section_to_ring, determinant_valuation_bounds.determinant_expansion_via_derivations χ x D E c hD, Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ => mul_left_comm _ _ _
    rw [hs]
    refine w.map_sum_le fun I _ => ?_
    rw [map_mul]
    refine mul_le_mul' ?_ (Finset.le_sup (f := fun I : Fin g → Fin G => w (pullback_section_to_ring φ x χ (E ∘ I)))
      (Finset.mem_univ I))
    rw [map_prod]
    simpa using Finset.prod_le_pow_card Finset.univ (fun k => w (c k (I k))) β fun k _ => hc _ _

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
