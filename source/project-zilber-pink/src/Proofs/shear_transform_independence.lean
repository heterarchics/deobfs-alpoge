import Proofs.mixed_space_l2

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def shear_transform (x : mixedSpace F) (ε : ℝ) : mixedSpace F × mixedSpace F →ₗ[ℝ] lp2_product_mixed_space F where
  toFun q := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • q.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (q.2 + x * q.1)))
  map_add' q r := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add, map_add]
      abel
  map_smul' c q := by
    rw [← WithLp.toLp_smul]
    congr 1
    ext1
    · simp [smul_comm c ε]
    · simp [smul_add, smul_comm c ε⁻¹]

private theorem shear_transform_injective (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (shear_transform x ε) := by
  intro q r h
  have h' := congrArg WithLp.ofLp h
  simp only [shear_transform, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq] at h'
  obtain ⟨h1, h2⟩ := h'
  have h_coeff_eq_15 : q.1 = r.1 := smul_right_injective _ hε h1
  have h2' : q.2 + x * q.1 = r.2 + x * r.1 := smul_right_injective _ (inv_ne_zero hε) h2
  rw [h_coeff_eq_15] at h2'
  exact Prod.ext h_coeff_eq_15 (add_right_cancel h2')

private theorem span_range_iff_exists_preimage {N M : Type*} [AddCommGroup N] [AddCommGroup M] {ι : Type*}
    (v : Basis ι ℤ N) (Ψ : N →+ M) (z : M) :
    z ∈ Submodule.span ℤ (Set.range fun i => Ψ (v i)) ↔ ∃ p, Ψ p = z := by
  have h : (Set.range fun i => Ψ (v i)) = Ψ.toIntLinearMap '' Set.range v := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← Submodule.map_span, v.span_eq, Submodule.map_top, LinearMap.mem_range]
  rfl

private def algebra_map_prod_hom : 𝓞 F × 𝓞 F →+ F × F :=
  AddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom (algebraMap (𝓞 F) F).toAddMonoidHom

theorem linear_independence_of_shear_images (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) {ι : Type} (v : Basis ι ℤ (𝓞 F × 𝓞 F)) :
    LinearIndependent ℝ fun i => apply_equiv_x F x ε (((v i).1 : F), ((v i).2 : F)) := by
  have : Finite ι := Module.Finite.finite_basis v
  have : Fintype ι := Fintype.ofFinite ι
  let Φ : 𝓞 F × 𝓞 F →+ mixedSpace F × mixedSpace F :=
    AddMonoidHom.prodMap (mixedEmbedding F).toAddMonoidHom (mixedEmbedding F).toAddMonoidHom |>.comp algebra_map_prod_hom
  have hw : LinearIndependent ℝ fun i => Φ (v i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · have one_point_weighted_sum_probabilistic_independence_bounds : ∀ p, Φ p ∈ Submodule.span ℝ (Set.range fun i => Φ (v i)) := fun p =>
        Submodule.span_le_restrictScalars ℤ ℝ _ ((span_range_iff_exists_preimage v Φ _).mpr ⟨p, rfl⟩)
      let B := (latticeBasis F).prod (latticeBasis F)
      rw [← B.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases j with j | j
      · have hj : B (Sum.inl j) = Φ (RingOfIntegers.basis F j, 0) := by
          simp [B, Φ, algebra_map_prod_hom, integralBasis_apply]
        rw [hj]
        exact one_point_weighted_sum_probabilistic_independence_bounds _
      · have hj : B (Sum.inr j) = Φ (0, RingOfIntegers.basis F j) := by
          simp [B, Φ, algebra_map_prod_hom, integralBasis_apply]
        rw [hj]
        exact one_point_weighted_sum_probabilistic_independence_bounds _
    · rw [← Module.finrank_eq_card_basis v, Module.finrank_prod, Module.finrank_prod,
        RingOfIntegers.rank, mixedEmbedding.finrank]
  exact hw.map' (shear_transform x ε) (LinearMap.ker_eq_bot.mpr (shear_transform_injective x hε))

theorem span_iff_exists_preimage_shear (x : mixedSpace F) (ε : ℝ) {ι : Type} (v : Basis ι ℤ (𝓞 F × 𝓞 F)) (z : lp2_product_mixed_space F) :
    z ∈ Submodule.span ℤ (Set.range fun i => apply_equiv_x F x ε (((v i).1 : F), ((v i).2 : F))) ↔
      ∃ p : 𝓞 F × 𝓞 F, apply_equiv_x F x ε ((p.1 : F), (p.2 : F)) = z :=
  span_range_iff_exists_preimage v ((apply_equiv_x F x ε).comp algebra_map_prod_hom) z

end bounded_height_framework.algebraic_number_theory_minkowski
