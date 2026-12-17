module
public import Proofs.dual_wronskian_transfer

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped NNReal ENNReal
open Module IntermediateField

attribute [local irreducible] dual_min_weight dual_supremum_level

variable {E F : Type} [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] {g : ℕ}

private theorem dual_pairing_injectivity (h : dual_wronskian_transfer_dual_space_heights_3) (j : E →ₐ[dual_algebraic_closure_Q] F) {φ ψ : E} {x T : Fin g → E} (b : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T)
    (e : eval_2 dual_algebraic_closure_Q (j φ) (j ∘ x) = eval_2 dual_algebraic_closure_Q (j ψ) (j ∘ T)) : eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q ψ T := by
  have := (h dual_algebraic_closure_Q E dual_algebraic_closure_Q F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).2
    (Algebra.IsAlgebraic.of_finite dual_algebraic_closure_Q dual_algebraic_closure_Q) ⟨T, b⟩ (by simpa [eval_2, add_neg_eq_zero] using e)
  simpa [eval_2, add_neg_eq_zero] using this

private theorem dual_finite_dimensional [Algebra E F] [IsScalarTower dual_algebraic_closure_Q E F] {x : Fin g → E}
    (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (algebraMap E F ∘ x)) : FiniteDimensional E F := by
  let j := IsScalarTower.toAlgHom dual_algebraic_closure_Q E F
  have le : adjoin dual_algebraic_closure_Q (Set.range (algebraMap E F ∘ x)) ≤ j.fieldRange :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := h.2
  let _ := (inclusion le).toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := adjoin dual_algebraic_closure_Q (Set.range (algebraMap E F ∘ x))) (S := j.fieldRange)
    (A := F) fun _ => rfl
  have : FiniteDimensional j.fieldRange F := .right (adjoin dual_algebraic_closure_Q (Set.range (algebraMap E F ∘ x))) _ _
  exact Module.Finite.of_equiv_equiv (A₁ := j.fieldRange) (B₁ := F) (AlgEquiv.ofInjectiveField j).symm.toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun y => congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply y))

private theorem dual_independent_image_scaling (hA : dual_field_extension) (j : E →ₐ[dual_algebraic_closure_Q] F) {y : Fin g → E} (hy : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (j ∘ y)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ φ (x : Fin g → E), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x → φ ≠ 0 → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (j ∘ x) ∧
      ∀ σ : dual_algebraic_closure_Q →+* ℂ, dual_min_weight σ (j φ) (j ∘ x) = n * dual_min_weight σ φ x := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := dual_algebraic_closure_Q) (S := E) (A := F) fun c => (j.commutes c).symm
  have := dual_finite_dimensional (E := E) (F := F) hy
  exact ⟨finrank E F, finrank_pos.ne', fun φ x => hA E F g φ x this⟩

private theorem dual_independent_preimage (j : E →ₐ[dual_algebraic_closure_Q] F) {y : Fin g → E} (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (j ∘ y)) : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q y := by
  refine ⟨.of_comp j h.1, ?_⟩
  have := h.2
  have e : (adjoin dual_algebraic_closure_Q (Set.range y)).map j = adjoin dual_algebraic_closure_Q (Set.range (j ∘ y)) := by
    rw [adjoin_map, Set.range_comp]
  let k := ((adjoin dual_algebraic_closure_Q (Set.range y)).equivMap j).trans (equivOfEq e)
  let _ := ((j : E →+* F).comp (algebraMap (adjoin dual_algebraic_closure_Q (Set.range y)) E)).toAlgebra
  have : FiniteDimensional (adjoin dual_algebraic_closure_Q (Set.range y)) F := Module.Finite.of_equiv_equiv k.symm.toRingEquiv
    (RingEquiv.refl F) (RingHom.ext fun z => congrArg Subtype.val (k.apply_symm_apply z))
  exact .of_injective (⟨(j : E →+* F), fun _ => rfl⟩ : E →ₐ[adjoin dual_algebraic_closure_Q (Set.range y)] F).toLinearMap j.injective

public theorem dual_main_result_dual_space_heights_4 : dual_prop_e_dual_space_heights_4 := by
  intro hB hM _ hA hC E F _ _ _ _ a j g φ₀ x₀ ⟨⟨b₀, z₀, r₀⟩, c₀, h⟩
  have b₂ : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (j ∘ a ∘ x₀) := ((hB dual_algebraic_closure_Q E g x₀).2.2 b₀).2.1 _
    ((b₀.1.map' a.injective).map' j.injective)
  have b₁ := dual_independent_preimage j b₂
  obtain ⟨n, n₀, hn⟩ := dual_independent_image_scaling hA j b₂
  obtain ⟨k, k₀, hk⟩ := dual_independent_image_scaling hA a b₁
  have up : ∀ {m : ℕ} {t : ℝ≥0∞}, m ≠ 0 → 0 < t ∧ t < ⊤ → 0 < m * t ∧ m * t < ⊤ := fun m₀ ht =>
    ⟨ENNReal.mul_pos (Nat.cast_ne_zero.2 m₀) ht.1.ne', ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ht.2⟩
  have reg : ∀ {φ} {x : Fin g → F}, dual_nonzero_finite_weight φ x → dual_nonzero_finite_weight (j φ) (j ∘ x) := fun ⟨b, z, r⟩ =>
    ⟨(hn _ _ b z).1, by simpa using z, fun σ => by rw [(hn _ _ b z).2]; exact up n₀ (r σ)⟩
  have r₁ : dual_nonzero_finite_weight (a φ₀) (a ∘ x₀) :=
    ⟨b₁, by simpa using z₀, fun σ => by rw [(hk _ _ b₀ z₀).2]; exact up k₀ (r₀ σ)⟩
  obtain ⟨d, hd⟩ := (h _ _).1 (reg r₁)
  have scale (c : dual_algebraic_closure_Q) : eval_2 dual_algebraic_closure_Q (j (algebraMap dual_algebraic_closure_Q F c * a φ₀)) (j ∘ a ∘ x₀) =
      eval_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q E (c * d) * φ₀) x₀ := by
    simp only [eval_2, map_mul, mul_smul, j.commutes] at hd ⊢
    rw [hd]
  refine ⟨r₁, hC.1 E F a g φ₀ x₀ _ _ 1 c₀ (by rw [map_one, one_mul]), fun φ x => ⟨fun r => ?_, fun c b z e σ => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (h _ _).1 (reg r)
    have d₀ : d ≠ 0 := fun q => (reg r₁).2.1 ((((hB dual_algebraic_closure_Q E g _).2.2 b₂).1 _).unique rfl (by rw [hd, q]; simp [eval_2]))
    exact ⟨c / d, dual_pairing_injectivity hM j b₁ (by rw [scale, div_mul_cancel₀ _ d₀, hc])⟩
  · have e₁ := (h _ _).2 _ (hn _ _ b z).1 (by simpa using z) ((hM.eq j e).trans (scale c)) σ
    have e₂ := (h _ _).2 _ b₂ (reg r₁).2.1 hd σ
    rw [(hn _ _ b₁ r₁.2.1).2] at e₂
    rw [(hn _ _ b z).2, map_mul, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc, ← e₂, mul_left_comm] at e₁
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 n₀) (ENNReal.natCast_ne_top n)).1 e₁

end bounded_height_framework_2.gaussian_theta_transformations.Dual
