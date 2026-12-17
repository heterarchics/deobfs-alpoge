import Proofs.good_valuation_transfer
import Proofs.derivation_killing_submodule
import Proofs.field_extension_root_constructions

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ideal_saturation_main_theorems.B

theorem induction_compat_and_involution.evaluation_2 {E : Type} [Field E] {M : ℕ} (P : Ideal (exponential_map_posdef M E)) [P.IsPrime] (l : Fin M) (h : X l ∉ P) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra E R) (x : Fin M → R), x l = 1 ∧ IntermediateField.adjoin E (Set.range x) = ⊤ ∧
      ∀ (f : exponential_map_posdef M E) (m : ℕ), f.IsHomogeneous m → (f ∈ P ↔ aeval x f = 0) := by
  let K := FractionRing (exponential_map_posdef M E ⧸ P)
  let π : exponential_map_posdef M E →ₐ[E] K := (IsScalarTower.toAlgHom E (exponential_map_posdef M E ⧸ P) K).comp (Ideal.Quotient.mkₐ E P)
  have hπ : ∀ f, π f = 0 ↔ f ∈ P := fun f =>
    (map_eq_zero_iff _ (IsFractionRing.injective (exponential_map_posdef M E ⧸ P) K)).trans Ideal.Quotient.eq_zero_iff_mem
  have hl : π (X l) ≠ 0 := fun q => h ((hπ _).1 q)
  let ξ : Fin M → K := (π (X l))⁻¹ • fun i => π (X i)
  let R := IntermediateField.adjoin E (Set.range ξ)
  let x : Fin M → R := fun i => ⟨ξ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  refine ⟨R, inferInstance, inferInstance, x, Subtype.ext (inv_mul_cancel₀ hl), IntermediateField.lift_injective R ?_,
    fun f m hf => ?_⟩
  · rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  · have h4 : R.val.comp (aeval x) = aeval ξ := algHom_ext fun i => by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      rfl
    have h5 : π = aeval fun i => π (X i) := algHom_ext fun i => by rw [aeval_X]
    rw [← hπ, ← map_eq_zero_iff R.val R.val.injective, ← AlgHom.comp_apply, h4, aeval_def, derivation_killing_submodule.loc_scale _ _ _ hf,
      ← aeval_def, ← h5]
    exact (mul_eq_zero_iff_left (pow_ne_zero m (inv_ne_zero hl))).symm

theorem ambient_hypotheses_imply_good_point : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → existence_good_point_prime_generates := fun o N n d K J _ _ _ G ⟨hG, _, e, γ, hγ⟩ hP => by
  obtain ⟨f1, -, pair_three_eq_not⟩ := o.field N K (AlgebraicClosure K) (saturation_2 (gen G))
  rw [((o.gen N K J G).2.2.2 _ (algebraMap K (AlgebraicClosure K))).1, (o.field N K (AlgebraicClosure K) (gen G)).2.1] at hP
  have hp : (saturation_2 (gen G)).IsPrime := by
    rw [← f1]
    exact Ideal.comap_isPrime _ _
  obtain ⟨l, hl⟩ : ∃ l, X l ∉ saturation_2 (gen G) := not_forall.1 fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2
    ((o.sat N K (gen G)).2.1.le fun l => ⟨1, by rw [pow_one, mul_one]; exact h l⟩))
  obtain ⟨R, _, _, x, x1, ht, hS⟩ := induction_compat_and_involution.evaluation_2 (saturation_2 (gen G)) l hl
  obtain ⟨S, hb⟩ := derivation_killing_submodule.integrality_gluing (n := n) o.sat o.gen o.derivation_axioms_2 o.derive x l x1 G hG hS ht fun hx => by
    obtain ⟨w, c, h1, h2, -⟩ := hγ.2 R _ x hx.1 hx.2
    exact ⟨w, h1, h2⟩
  refine ⟨R, inferInstance, inferInstance, x, ⟨⟨Function.ne_iff.2 ⟨l, x1.trans_ne one_ne_zero⟩, hS⟩, top_unique (ht.ge.trans
    (IntermediateField.adjoin.mono K _ _ (Set.range_subset_iff.2 fun i => ⟨i, l, by rw [x1, div_one]⟩)))⟩,
    hb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n), fun α hα => ?_⟩
  refine field_extension_root_constructions.index_type_constructor x l x1 ht (saturation_2 (gen G)) hS ((saturation_2 (gen G)).map (map (algebraMap K (AlgebraicClosure K)))) (fun f => ?_)
    (fun u v β h => ?_) α hα
  · rw [← Ideal.mem_comap, f1]
  · obtain ⟨π, hπ⟩ := field_extension_root_constructions.proj K (AlgebraicClosure K)
    obtain ⟨g, h1, h2⟩ := pair_three_eq_not (Fin 2) Unit (fun _ => ![u, -v]) ![C 1, C β] π fun _ => by
      rw [Fin.sum_univ_two]
      simpa [sub_eq_add_neg] using h
    have h3 := h2 ()
    rw [Fin.sum_univ_two, field_extension_root_constructions.const π 1 (g 0) (h1 0), field_extension_root_constructions.const π β (g 1) (h1 1), hπ] at h3
    exact ⟨π β, by simpa [sub_eq_add_neg] using h3⟩

end ideal_saturation_main_theorems.B
