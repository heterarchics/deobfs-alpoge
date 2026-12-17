import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace opaque_prop_implication_theorem

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem finite_intersection_pred (k : main_prop_structure) (h : transcendental_extension_setup L t) {ι : Type} (p : ι → ring_hom_data L t → Prop)
    (hp : ∀ i, generic_valuation_property (p i)) (s : Finset ι) : generic_valuation_property fun b => ∀ i ∈ s, p i b := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨1, one_ne_zero, fun _ _ i hi => by simp at hi⟩
  · intro a s _ ih
    obtain ⟨c, hc, hb⟩ := (k.local_existence_main h).both _ _ (hp a) ih
    refine ⟨c, hc, fun b hb1 i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    exacts [(hb b hb1).1, (hb b hb1).2 i hi]

theorem valuation_bound_on_transcendental (k : main_prop_structure) [alg_closed_char_zero_with_transcendental_ext Ω F] (h : transcendental_extension_setup L t) (x : F)
    (hx : ∀ c, x ≠ algebraMap Ω F c) {ι : Type} [Fintype ι] (g : ι → F) :
    generic_valuation_property fun b : ring_hom_data L t => ∀ i, ∀ w, valuation_subring_condition_Frame b.1 w x → w (g i) ≤ 1 := by
  obtain ⟨c, hc, hb⟩ := finite_intersection_pred k h (fun i b => ∀ w, valuation_subring_condition_Frame b.1 w x → w (g i) ≤ 1)
    (fun i => k.residue_field_approx_2 L Ω F t h x (g i) hx) Finset.univ
  exact ⟨c, hc, fun b hb1 i => hb b hb1 i (Finset.mem_univ i)⟩

theorem iterated_derivation_linear (D : Derivation Ω F F) {r : ℕ} (a : Fin r → Ω) (e : Fin r → F) (n : ℕ) :
    (⇑D)^[n] (∑ j, a j • e j) = ∑ j, a j • (⇑D)^[n] (e j) := by
  have hp : (⇑D)^[n] = ⇑((D : F →ₗ[Ω] F) ^ n) := by rw [Module.End.coe_pow]; rfl
  rw [hp]
  simp [map_sum, map_smul]

theorem norm_bound_from_val_and_coefficient {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} {x : F} (hg : valuation_subring_condition_Frame b w x)
    (D : Derivation Ω F F) (hD : ∀ f, w (D f) ≤ w f) {r : ℕ} (e : Fin r → F)
    (det_bound_divisibility : (Matrix.of fun i j : Fin r => (⇑D)^[i] (e j)).det ≠ 0) (he : ∀ j, w (e j) ≤ 1)
    (hinv : ∀ j k, w ((Matrix.of fun i j : Fin r => (⇑D)^[i] (e j))⁻¹ j k) ≤ 1) :
    orthogonal_basis b w e := by
  intro a
  have tower_growth_result : ∀ n f, w ((⇑D)^[n] f) ≤ w f := by
    intro n
    induction n with
    | zero => intro f; exact le_rfl
    | succ n ih => intro f; rw [Function.iterate_succ_apply']; exact (hD _).trans (ih f)
  apply le_antisymm
  · apply Valuation.map_sum_le
    intro j _
    rw [Algebra.smul_def, map_mul, (hg (a j)).1]
    calc b (a j) * w (e j) ≤ b (a j) * 1 := mul_le_mul_right (he j) _
      _ = b (a j) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro j _
    set M : Matrix (Fin r) (Fin r) F := Matrix.of fun i j : Fin r => (⇑D)^[i] (e j) with hM
    have hy : M *ᵥ (fun j => algebraMap Ω F (a j)) =
        fun i : Fin r => (⇑D)^[i] (∑ j, a j • e j) := by
      funext i
      rw [iterated_derivation_linear]
      simp [M, Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm]
    have hc : (fun j => algebraMap Ω F (a j)) =
        M⁻¹ *ᵥ (fun i : Fin r => (⇑D)^[i] (∑ j, a j • e j)) := by
      rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det_bound_divisibility),
        Matrix.one_mulVec]
    have hj : algebraMap Ω F (a j) = _ := congrFun hc j
    rw [← (hg (a j)).1, hj]
    simp only [Matrix.mulVec, dotProduct]
    apply Valuation.map_sum_le
    intro k _
    rw [map_mul]
    calc w (M⁻¹ j k) * w ((⇑D)^[k] (∑ j, a j • e j)) ≤ 1 * w (∑ j, a j • e j) :=
          mul_le_mul' (hinv j k) (tower_growth_result k _)
      _ = w (∑ j, a j • e j) := one_mul _

end opaque_prop_implication_theorem

theorem opaque_prop_implication_theorem : scheme_structure_implies_linear_independence_from_nonmembership := by
  intro k L Ω F _ _ _ _ _ _ t h x r e hx he
  obtain ⟨D, hD⟩ := k.def_X.exists_derivation_unit Ω F x hx
  have det_bound_divisibility : (Matrix.of fun i j : Fin r => (⇑D)^[i] (e j)).det ≠ 0 :=
    k.witt_cross_product Ω F ⟨x, D, hD⟩ r e he
  obtain ⟨c, hc, hb⟩ := (k.local_existence_main h).both _ _ (opaque_prop_implication_theorem.valuation_bound_on_transcendental k h x hx e)
    (opaque_prop_implication_theorem.valuation_bound_on_transcendental k h x hx
      fun p : Fin r × Fin r => (Matrix.of fun i j : Fin r => (⇑D)^[i] (e j))⁻¹ p.1 p.2)
  refine ⟨c, hc, fun b hb1 w hw => ?_⟩
  obtain ⟨-, hcon, -⟩ := k.val_ev_dominated_by_const L Ω F t h b w x hw
  have hD' : ∀ f, w (D f) ≤ w f :=
    hcon (D.restrictScalars ℤ) (fun c => by simp) (by simp [hD])
  exact opaque_prop_implication_theorem.norm_bound_from_val_and_coefficient hw D hD' e det_bound_divisibility (fun j => (hb b hb1).1 j w hw)
    (fun j k => (hb b hb1).2 (j, k) w hw)

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
