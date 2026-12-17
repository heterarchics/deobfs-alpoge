module
public import Proofs.height_scaling_subfield

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

namespace projectivization_field_extension_coe

variable {F : Type} [Field F] [CharZero F] (E : IntermediateField ℚ F)

def coe_fin2_to_submodule (x : Fin 2 → E) : Fin 2 → F := fun i => (x i : F)

lemma coe_fin2_nonzero {x : Fin 2 → E} (hx : x ≠ 0) : coe_fin2_to_submodule E x ≠ 0 := by
  intro h0
  apply hx
  funext i
  have := congrFun h0 i
  simpa [coe_fin2_to_submodule] using this

lemma coe_fin2_smul (a : E) (x : Fin 2 → E) : coe_fin2_to_submodule E (a • x) = (a : F) • coe_fin2_to_submodule E x := by
  funext i
  simp [coe_fin2_to_submodule]

def projectivization_coe_map (Q : Projectivization E (Fin 2 → E)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F (coe_fin2_to_submodule E Q.rep) (coe_fin2_nonzero E Q.rep_nonzero)

lemma projectivization_coe_mk (x : Fin 2 → E) (hx : x ≠ 0) :
    projectivization_coe_map E (Projectivization.mk E x hx) = Projectivization.mk F (coe_fin2_to_submodule E x) (coe_fin2_nonzero E hx) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
  unfold projectivization_coe_map
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨((a : E) : F), by rw [← ha, Units.smul_def, coe_fin2_smul]⟩

end projectivization_field_extension_coe

open projectivization_field_extension_coe in
theorem root_transfer_conjecture_height_conjectures_and_cross_ratio_3 : projectivization_field_extension_coe := by
  intro algebra_map_injective_2 h_nonneg_invariance F _ _ E δ f h c hc hf hE B hB
  have key : ∀ (x : Fin 2 → E) (hx : x ≠ 0), f.has_degenerate_orbit (coe_fin2_to_submodule E x) →
      Projectivization.mk F (coe_fin2_to_submodule E x) (coe_fin2_nonzero E hx) ∈
        projectivization_coe_map E '' {Q : Projectivization E (Fin 2 → E) | h.has_degenerate_orbit Q.rep} := by
    intro x hx hfx
    refine ⟨Projectivization.mk E x hx, ?_, projectivization_coe_mk E x hx⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
    show h.has_degenerate_orbit (Projectivization.mk E x hx).rep
    rw [← ha, Units.smul_def, h_nonneg_invariance _ _ h _ _ a.ne_zero, algebra_map_injective_2 F E δ f h c hc hf x]
    exact hfx
  have hsub : {P : Projectivization F (Fin 2 → F) | f.has_degenerate_orbit P.rep} ⊆
      projectivization_coe_map E '' {Q : Projectivization E (Fin 2 → E) | h.has_degenerate_orbit Q.rep} := by
    intro P hP
    have hP' : f.has_degenerate_orbit P.rep := hP
    have hr := P.rep_nonzero
    by_cases h1 : P.rep 1 = 0
    · have h0 : P.rep 0 ≠ 0 := by
        intro h0
        apply hr
        funext i
        fin_cases i <;> simp [h0, h1]
      have boolean_component_weight : P.rep = P.rep 0 • ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [h1]
      have hx : (![1, 0] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
      have hc' : coe_fin2_to_submodule E ![1, 0] = ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [coe_fin2_to_submodule]
      have hfx : f.has_degenerate_orbit (coe_fin2_to_submodule E ![1, 0]) := by
        rw [hc', ← h_nonneg_invariance _ _ f _ _ h0, ← boolean_component_weight]
        exact hP'
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 0, by rw [hc', ← boolean_component_weight]⟩
    · set t := P.rep 0 / P.rep 1 with ht
      have boolean_component_weight : P.rep = P.rep 1 • ![t, 1] := by
        funext i
        fin_cases i <;> simp [ht, mul_div_cancel₀ _ h1]
      have htp : f.has_degenerate_orbit ![t, 1] := by
        rw [← h_nonneg_invariance _ _ f _ _ h1, ← boolean_component_weight]
        exact hP'
      have all_t_in_e := hE t htp
      have hx : (![⟨t, all_t_in_e⟩, 1] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 1)
      have hc' : coe_fin2_to_submodule E ![⟨t, all_t_in_e⟩, 1] = ![t, 1] := by
        funext i
        fin_cases i <;> simp [coe_fin2_to_submodule]
      have hfx : f.has_degenerate_orbit (coe_fin2_to_submodule E ![⟨t, all_t_in_e⟩, 1]) := by
        rw [hc']
        exact htp
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 1, by rw [hc', ← boolean_component_weight]⟩
  calc {P : Projectivization F (Fin 2 → F) | f.has_degenerate_orbit P.rep}.encard
      ≤ (projectivization_coe_map E '' {Q : Projectivization E (Fin 2 → E) | h.has_degenerate_orbit Q.rep}).encard :=
        Set.encard_le_encard hsub
    _ ≤ {Q : Projectivization E (Fin 2 → E) | h.has_degenerate_orbit Q.rep}.encard := Set.encard_image_le _ _
    _ ≤ B := hB

end bounded_height_framework.height_conjectures_and_cross_ratio
