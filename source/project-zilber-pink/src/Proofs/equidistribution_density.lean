module

public import Proofs.minkowski_triple_index_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.measure_minkowski_constructions
open probabilistic_independence_bounds

section proper_analytic_action_data
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem equiv_preserves_valid_config {E : saturation_set → Γ} (h : proper_analytic_action_data E) (e : Γ ≃ Δ) : proper_analytic_action_data fun ω => e (E ω) :=
  independent_family_measure.equiv_preserves_valid_config h e

theorem equidistributed_constant_extension {E : saturation_set → Γ} (h : proper_analytic_action_data E) : proper_analytic_action_data fun ω (_ : Unit) => E ω :=
  equiv_preserves_valid_config h (Equiv.funUnique Unit Γ).symm

theorem equidistributed_pair_iff {E : Fin 2 → saturation_set → Γ} : (proper_analytic_action_data fun ω α => E α ω) ↔ proper_analytic_action_data (pair_height_add (E 0) (E 1)) := by
  refine ⟨fun h => equiv_preserves_valid_config h (piFinTwoEquiv fun _ => Γ), fun h => ?_⟩
  convert equiv_preserves_valid_config h (piFinTwoEquiv fun _ => Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl

theorem pairwise_indep_sum [AddCommGroup Γ] {A B : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add A B)) :
    proper_analytic_action_data (pair_height_add (fun ω => A ω + B ω) B) :=
  equiv_preserves_valid_config h ((Equiv.prodComm _ _).trans
    ((Equiv.prodShear (Equiv.refl Γ) Equiv.addRight).trans (Equiv.prodComm _ _)))

theorem membership_density_bound {E : saturation_set → Γ} (h : proper_analytic_action_data E) (A : Finset Γ) :
    probability_x (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  classical
  refine (independent_family_measure.probability_of_preimage h fun x : Γ => x ∈ A).trans_le ?_
  unfold holomorphic_function.probability_x
  gcongr
  exact fun x hx => by simpa using hx

theorem entropy_bound_local [AddCommGroup Γ] {Z : saturation_set → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [independent_family_measure.entropy_depends_on_restriction hI]
  exact holomorphic_function.entropy_upper_bound_log_card _

end proper_analytic_action_data

theorem density_nonneg_equidistribution_zeta_properties_3 (A : saturation_set → Prop) : 0 ≤ probability_x A := independent_family_measure.density_nonneg_equidistribution_zeta_properties_3 A

theorem density_monotone_equidistribution_zeta_properties_3 {A A' : saturation_set → Prop} (h : ∀ ω, A ω → A' ω) : probability_x A ≤ probability_x A' :=
  measureReal_mono fun ω => h ω

theorem entropy_mod_reduction_bound_equidistribution_zeta_properties_3 {S : saturation_set → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  let C : saturation_set → Fin 2 := fun ω => ⟨S ω / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω)⟩
  have hR : Loc fun ω => S ω % q := h.pair_relation_base fun _ _ e => by simp only [e]
  have hC : Loc C := h.pair_relation_base fun _ _ e => by simp only [C, e]
  have h₁ : H S ≤ H (pair_height_add (fun ω => S ω % q) C) := entropy_deterministic_map (hR.pair_height_add hC) fun ω ω' e => by
    simp only [pair_height_add, C, Prod.mk.injEq, Fin.mk.injEq] at e
    rw [← Nat.div_add_mod (S ω) q, e.1, e.2, Nat.div_add_mod]
  have h₂ := entropy_pair_subadditivity hR hC
  have h₃ : H C ≤ Real.log 2 := by simpa using entropy_bound_local hC
  linarith

theorem bin_entropy_linear_bound_equidistribution_zeta_properties_3 {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b := by
  have hε0 : 0 ≤ ε := h0.trans h
  have hh := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨hε0, by linarith⟩ h
  linarith [mul_le_mul h hab ha hε0]

theorem index_map_apply_bounded_by_q {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : saturation_set) : index_map_apply q l ω < q :=
  (ω (trace_JAJA q l)).2.trans_eq (Nat.sub_add_cancel hq)

def zmod_equiv_fin (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def digit_as_fin {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : saturation_set) : Fin q := ⟨index_map_apply q l ω, index_map_apply_bounded_by_q hq l ω⟩
theorem pair_of_distinct_levels_is_valid {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : proper_analytic_action_data (pair_height_add (digit_as_fin hq l₁) (digit_as_fin hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have hc := equidistributed_pair_iff.1 (slice_preserves_validity hq ⟨![l₁, l₂], by simp [hl]⟩)
  convert equiv_preserves_valid_config hc ((zmod_equiv_fin q).prodCongr (zmod_equiv_fin q)) using 1
  funext ω
  exact Prod.ext (Fin.ext (ZMod.val_cast_of_lt (index_map_apply_bounded_by_q hq l₁ ω)).symm)
    (Fin.ext (ZMod.val_cast_of_lt (index_map_apply_bounded_by_q hq l₂ ω)).symm)

def fin_swap_equiv {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem exists_approximation_with_small_disagreement {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : saturation_set → Γ}
    {X : saturation_set → Fin q} {Z : saturation_set → Δ} (hu : proper_analytic_action_data (pair_height_add X Z)) (hi : Indep E (pair_height_add X Z)) :
    ∃ Y : saturation_set → Fin M, proper_analytic_action_data (pair_height_add Y Z) ∧ Indep E (pair_height_add Y Z) ∧
      probability_x (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have hX := independent_family_measure.joint_valid_implies_component_valid hu
  have tail : probability_x (fun ω => M ≤ (X ω : ℕ)) ≤ (q - M : ℕ) / q := by
    classical
    refine (membership_density_bound hX (Finset.univ.filter fun x : Fin q => M ≤ (x : ℕ))).trans_eq' (by simp)
      |>.trans ?_
    rw [Fintype.card_fin]
    gcongr
    refine (Finset.card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn).trans
      (Nat.card_Ico M q).le
    simp_all
  have off : ∀ Y : saturation_set → Fin M, (∀ ω, (X ω : ℕ) < M → (X ω : ℕ) = Y ω) →
      probability_x (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := fun Y hY =>
    (density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero => not_lt.1 fun lt => kernel_nonzero (hY ω lt)).trans tail
  obtain rfl | hM2 : M = 1 ∨ 2 ≤ M := by omega
  · refine ⟨fun _ => 0, equiv_preserves_valid_config (independent_family_measure.pairwise_indep_proj_right hu) (Equiv.uniqueProd _ (Fin 1)).symm,
      hi.mono (independent_family_measure.Z_independent_of_itself E) fun ω ω' e => ?_, off _ fun ω lt => by simp; omega⟩
    simp only [pair_height_add, Prod.mk.injEq] at e
    simp [pair_height_add, e.2]
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨I, hE, hXZ⟩ := independent_family_measure.two_loc_share_finite_set hi.1 hi.2.1
  let k := I.sup Prod.snd + 1
  let U : saturation_set → Fin M := fun ω => zmod_equiv_fin M (submodule_finite_support_basis M k ω)
  have hU : proper_analytic_action_data U := equiv_preserves_valid_config (equiv_preserves_valid_config
    (slice_preserves_validity hM2 ⟨fun _ : Fin 1 => k, fun _ _ _ => Subsingleton.elim _ _⟩)
    (Equiv.funUnique (Fin 1) (ZMod M))) (zmod_equiv_fin M)
  have entrywise_differentiability_quadratic_form_factorization : DependsOn U ({trace_JAJA M k} : Finset pair_index_type_entropy_decomposition_determinant) := fun ω ω' e => by
    simp only [U, submodule_finite_support_basis, e (trace_JAJA M k) (by simp)]
  have disjoint_spans_preserved : Disjoint I {trace_JAJA M k} := Finset.disjoint_singleton_right.2 fun hn => by
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) hn)
  let W := pair_height_add (pair_height_add X Z) U
  have hW : proper_analytic_action_data W := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hu, hU, indep_of_disjoint_index_sets hXZ entrywise_differentiability_quadratic_form_factorization disjoint_spans_preserved⟩
  have h_bound_79 : Indep E W :=
    ((indep_of_disjoint_index_sets entrywise_differentiability_quadratic_form_factorization (independent_family_measure.depends_on_pair_independent_family_measure_3 hE hXZ) disjoint_spans_preserved.symm).shift_associativity hi).2.mono
      (independent_family_measure.Z_independent_of_itself E) fun ω ω' e => by
        simp only [W, pair_height_add, Prod.mk.injEq] at e ⊢
        tauto
  let K : (Fin q × Δ) × Fin M ≃ (Fin M × Δ) × Fin q :=
    { toFun := fun w => (((fin_swap_equiv h (w.1.1, w.2)).1, w.1.2), (fin_swap_equiv h (w.1.1, w.2)).2)
      invFun := fun w =>
        ((((fin_swap_equiv h).symm (w.1.1, w.2)).1, w.1.2), ((fin_swap_equiv h).symm (w.1.1, w.2)).2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  refine ⟨fun ω => (fin_swap_equiv h (X ω, U ω)).1, independent_family_measure.joint_valid_implies_component_valid (equiv_preserves_valid_config hW K),
    h_bound_79.mono (independent_family_measure.Z_independent_of_itself E) fun ω ω' e => ?_,
    off _ fun ω lt => by simp [fin_swap_equiv, lt]⟩
  simp only [W, pair_height_add, Prod.mk.injEq] at e
  simp only [pair_height_add, e]

theorem exists_modular_approximation_equidistribution_zeta_properties {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q)
    {E : saturation_set → Γ} (hi : Indep E (pair_height_add (index_map_apply q l₁) (index_map_apply q l₂))) :
    ∃ Y : saturation_set → ℕ, (∀ ω, Y ω < q) ∧ proper_analytic_action_data (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (pair_height_add (fun ω => Y ω / N) (index_map_apply q l₂)) ∧
      Indep E (pair_height_add Y (index_map_apply q l₂)) ∧
      probability_x (fun ω => index_map_apply q l₁ ω ≠ Y ω) ≤ N / q := by
  have valuation_bound_submodule_2 := NeZero.pos N
  have hM : 0 < q / N * N := Nat.mul_pos (Nat.div_pos hN valuation_bound_submodule_2) valuation_bound_submodule_2
  have hi' : Indep E (pair_height_add (digit_as_fin hq l₁) (digit_as_fin hq l₂)) :=
    hi.mono (independent_family_measure.Z_independent_of_itself E) fun ω ω' e => by
      simp_all [pair_height_add, digit_as_fin, index_map_apply]
  obtain ⟨Y, hu, h_winding_integral, hpr⟩ := exists_approximation_with_small_disagreement hM (Nat.div_mul_le_self q N) (pair_of_distinct_levels_is_valid hq hl) hi'
  let F := fun ω => finProdFinEquiv.symm (Y ω)
  have hT : proper_analytic_action_data (pair_height_add (fun ω => (F ω).2) (pair_height_add (fun ω => (F ω).1) (digit_as_fin hq l₂))) :=
    equiv_preserves_valid_config hu
      (((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))
  obtain ⟨hm, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hT
  have key : ∀ ω, ((Y ω : ℕ) : ZMod N) = (zmod_equiv_fin N).symm (F ω).2 := fun ω => by
    simp [zmod_equiv_fin, F, finProdFinEquiv, ZMod.natCast_mod]
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), ?_, ?_, ?_, ?_⟩
  · simpa only [key] using equiv_preserves_valid_config hm (zmod_equiv_fin N).symm
  · refine hind.mono (fun ω ω' e => by simp only [key, e]) fun ω ω' e => ?_
    simp_all [pair_height_add, digit_as_fin, index_map_apply, F, finProdFinEquiv, Fin.ext_iff]
  · refine h_winding_integral.mono (independent_family_measure.Z_independent_of_itself E) fun ω ω' e => ?_
    simp_all [pair_height_add, digit_as_fin, index_map_apply]
  · refine hpr.trans ?_
    have h₁ := Nat.div_add_mod q N
    have h₂ := Nat.mod_lt q valuation_bound_submodule_2
    rw [mul_comm] at h₁
    gcongr
    omega

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties
