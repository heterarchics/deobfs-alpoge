module

public import Proofs.triple_index_evaluation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties
open probabilistic_independence_bounds

section uniform_random_variable
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem indep_equiv_map {E : product_finite_type → Γ} (h : uniform_random_variable E) (e : Γ ≃ Δ) : uniform_random_variable fun ω => e (E ω) :=
  independent_family_measure.indep_equiv_map h e

theorem property_preserved_under_unit_reindexing {E : product_finite_type → Γ} (h : uniform_random_variable E) : uniform_random_variable fun ω (_ : Unit) => E ω :=
  indep_equiv_map h (Equiv.funUnique Unit Γ).symm

theorem equidistributed_pair_iff {E : Fin 2 → product_finite_type → Γ} : (uniform_random_variable fun ω α => E α ω) ↔ uniform_random_variable (shifted_pair (E 0) (E 1)) := by
  refine ⟨fun h => indep_equiv_map h (piFinTwoEquiv fun _ => Γ), fun h => ?_⟩
  convert indep_equiv_map h (piFinTwoEquiv fun _ => Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl

theorem pairwise_indep_sum [AddCommGroup Γ] {A B : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair A B)) :
    uniform_random_variable (shifted_pair (fun ω => A ω + B ω) B) :=
  indep_equiv_map h ((Equiv.prodComm _ _).trans
    ((Equiv.prodShear (Equiv.refl Γ) Equiv.addRight).trans (Equiv.prodComm _ _)))

theorem membership_density_bound {E : product_finite_type → Γ} (h : uniform_random_variable E) (A : Finset Γ) :
    probability_x (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  classical
  refine (independent_family_measure.probability_of_preimage h fun x : Γ => x ∈ A).trans_le ?_
  unfold gl_index_type.probability_x
  gcongr
  exact fun x hx => by simpa using hx

theorem entropy_bound_local [AddCommGroup Γ] {Z : product_finite_type → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [independent_family_measure.entropy_depends_on_restriction hI]
  exact gl_index_type.entropy_upper_bound_log_card _

end uniform_random_variable

theorem nonneg_modular_update_probability (A : product_finite_type → Prop) : 0 ≤ probability_x A := independent_family_measure.nonneg_modular_update_probability A

theorem entropy_monotone_in_event {A A' : product_finite_type → Prop} (h : ∀ ω, A ω → A' ω) : probability_x A ≤ probability_x A' :=
  measureReal_mono fun ω => h ω

theorem entropy_mod_reduction_bound_equidistribution_zeta_properties_3 {S : product_finite_type → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  let C : product_finite_type → Fin 2 := fun ω => ⟨S ω / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω)⟩
  have hR : Loc fun ω => S ω % q := h.pair_relation_base fun _ _ e => by simp only [e]
  have hC : Loc C := h.pair_relation_base fun _ _ e => by simp only [C, e]
  have h₁ : H S ≤ H (shifted_pair (fun ω => S ω % q) C) := entropy_deterministic_map (hR.shifted_pair hC) fun ω ω' e => by
    simp only [shifted_pair, C, Prod.mk.injEq, Fin.mk.injEq] at e
    rw [← Nat.div_add_mod (S ω) q, e.1, e.2, Nat.div_add_mod]
  have h₂ := entropy_pair_subadditivity hR hC
  have h₃ : H C ≤ Real.log 2 := by simpa using entropy_bound_local hC
  linarith

theorem bin_entropy_linear_bound_equidistribution_zeta_properties_3 {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b := by
  have hε0 : 0 ≤ ε := h0.trans h
  have hh := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨hε0, by linarith⟩ h
  linarith [mul_le_mul h hab ha hε0]

theorem index_map_apply_bounded_by_q {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : product_finite_type) : index_map_apply q l ω < q :=
  (ω (index_split q l)).2.trans_eq (Nat.sub_add_cancel hq)

def zmod_eq_equiv (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def digit_as_fin {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : product_finite_type) : Fin q := ⟨index_map_apply q l ω, index_map_apply_bounded_by_q hq l ω⟩
theorem pair_of_distinct_levels_is_valid {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : uniform_random_variable (shifted_pair (digit_as_fin hq l₁) (digit_as_fin hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have hc := equidistributed_pair_iff.1 (a_measurable hq ⟨![l₁, l₂], by simp [hl]⟩)
  convert indep_equiv_map hc ((zmod_eq_equiv q).prodCongr (zmod_eq_equiv q)) using 1
  funext ω
  exact Prod.ext (Fin.ext (ZMod.val_cast_of_lt (index_map_apply_bounded_by_q hq l₁ ω)).symm)
    (Fin.ext (ZMod.val_cast_of_lt (index_map_apply_bounded_by_q hq l₂ ω)).symm)

def fin_swap_equiv {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem glb_approximable_by_finset {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : product_finite_type → Γ}
    {X : product_finite_type → Fin q} {Z : product_finite_type → Δ} (hu : uniform_random_variable (shifted_pair X Z)) (hi : Indep E (shifted_pair X Z)) :
    ∃ Y : product_finite_type → Fin M, uniform_random_variable (shifted_pair Y Z) ∧ Indep E (shifted_pair Y Z) ∧
      probability_x (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have hX := independent_family_measure.indep_fst hu
  have tail : probability_x (fun ω => M ≤ (X ω : ℕ)) ≤ (q - M : ℕ) / q := by
    classical
    refine (membership_density_bound hX (Finset.univ.filter fun x : Fin q => M ≤ (x : ℕ))).trans_eq' (by simp)
      |>.trans ?_
    rw [Fintype.card_fin]
    gcongr
    refine (Finset.card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn).trans
      (Nat.card_Ico M q).le
    simp_all
  have off : ∀ Y : product_finite_type → Fin M, (∀ ω, (X ω : ℕ) < M → (X ω : ℕ) = Y ω) →
      probability_x (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := fun Y hY =>
    (entropy_monotone_in_event fun ω kernel_nonzero_2 => not_lt.1 fun lt => kernel_nonzero_2 (hY ω lt)).trans tail
  obtain rfl | hM2 : M = 1 ∨ 2 ≤ M := by omega
  · refine ⟨fun _ => 0, indep_equiv_map (independent_family_measure.pair_independent_snd hu) (Equiv.uniqueProd _ (Fin 1)).symm,
      hi.mono (independent_family_measure.indep_self E) fun ω ω' e => ?_, off _ fun ω lt => by simp; omega⟩
    simp only [shifted_pair, Prod.mk.injEq] at e
    simp [shifted_pair, e.2]
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨I, hE, hXZ⟩ := independent_family_measure.two_loc_share_finite_set hi.1 hi.2.1
  let k := I.sup Prod.snd + 1
  let U : product_finite_type → Fin M := fun ω => zmod_eq_equiv M (crt_push_filter M k ω)
  have hU : uniform_random_variable U := indep_equiv_map (indep_equiv_map
    (a_measurable hM2 ⟨fun _ : Fin 1 => k, fun _ _ _ => Subsingleton.elim _ _⟩)
    (Equiv.funUnique (Fin 1) (ZMod M))) (zmod_eq_equiv M)
  have entrywise_differentiability_quadratic_form_factorization : DependsOn U ({index_split M k} : Finset pair_index_type_entropy_decomposition_determinant) := fun ω ω' e => by
    simp only [U, crt_push_filter, e (index_split M k) (by simp)]
  have disjoint_spans_preserved : Disjoint I {index_split M k} := Finset.disjoint_singleton_right.2 fun hn => by
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) hn)
  let W := shifted_pair (shifted_pair X Z) U
  have hW : uniform_random_variable W := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hu, hU, indep_of_disjoint_index_sets hXZ entrywise_differentiability_quadratic_form_factorization disjoint_spans_preserved⟩
  have h_bound_87 : Indep E W :=
    ((indep_of_disjoint_index_sets entrywise_differentiability_quadratic_form_factorization (independent_family_measure.depends_on_pair_independent_family_measure_3 hE hXZ) disjoint_spans_preserved.symm).associativity_x hi).2.mono
      (independent_family_measure.indep_self E) fun ω ω' e => by
        simp only [W, shifted_pair, Prod.mk.injEq] at e ⊢
        tauto
  let K : (Fin q × Δ) × Fin M ≃ (Fin M × Δ) × Fin q :=
    { toFun := fun w => (((fin_swap_equiv h (w.1.1, w.2)).1, w.1.2), (fin_swap_equiv h (w.1.1, w.2)).2)
      invFun := fun w =>
        ((((fin_swap_equiv h).symm (w.1.1, w.2)).1, w.1.2), ((fin_swap_equiv h).symm (w.1.1, w.2)).2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  refine ⟨fun ω => (fin_swap_equiv h (X ω, U ω)).1, independent_family_measure.indep_fst (indep_equiv_map hW K),
    h_bound_87.mono (independent_family_measure.indep_self E) fun ω ω' e => ?_,
    off _ fun ω lt => by simp [fin_swap_equiv, lt]⟩
  simp only [W, shifted_pair, Prod.mk.injEq] at e
  simp only [shifted_pair, e]

theorem exists_local_function_crt {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q)
    {E : product_finite_type → Γ} (hi : Indep E (shifted_pair (index_map_apply q l₁) (index_map_apply q l₂))) :
    ∃ Y : product_finite_type → ℕ, (∀ ω, Y ω < q) ∧ uniform_random_variable (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (shifted_pair (fun ω => Y ω / N) (index_map_apply q l₂)) ∧
      Indep E (shifted_pair Y (index_map_apply q l₂)) ∧
      probability_x (fun ω => index_map_apply q l₁ ω ≠ Y ω) ≤ N / q := by
  have valuation_bound_submodule_2 := NeZero.pos N
  have hM : 0 < q / N * N := Nat.mul_pos (Nat.div_pos hN valuation_bound_submodule_2) valuation_bound_submodule_2
  have hi' : Indep E (shifted_pair (digit_as_fin hq l₁) (digit_as_fin hq l₂)) :=
    hi.mono (independent_family_measure.indep_self E) fun ω ω' e => by
      simp_all [shifted_pair, digit_as_fin, index_map_apply]
  obtain ⟨Y, hu, h_winding_integral, hpr⟩ := glb_approximable_by_finset hM (Nat.div_mul_le_self q N) (pair_of_distinct_levels_is_valid hq hl) hi'
  let F := fun ω => finProdFinEquiv.symm (Y ω)
  have hT : uniform_random_variable (shifted_pair (fun ω => (F ω).2) (shifted_pair (fun ω => (F ω).1) (digit_as_fin hq l₂))) :=
    indep_equiv_map hu
      (((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))
  obtain ⟨hm, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hT
  have key : ∀ ω, ((Y ω : ℕ) : ZMod N) = (zmod_eq_equiv N).symm (F ω).2 := fun ω => by
    simp [zmod_eq_equiv, F, finProdFinEquiv, ZMod.natCast_mod]
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), ?_, ?_, ?_, ?_⟩
  · simpa only [key] using indep_equiv_map hm (zmod_eq_equiv N).symm
  · refine hind.mono (fun ω ω' e => by simp only [key, e]) fun ω ω' e => ?_
    simp_all [shifted_pair, digit_as_fin, index_map_apply, F, finProdFinEquiv, Fin.ext_iff]
  · refine h_winding_integral.mono (independent_family_measure.indep_self E) fun ω ω' e => ?_
    simp_all [shifted_pair, digit_as_fin, index_map_apply]
  · refine hpr.trans ?_
    have h₁ := Nat.div_add_mod q N
    have h₂ := Nat.mod_lt q valuation_bound_submodule_2
    rw [mul_comm] at h₁
    gcongr
    omega

end entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties
