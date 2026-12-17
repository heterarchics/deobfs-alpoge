module

public import Proofs.triple_index_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties
open probabilistic_independence_bounds

section proper_analytic_action_data
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem measurable_comp_equiv {E : product_finite_type → Γ} (h : proper_analytic_action_data E) (e : Γ ≃ Δ) : proper_analytic_action_data fun ω => e (E ω) := h.comp (equiv_preserves_independence_probabilistic_independence_bounds e)
theorem indep_fun_unit {E : product_finite_type → Γ} (h : proper_analytic_action_data E) : proper_analytic_action_data fun ω (_ : Unit) => E ω :=
  measurable_comp_equiv h (Equiv.funUnique Unit Γ).symm
theorem pair_independent {E : Fin 2 → product_finite_type → Γ} : (proper_analytic_action_data fun ω α => E α ω) ↔ proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (E 0) (E 1)) := by
  refine ⟨fun h => measurable_comp_equiv h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert measurable_comp_equiv h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem pointwise_sum_is_sum_free [AddCommGroup Γ] {A B : product_finite_type → Γ} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A B)) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  obtain ⟨h₁, h₂⟩ := hi.shear_map hA fun b => Equiv.addRight b
  exact indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h₁, hB, h₂⟩
theorem equidistribution_finset_membership_bound {E : product_finite_type → Γ} (h : proper_analytic_action_data E) (A : Finset Γ) :
    probability_x (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, homogeneous_prime_annihilator.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [probability_x, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
theorem local_constant_entropy_bound [AddCommGroup Γ] {Z : product_finite_type → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := integer_module_rank_bound Γ h
  have hS : proper_analytic_action_data fun ω => E ω + Z ω := (hi.shear_map hE fun z => Equiv.addRight z).1
  have h₁ : H (computable_pair_computable_function_closure_5_2 E Z) ≤ H (computable_pair_computable_function_closure_5_2 E fun ω => E ω + Z ω) := entropy_monotone_deterministic_map (hE.1.computable_pair_computable_function_closure_5_2 hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := entropy_subadditivity_joint hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end proper_analytic_action_data

theorem density_nonneg_equidistribution_zeta_properties_2 (A : product_finite_type → Prop) : 0 ≤ probability_x A := measureReal_nonneg
theorem prob_mono_modular_update_probability {A A' : product_finite_type → Prop} (h : ∀ ω, A ω → A' ω) : probability_x A ≤ probability_x A' := measureReal_mono h

theorem entropy_mod_reduction_bound_equidistribution_zeta_properties_2 {S : product_finite_type → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have h_mod_q_loc : Loc fun ω => S ω % q := h.comp (· % q)
  have loc_pair_fst_snd : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (computable_pair_computable_function_closure_5_2 (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    entropy_monotone_deterministic_map (h_mod_q_loc.computable_pair_computable_function_closure_5_2 loc_pair_fst_snd) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := entropy_subadditivity_joint h_mod_q_loc loc_pair_fst_snd
  have h₃ := local_constant_entropy_bound loc_pair_fst_snd
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith

theorem entropy_log_bound_convolution_scaling_entropy_bounds {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))

theorem digit_lt_base {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : product_finite_type) : index_map_apply q l ω < q :=
  (ω (valuation_subring_not_mem_iff q l)).2.trans_eq (Nat.sub_add_cancel hq)
def zmod_equiv_fin (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def digit_as_fin {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : product_finite_type) : Fin q := ⟨index_map_apply q l ω, digit_lt_base hq l ω⟩
theorem distinct_pair_exists {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (digit_as_fin hq l₁) (digit_as_fin hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zmod_equiv_fin q (coeff_in_W_of_sum_mem q l ω) = digit_as_fin hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (digit_lt_base hq l ω))
  have := measurable_comp_equiv (pair_independent.1 (well_behaved_via_embedding hq ⟨_, inj⟩)) ((zmod_equiv_fin q).prodCongr (zmod_equiv_fin q))
  simpa [he] using this

def fin_swap_equiv {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem existence_delta_D_K {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : product_finite_type → Γ} {X : product_finite_type → Fin q}
    {Z : product_finite_type → Δ} (hu : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 X Z)) (hi : Indep E (computable_pair_computable_function_closure_5_2 X Z)) :
    ∃ Y : product_finite_type → Fin M, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 Y Z) ∧ Indep E (computable_pair_computable_function_closure_5_2 Y Z) ∧ probability_x (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, h_indep_subset_4⟩ := integer_module_rank_bound (Fin M) (hi.1.computable_pair_computable_function_closure_5_2 hu.1)
  have h₁ : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 U (computable_pair_computable_function_closure_5_2 X Z)) :=
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hU, hu, h_indep_subset_4.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (fin_swap_equiv h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (fin_swap_equiv h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (indep_pair_iff_probabilistic_independence_bounds_2 (E' := fun ω => (fin_swap_equiv h (X ω, U ω)).2).1 (measurable_comp_equiv h₁ e)).1
  · refine (h_indep_subset_4.shift_assoc hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (indep_pair_iff_probabilistic_independence_bounds_2.1 hu).1
    refine (prob_mono_modular_update_probability fun ω hω => ?_).trans ((equidistribution_finset_membership_bound hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [fin_swap_equiv, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn

theorem exists_tate_curve_reduced {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : product_finite_type → Γ}
    (hi : Indep E (computable_pair_computable_function_closure_5_2 (index_map_apply q l₁) (index_map_apply q l₂))) : ∃ Y : product_finite_type → ℕ, (∀ ω, Y ω < q) ∧ proper_analytic_action_data (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (computable_pair_computable_function_closure_5_2 (fun ω => Y ω / N) (index_map_apply q l₂)) ∧ Indep E (computable_pair_computable_function_closure_5_2 Y (index_map_apply q l₂)) ∧
      probability_x (fun ω => index_map_apply q l₁ ω ≠ Y ω) ≤ N / q := by
  have valuation_bound_submodule := NeZero.pos N
  obtain ⟨Y, hu, hY, of_target⟩ := existence_delta_D_K (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN valuation_bound_submodule) valuation_bound_submodule)
    (Nat.div_mul_le_self q N) (distinct_pair_exists hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq, digit_as_fin, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((zmod_equiv_fin N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (zmod_equiv_fin N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (indep_pair_iff_probabilistic_independence_bounds_2 (E := fun ω => (zmod_equiv_fin N).symm (Y ω).modNat)
    (E' := computable_pair_computable_function_closure_5_2 (fun ω => (Y ω).divNat) (digit_as_fin hq l₂))).1 (measurable_comp_equiv hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, of_target.trans ?_⟩
  · simpa only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq, digit_as_fin, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq, digit_as_fin, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) valuation_bound_submodule
    omega

end entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties
