module
public import Proofs.finset_update_family
public import Proofs.crt_cyclic_decomposition
public import Proofs.finset_split_transfer
public import Proofs.independent_family_restrict
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem val_mod_s_equals_zmod_cast (w : main_construction_data_additive_combinatorics_sieve L) {κ ν : Type} {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
    (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (pos : κ → ν) {ω : ℕ} [NeZero ω] (W : κ → product_finite_type → vec_mod_q w.D ω) {s : ℕ}
    (α : κ) (hs : s ∣ reindexed_Q (pos α)) (h_minor_smul : s ∣ ω) (o : product_finite_type) (j : w.D) :
    (compose_shifted_family w X pos W α o j).val % s =
      (ZMod.castHom h_minor_smul (ZMod s) ((((X (pos α) o j).val : ℕ) : ZMod ω) - W α o j)).val := by
  have e1 : compose_shifted_family w X pos W α o j = X (pos α) o j - ((((W α o j).val : ℕ)) : ZMod (reindexed_Q (pos α))) := by
    simp [compose_shifted_family, add_basis_repr_to_zmod, basis_repr_to_zmod, basis_repr_rounding, sub_eq_add_neg]
  have key : ∀ {Q : ℕ} [NeZero Q] (h : s ∣ Q) (y : ZMod Q), y.val % s = (ZMod.castHom h (ZMod s) y).val := by
    intro Q _ h y
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [e1, key hs]
  congr 1
  simp only [map_sub, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem decomposition_with_valuation_bound (w : main_construction_data_additive_combinatorics_sieve L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (pos amf_construction : κ → ν)
    (hpos : Function.Injective pos) (hft : Function.Injective amf_construction) (hdisj : ∀ α β, pos α ≠ amf_construction β) (s : ℕ)
    (hs : ∀ α, s ∣ reindexed_Q (pos α) ∧ s ∣ reindexed_Q (amf_construction α)) [∀ α, NeZero (reindexed_Q (pos α) / s)] (ω : ℕ) [NeZero ω]
    (W : κ → product_finite_type → vec_mod_q w.D ω) (h_ratio_le : uniform_random_variable (fun o => ((fun γ => X γ o), (fun α => W α o)))) (h_minor_smul : s ∣ ω) :
    ∃ (X₀ : ∀ α, product_finite_type → vec_mod_q w.D (reindexed_Q (amf_construction α))) (Z : ∀ α, product_finite_type → vec_mod_q w.D (reindexed_Q (pos α) / s)),
      uniform_random_variable (fun o => ((fun γ => X γ o), fun α => X₀ α o)) ∧
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S →
        uniform_random_variable (fun o => ((fun α => finset_update_family_cast w S X₀ (compose_shifted_family w X pos W) α o), Z α₀ o))) ∧
      (∀ S : Finset κ, uniform_random_variable (fun o α => finset_update_family_cast w S X₀ (compose_shifted_family w X pos W) α o)) ∧
      ∀ α, probability_x (fun o => w.twisted_module_map 1 (compose_shifted_family w X pos W α) o ≠ w.twisted_module_map 1 (X₀ α) o + (s : 𝓞 L) * w.twisted_module_map 1 (Z α) o) ≤
        Fintype.card w.D * (reindexed_Q (amf_construction α) : ℝ) / reindexed_Q (pos α) := by
  classical
  have r_nonneg : ∀ α, NeZero (reindexed_Q (amf_construction α) / s) := fun α => ⟨by
    have h1 := (hs α).2
    have hq : 0 < reindexed_Q (amf_construction α) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hs' : 0 < s := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (NeZero.ne (reindexed_Q (amf_construction α))) (zero_dvd_iff.mp h1))
    exact (Nat.div_pos (Nat.le_of_dvd hq h1) hs').ne'⟩
  have indep_pair_iff_mp := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o γ => X γ o) (E' := fun o α => W α o)).mp h_ratio_le
  obtain ⟨h_det_unit, h_unique_2, prob_ind_bounds_2⟩ := indep_pair_iff_mp
  obtain ⟨option_eval_logheight, h_galois_scaling, h_ev_eq⟩ := exists_independent_rename (∀ α, vec_mod_q w.D (reindexed_Q (amf_construction α) / s))
    (Z := shifted_pair (fun o γ => X γ o) (fun o α => W α o)) h_ratio_le.1
  have galois_root_ge_one : Indep option_eval_logheight (fun o γ => X γ o) := h_ev_eq.mono (indep_self _) (indep_left _ _)
  have h_intro_var_18 : Indep option_eval_logheight (fun o α => W α o) := h_ev_eq.mono (indep_self _) (indep_right _ _)
  have proper_analytic_action_21 : uniform_random_variable (fun o α => X (pos α) o) := crt_finset_split_transfer.injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds reindexed_Q pos hpos X h_det_unit
  have h_sum_elim_eq : measurable_wrt (fun o α => X (pos α) o) (fun o γ => X γ o) := fun o o' h =>
    funext fun α => congrFun h (pos α)
  have h_proper_analytic_32 : uniform_random_variable (shifted_pair (fun o α => X (pos α) o) option_eval_logheight) :=
    indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨proper_analytic_action_21, h_galois_scaling, (galois_root_ge_one.mono (indep_self _) h_sum_elim_eq).symm⟩
  have indep_shift_assoc_2 : Indep (shifted_pair option_eval_logheight (fun o γ => X γ o)) (fun o α => W α o) := (Indep.associativity_x h_ev_eq prob_ind_bounds_2).1
  have h_indep_shifted_pair_6 : Indep (shifted_pair (fun o α => X (pos α) o) option_eval_logheight) (fun o α => W α o) :=
    indep_shift_assoc_2.mono (fun o o' h => by
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun α => congrFun h.2 (pos α), h.1⟩) (indep_self _)
  have hTR : uniform_random_variable (shifted_pair (fun o α => compose_shifted_family w X pos W α o) option_eval_logheight) := by
    have := (Indep.rel_update h_proper_analytic_32 h_indep_shifted_pair_6 (fun v => Equiv.prodCongr
      (Equiv.addRight (fun α => basis_repr_to_zmod (w.basis_poly_term 1) (reindexed_Q (pos α)) (-(lift_vec_to_O (w.basis_poly_term 1) (v α))))) (Equiv.refl _))).1
    exact this
  obtain ⟨h_mem_filter, -, h_prob_indep_19⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hTR
  have hXZ : uniform_random_variable (shifted_pair (fun o α => (field_combine_mod s (compose_shifted_family w X pos W α o) (option_eval_logheight o α) : vec_mod_q w.D (reindexed_Q (amf_construction α))))
      (fun o α => (field_residual_div s (compose_shifted_family w X pos W α o) (option_eval_logheight o α) : vec_mod_q w.D (reindexed_Q (pos α) / s)))) :=
    crt_finset_split_transfer.crt_preserves_independence s (fun α => reindexed_Q (pos α)) (fun α => reindexed_Q (amf_construction α)) hs
      (T := compose_shifted_family w X pos W) (R := fun α o => option_eval_logheight o α) hTR
  have h_intro_var_2 : ∀ S : Finset κ, uniform_random_variable (shifted_pair (fun o (a : {α // α ∈ S}) => compose_shifted_family w X pos W a o)
      (shifted_pair (fun o (a : {α // α ∉ S}) => (field_combine_mod s (compose_shifted_family w X pos W a o) (option_eval_logheight o a) : vec_mod_q w.D (reindexed_Q (amf_construction a))))
        (fun o (a : {α // α ∉ S}) =>
          (field_residual_div s (compose_shifted_family w X pos W a o) (option_eval_logheight o a) : vec_mod_q w.D (reindexed_Q (pos a) / s))))) := by
    intro S
    have hP : uniform_random_variable (shifted_pair (fun o (a : {α // α ∈ S}) => compose_shifted_family w X pos W a o)
        (shifted_pair (fun o (a : {α // α ∉ S}) => compose_shifted_family w X pos W a o) (fun o (a : {α // α ∉ S}) => option_eval_logheight o a))) := by
      let p : ((∀ α, vec_mod_q w.D (reindexed_Q (pos α))) × (∀ α, vec_mod_q w.D (reindexed_Q (amf_construction α) / s))) →+
          ((∀ a : {α // α ∈ S}, vec_mod_q w.D (reindexed_Q (pos a))) × ((∀ a : {α // α ∉ S}, vec_mod_q w.D (reindexed_Q (pos a))) ×
            (∀ a : {α // α ∉ S}, vec_mod_q w.D (reindexed_Q (amf_construction a) / s)))) :=
        { toFun := fun y => (fun a => y.1 a, (fun a => y.1 a, fun a => y.2 a)), map_zero' := rfl,
          map_add' := fun _ _ => rfl }
      have hp : Function.Surjective p := by
        intro z
        refine ⟨(fun α => if h : α ∈ S then z.1 ⟨α, h⟩ else z.2.1 ⟨α, h⟩,
          fun α => if h : α ∈ S then 0 else z.2.2 ⟨α, h⟩), ?_⟩
        refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
        · simp [p, a.2]
        · simp [p, a.2]
        · simp [p, a.2]
      have := hTR.comp (surjective_add_hom_is_measurable p hp)
      exact this
    exact crt_finset_split_transfer.crt_preserves_independence_with_v s (fun a : {α // α ∉ S} => reindexed_Q (pos a)) (fun a => reindexed_Q (amf_construction a))
      (fun a => hs a) (T := fun a o => compose_shifted_family w X pos W a o) (R := fun a o => option_eval_logheight o a) _ hP
  refine ⟨fun α o => field_combine_mod s (compose_shifted_family w X pos W α o) (option_eval_logheight o α),
    fun α o => field_residual_div s (compose_shifted_family w X pos W α o) (option_eval_logheight o α), ?_, ?_, ?_, ?_⟩
  ·
    have noetherian_implies_local_constancy : uniform_random_variable (shifted_pair (fun o α => W α o) option_eval_logheight) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_unique_2, h_galois_scaling, h_intro_var_18.symm⟩
    have indep_shifted_pair_14 : Indep (shifted_pair (fun o α => W α o) option_eval_logheight) (fun o γ => X γ o) := by
      have h1 : Indep option_eval_logheight (shifted_pair (fun o α => W α o) (fun o γ => X γ o)) :=
        h_ev_eq.mono (indep_self _) (fun o o' h => by
          simp only [shifted_pair, Prod.mk.injEq] at h ⊢
          exact ⟨h.2, h.1⟩)
      exact (Indep.associativity_x h1 prob_ind_bounds_2.symm).1.mono (fun o o' h => by
        simp only [shifted_pair, Prod.mk.injEq] at h ⊢
        exact ⟨h.2, h.1⟩) (indep_self _)
    have h_approx_cond_14 := (Indep.rel_update noetherian_implies_local_constancy indep_shifted_pair_14 (fun x => Equiv.prodCongr
      (Equiv.subLeft (fun α j => ((((x (pos α) j).val : ℕ)) : ZMod ω))) (Equiv.refl _))).2
    have hind : Indep (fun o γ => X γ o)
        (fun o α => (field_combine_mod s (compose_shifted_family w X pos W α o) (option_eval_logheight o α) : vec_mod_q w.D (reindexed_Q (amf_construction α)))) := by
      refine (h_approx_cond_14.mono ?_ (indep_self _)).symm
      intro o o' h
      simp only [shifted_pair, Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply,
        Prod.mk.injEq] at h
      funext α j
      have h1 : ((((X (pos α) o j).val : ℕ)) : ZMod ω) - W α o j =
          ((((X (pos α) o' j).val : ℕ)) : ZMod ω) - W α o' j := congrFun (congrFun h.1 α) j
      simp only [field_combine_mod]
      rw [val_mod_s_equals_zmod_cast w X pos W α (hs α).1 h_minor_smul o j, val_mod_s_equals_zmod_cast w X pos W α (hs α).1 h_minor_smul o' j, h1, h.2]
    exact indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_det_unit, indep_fst hXZ, hind⟩
  · intro S α₀ hα₀
    have hV := h_intro_var_2 S
    let q : ((∀ a : {α // α ∈ S}, vec_mod_q w.D (reindexed_Q (pos a))) × ((∀ a : {α // α ∉ S}, vec_mod_q w.D (reindexed_Q (amf_construction a))) ×
        (∀ a : {α // α ∉ S}, vec_mod_q w.D (reindexed_Q (pos a) / s)))) →+
        (((∀ a : {α // α ∈ S}, vec_mod_q w.D (reindexed_Q (pos a))) × (∀ a : {α // α ∉ S}, vec_mod_q w.D (reindexed_Q (amf_construction a)))) ×
          vec_mod_q w.D (reindexed_Q (pos α₀) / s)) :=
      { toFun := fun y => ((y.1, y.2.1), y.2.2 ⟨α₀, hα₀⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z =>
      ⟨(z.1.1, (z.1.2, Pi.single (⟨α₀, hα₀⟩ : {α // α ∉ S}) z.2)), by simp [q]⟩
    have h2 := hV.comp (surjective_add_hom_is_measurable q hq)
    exact crt_finset_split_transfer.transfer_via_split w S (fun α o => field_combine_mod s (compose_shifted_family w X pos W α o) (option_eval_logheight o α))
      (compose_shifted_family w X pos W) (fun o => field_residual_div s (compose_shifted_family w X pos W α₀ o) (option_eval_logheight o α₀)) h2
  · intro S
    have hV := h_intro_var_2 S
    let q : ((∀ a : {α // α ∈ S}, vec_mod_q w.D (reindexed_Q (pos a))) × ((∀ a : {α // α ∉ S}, vec_mod_q w.D (reindexed_Q (amf_construction a))) ×
        (∀ a : {α // α ∉ S}, vec_mod_q w.D (reindexed_Q (pos a) / s)))) →+
        ((∀ a : {α // α ∈ S}, vec_mod_q w.D (reindexed_Q (pos a))) × (∀ a : {α // α ∉ S}, vec_mod_q w.D (reindexed_Q (amf_construction a)))) :=
      { toFun := fun y => (y.1, y.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z => ⟨(z.1, (z.2, 0)), rfl⟩
    have h2 := hV.comp (surjective_add_hom_is_measurable q hq)
    exact crt_finset_split_transfer.transfer_without_V w S (fun α o => field_combine_mod s (compose_shifted_family w X pos W α o) (option_eval_logheight o α))
      (compose_shifted_family w X pos W) h2
  · intro α
    have lift_property_2 : uniform_random_variable (compose_shifted_family w X pos W α) := (indep_pi_iff.mp h_mem_filter).1 α
    have proper_analytic_action_13 : uniform_random_variable (fun o => option_eval_logheight o α) := (indep_pi_iff (E := fun α o => option_eval_logheight o α)).mp h_galois_scaling |>.1 α
    have indep_composed_family : Indep (compose_shifted_family w X pos W α) (fun o => option_eval_logheight o α) :=
      h_prob_indep_19.mono (fun o o' h => congrFun h α) (fun o o' h => congrFun h α)
    exact independent_pair_counting_bound (w.basis_poly_term 1) (hs α).1 (hs α).2 lift_property_2 proper_analytic_action_13 indep_composed_family

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
