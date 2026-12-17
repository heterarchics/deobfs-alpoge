module
public import Proofs.finset_update_family
public import Proofs.crt_independence_preservation
public import Proofs.finset_split_transfer
public import Proofs.independent_family_restriction
public import Proofs.field_encoding_injectivity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem val_mod_s_equals_zmod_cast (w : main_construction_data_additive_combinatorics_sieve L) {κ ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos : κ → ν) {ω : ℕ} [NeZero ω] (W : κ → saturation_set → uniform_ball w.D ω) {s : ℕ}
    (α : κ) (hs : s ∣ algebraic_closure_Q_in_C (pos α)) (h_minor_smul : s ∣ ω) (o : saturation_set) (j : w.D) :
    (compose_shifted_family w X pos W α o j).val % s =
      (ZMod.castHom h_minor_smul (ZMod s) ((((X (pos α) o j).val : ℕ) : ZMod ω) - W α o j)).val := by
  have e1 : compose_shifted_family w X pos W α o j = X (pos α) o j - ((((W α o j).val : ℕ)) : ZMod (algebraic_closure_Q_in_C (pos α))) := by
    simp [compose_shifted_family, add_basis_repr_to_zmod, basis_repr_to_zmod, repr_component_eq_val, sub_eq_add_neg]
  have key : ∀ {Q : ℕ} [NeZero Q] (h : s ∣ Q) (y : ZMod Q), y.val % s = (ZMod.castHom h (ZMod s) y).val := by
    intro Q _ h y
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [e1, key hs]
  congr 1
  simp only [map_sub, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem decomposition_with_valuation_bound (w : main_construction_data_additive_combinatorics_sieve L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos amf_construction : κ → ν)
    (hpos : Function.Injective pos) (hft : Function.Injective amf_construction) (hdisj : ∀ α β, pos α ≠ amf_construction β) (s : ℕ)
    (hs : ∀ α, s ∣ algebraic_closure_Q_in_C (pos α) ∧ s ∣ algebraic_closure_Q_in_C (amf_construction α)) [∀ α, NeZero (algebraic_closure_Q_in_C (pos α) / s)] (ω : ℕ) [NeZero ω]
    (W : κ → saturation_set → uniform_ball w.D ω) (h_ratio_le : proper_analytic_action_data (fun o => ((fun γ => X γ o), (fun α => W α o)))) (h_minor_smul : s ∣ ω) :
    ∃ (X₀ : ∀ α, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction α))) (Z : ∀ α, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C (pos α) / s)),
      proper_analytic_action_data (fun o => ((fun γ => X γ o), fun α => X₀ α o)) ∧
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S →
        proper_analytic_action_data (fun o => ((fun α => finset_update_family_cast w S X₀ (compose_shifted_family w X pos W) α o), Z α₀ o))) ∧
      (∀ S : Finset κ, proper_analytic_action_data (fun o α => finset_update_family_cast w S X₀ (compose_shifted_family w X pos W) α o)) ∧
      ∀ α, probability_x (fun o => w.twisted_module_map 1 (compose_shifted_family w X pos W α) o ≠ w.twisted_module_map 1 (X₀ α) o + (s : 𝓞 L) * w.twisted_module_map 1 (Z α) o) ≤
        Fintype.card w.D * (algebraic_closure_Q_in_C (amf_construction α) : ℝ) / algebraic_closure_Q_in_C (pos α) := by
  classical
  have r_nonneg : ∀ α, NeZero (algebraic_closure_Q_in_C (amf_construction α) / s) := fun α => ⟨by
    have h1 := (hs α).2
    have hq : 0 < algebraic_closure_Q_in_C (amf_construction α) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hs' : 0 < s := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (NeZero.ne (algebraic_closure_Q_in_C (amf_construction α))) (zero_dvd_iff.mp h1))
    exact (Nat.div_pos (Nat.le_of_dvd hq h1) hs').ne'⟩
  have indep_pair_iff_mp := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o γ => X γ o) (E' := fun o α => W α o)).mp h_ratio_le
  obtain ⟨h_det_unit, h_unique, prob_ind_bounds_2⟩ := indep_pair_iff_mp
  obtain ⟨triangular_group_structure, h_galois_scaling, h_ev_eq_2⟩ := integer_module_rank_bound (∀ α, uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction α) / s))
    (Z := pair_height_add (fun o γ => X γ o) (fun o α => W α o)) h_ratio_le.1
  have galois_root_ge_one : Indep triangular_group_structure (fun o γ => X γ o) := h_ev_eq_2.mono (Z_independent_of_itself _) (array_satisfies_property_with_shift _ _)
  have h_intro_var_35 : Indep triangular_group_structure (fun o α => W α o) := h_ev_eq_2.mono (Z_independent_of_itself _) (Z_satisfies_property_with_shift _ _)
  have proper_analytic_action_12 : proper_analytic_action_data (fun o α => X (pos α) o) := crt_finset_split_transfer.independent_family_composition algebraic_closure_Q_in_C pos hpos X h_det_unit
  have h_sum_elim_eq : measurable_wrt (fun o α => X (pos α) o) (fun o γ => X γ o) := fun o o' h =>
    funext fun α => congrFun h (pos α)
  have h_proper_analytic_17 : proper_analytic_action_data (pair_height_add (fun o α => X (pos α) o) triangular_group_structure) :=
    indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨proper_analytic_action_12, h_galois_scaling, (galois_root_ge_one.mono (Z_independent_of_itself _) h_sum_elim_eq).symm⟩
  have indep_shift_assoc : Indep (pair_height_add triangular_group_structure (fun o γ => X γ o)) (fun o α => W α o) := (Indep.shift_associativity h_ev_eq_2 prob_ind_bounds_2).1
  have h_indep_shifted_pair_4 : Indep (pair_height_add (fun o α => X (pos α) o) triangular_group_structure) (fun o α => W α o) :=
    indep_shift_assoc.mono (fun o o' h => by
      simp only [pair_height_add, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun α => congrFun h.2 (pos α), h.1⟩) (Z_independent_of_itself _)
  have hTR : proper_analytic_action_data (pair_height_add (fun o α => compose_shifted_family w X pos W α o) triangular_group_structure) := by
    have := (Indep.apply_equiv_x h_proper_analytic_17 h_indep_shifted_pair_4 (fun v => Equiv.prodCongr
      (Equiv.addRight (fun α => basis_repr_to_zmod (w.ext_galois_basis 1) (algebraic_closure_Q_in_C (pos α)) (-(inv_apply_2 (w.ext_galois_basis 1) (v α))))) (Equiv.refl _))).1
    exact this
  obtain ⟨h_mem_filter, -, h_prob_indep_15⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hTR
  have hXZ : proper_analytic_action_data (pair_height_add (fun o α => (field_combine_mod s (compose_shifted_family w X pos W α o) (triangular_group_structure o α) : uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction α))))
      (fun o α => (field_residual_div s (compose_shifted_family w X pos W α o) (triangular_group_structure o α) : uniform_ball w.D (algebraic_closure_Q_in_C (pos α) / s)))) :=
    crt_finset_split_transfer.crt_preserves_independence s (fun α => algebraic_closure_Q_in_C (pos α)) (fun α => algebraic_closure_Q_in_C (amf_construction α)) hs
      (T := compose_shifted_family w X pos W) (R := fun α o => triangular_group_structure o α) hTR
  have h_intro_var : ∀ S : Finset κ, proper_analytic_action_data (pair_height_add (fun o (a : {α // α ∈ S}) => compose_shifted_family w X pos W a o)
      (pair_height_add (fun o (a : {α // α ∉ S}) => (field_combine_mod s (compose_shifted_family w X pos W a o) (triangular_group_structure o a) : uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction a))))
        (fun o (a : {α // α ∉ S}) =>
          (field_residual_div s (compose_shifted_family w X pos W a o) (triangular_group_structure o a) : uniform_ball w.D (algebraic_closure_Q_in_C (pos a) / s))))) := by
    intro S
    have hP : proper_analytic_action_data (pair_height_add (fun o (a : {α // α ∈ S}) => compose_shifted_family w X pos W a o)
        (pair_height_add (fun o (a : {α // α ∉ S}) => compose_shifted_family w X pos W a o) (fun o (a : {α // α ∉ S}) => triangular_group_structure o a))) := by
      let p : ((∀ α, uniform_ball w.D (algebraic_closure_Q_in_C (pos α))) × (∀ α, uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction α) / s))) →+
          ((∀ a : {α // α ∈ S}, uniform_ball w.D (algebraic_closure_Q_in_C (pos a))) × ((∀ a : {α // α ∉ S}, uniform_ball w.D (algebraic_closure_Q_in_C (pos a))) ×
            (∀ a : {α // α ∉ S}, uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction a) / s)))) :=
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
    exact crt_finset_split_transfer.crt_preserves_independence_with_v s (fun a : {α // α ∉ S} => algebraic_closure_Q_in_C (pos a)) (fun a => algebraic_closure_Q_in_C (amf_construction a))
      (fun a => hs a) (T := fun a o => compose_shifted_family w X pos W a o) (R := fun a o => triangular_group_structure o a) _ hP
  refine ⟨fun α o => field_combine_mod s (compose_shifted_family w X pos W α o) (triangular_group_structure o α),
    fun α o => field_residual_div s (compose_shifted_family w X pos W α o) (triangular_group_structure o α), ?_, ?_, ?_, ?_⟩
  ·
    have noetherian_implies_local_constancy : proper_analytic_action_data (pair_height_add (fun o α => W α o) triangular_group_structure) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_unique, h_galois_scaling, h_intro_var_35.symm⟩
    have indep_shifted_pair_13 : Indep (pair_height_add (fun o α => W α o) triangular_group_structure) (fun o γ => X γ o) := by
      have h1 : Indep triangular_group_structure (pair_height_add (fun o α => W α o) (fun o γ => X γ o)) :=
        h_ev_eq_2.mono (Z_independent_of_itself _) (fun o o' h => by
          simp only [pair_height_add, Prod.mk.injEq] at h ⊢
          exact ⟨h.2, h.1⟩)
      exact (Indep.shift_associativity h1 prob_ind_bounds_2.symm).1.mono (fun o o' h => by
        simp only [pair_height_add, Prod.mk.injEq] at h ⊢
        exact ⟨h.2, h.1⟩) (Z_independent_of_itself _)
    have h_approx_cond_3 := (Indep.apply_equiv_x noetherian_implies_local_constancy indep_shifted_pair_13 (fun x => Equiv.prodCongr
      (Equiv.subLeft (fun α j => ((((x (pos α) j).val : ℕ)) : ZMod ω))) (Equiv.refl _))).2
    have hind : Indep (fun o γ => X γ o)
        (fun o α => (field_combine_mod s (compose_shifted_family w X pos W α o) (triangular_group_structure o α) : uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction α)))) := by
      refine (h_approx_cond_3.mono ?_ (Z_independent_of_itself _)).symm
      intro o o' h
      simp only [pair_height_add, Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply,
        Prod.mk.injEq] at h
      funext α j
      have h1 : ((((X (pos α) o j).val : ℕ)) : ZMod ω) - W α o j =
          ((((X (pos α) o' j).val : ℕ)) : ZMod ω) - W α o' j := congrFun (congrFun h.1 α) j
      simp only [field_combine_mod]
      rw [val_mod_s_equals_zmod_cast w X pos W α (hs α).1 h_minor_smul o j, val_mod_s_equals_zmod_cast w X pos W α (hs α).1 h_minor_smul o' j, h1, h.2]
    exact indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_det_unit, joint_valid_implies_component_valid hXZ, hind⟩
  · intro S α₀ hα₀
    have hV := h_intro_var S
    let q : ((∀ a : {α // α ∈ S}, uniform_ball w.D (algebraic_closure_Q_in_C (pos a))) × ((∀ a : {α // α ∉ S}, uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction a))) ×
        (∀ a : {α // α ∉ S}, uniform_ball w.D (algebraic_closure_Q_in_C (pos a) / s)))) →+
        (((∀ a : {α // α ∈ S}, uniform_ball w.D (algebraic_closure_Q_in_C (pos a))) × (∀ a : {α // α ∉ S}, uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction a)))) ×
          uniform_ball w.D (algebraic_closure_Q_in_C (pos α₀) / s)) :=
      { toFun := fun y => ((y.1, y.2.1), y.2.2 ⟨α₀, hα₀⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z =>
      ⟨(z.1.1, (z.1.2, Pi.single (⟨α₀, hα₀⟩ : {α // α ∉ S}) z.2)), by simp [q]⟩
    have h2 := hV.comp (surjective_add_hom_is_measurable q hq)
    exact crt_finset_split_transfer.transfer_via_split w S (fun α o => field_combine_mod s (compose_shifted_family w X pos W α o) (triangular_group_structure o α))
      (compose_shifted_family w X pos W) (fun o => field_residual_div s (compose_shifted_family w X pos W α₀ o) (triangular_group_structure o α₀)) h2
  · intro S
    have hV := h_intro_var S
    let q : ((∀ a : {α // α ∈ S}, uniform_ball w.D (algebraic_closure_Q_in_C (pos a))) × ((∀ a : {α // α ∉ S}, uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction a))) ×
        (∀ a : {α // α ∉ S}, uniform_ball w.D (algebraic_closure_Q_in_C (pos a) / s)))) →+
        ((∀ a : {α // α ∈ S}, uniform_ball w.D (algebraic_closure_Q_in_C (pos a))) × (∀ a : {α // α ∉ S}, uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction a)))) :=
      { toFun := fun y => (y.1, y.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z => ⟨(z.1, (z.2, 0)), rfl⟩
    have h2 := hV.comp (surjective_add_hom_is_measurable q hq)
    exact crt_finset_split_transfer.transfer_without_V w S (fun α o => field_combine_mod s (compose_shifted_family w X pos W α o) (triangular_group_structure o α))
      (compose_shifted_family w X pos W) h2
  · intro α
    have lift_property : proper_analytic_action_data (compose_shifted_family w X pos W α) := (indep_pi_iff.mp h_mem_filter).1 α
    have proper_analytic_action_7 : proper_analytic_action_data (fun o => triangular_group_structure o α) := (indep_pi_iff (E := fun α o => triangular_group_structure o α)).mp h_galois_scaling |>.1 α
    have indep_composed_family : Indep (compose_shifted_family w X pos W α) (fun o => triangular_group_structure o α) :=
      h_prob_indep_15.mono (fun o o' h => congrFun h α) (fun o o' h => congrFun h α)
    exact independent_pair_counting_bound (w.ext_galois_basis 1) (hs α).1 (hs α).2 lift_property proper_analytic_action_7 indep_composed_family

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
