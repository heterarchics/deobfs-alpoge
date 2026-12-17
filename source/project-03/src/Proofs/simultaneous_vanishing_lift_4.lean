module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.lift_induction_assembly

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation

theorem monotone_in_s_simultaneous_vanishing_lift {g M s s' : ℕ} (hs : s ≤ s') (h : multi_level_vanishing g M s) : multi_level_vanishing g M s' := by
  have hb : ∀ {ι D : Type} {H : Set D} {F : ι → D → ℂ}, simultaneous_vanishing_simultaneous_vanishing_lift s H F → simultaneous_vanishing_simultaneous_vanishing_lift s' H F :=
    fun ⟨P, hP, hB, boolean_component_weight⟩ => ⟨P, hP, ⟨hB.1.trans hs, hB.2.trans (Nat.pow_le_pow_right two_pos hs)⟩, boolean_component_weight⟩
  exact ⟨fun a f => hb (h.1 a f), fun f f' => hb (h.2.1 f f'), fun E f => hb (h.2.2.1 E f),
    fun f c => hb (h.2.2.2 f c)⟩

theorem construction_simultaneous_vanishing_lift (hT : combined_conclusion_height_bound_roth_theorem) (R : ℕ → ℕ) :
    good_function_structure_probabilistic_independence_bounds fun b => iterated_exp_growth b + ∑ j ∈ Finset.range (b + 1), R j := by
  refine ⟨fun a b hab => Nat.add_le_add (hT.2.1.1 hab) ?_, fun b => (hT.2.1.2 b).trans (Nat.le_add_right _ _)⟩
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem computable_simultaneous_vanishing_lift (hT : combined_conclusion_height_bound_roth_theorem) (left_kernel_of_one_minus_eps : computability_preservation_algebraic_independence_bounding) {R : ℕ → ℕ} (hR : Computable R) :
    Computable (iterated_function_with_sum R) := by
  have hsum : Computable fun b => ∑ j ∈ Finset.range (b + 1), R j := by
    have h := Computable.nat_rec (f := fun b : ℕ => b) (g := fun _ => R 0)
      (h := fun _ (p : ℕ × ℕ) => p.2 + R (p.1 + 1)) Computable.id (Computable.const _)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hR.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))
    refine h.of_eq fun b => ?_
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ← ih]
  have h₀ : Computable fun b => iterated_exp_growth b + ∑ j ∈ Finset.range (b + 1), R j :=
    Primrec.nat_add.to_comp.comp hT.2.2.1 hsum
  rw [iterated_function_with_sum, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  exact left_kernel_of_one_minus_eps _ (left_kernel_of_one_minus_eps _ (left_kernel_of_one_minus_eps _ h₀))

theorem cone_representation_computability_result (hT : combined_conclusion_height_bound_roth_theorem) (left_kernel_of_one_minus_eps : computability_preservation_algebraic_independence_bounding) (subfield_membership_2 : subfield_membership)
    (h_sum_elim_eq : lift_implies_simultaneous_vanishing_lift) (hpres : derivations_wronskians_and_singular_points) (h_lift_preserves_pair : lift_preserves_pair) (hcone : lift_preserves_simultaneous_vanishing_lift_3) (h_homogeneous_in_set : implies_simultaneous_vanishing_lift)
    (weighted_monomial_function : lift_preserves_simultaneous_vanishing_lift_4) (cone_witt_cond : lift_preserves_simultaneous_vanishing_lift_5) (h_cone_extension : cone_extension_property_simultaneous_vanishing_lift) (hbelow : combined_lift_conclusion) : computability_and := by
  intro M₁ M₂ R hL hR
  refine ⟨?_, computable_simultaneous_vanishing_lift hT left_kernel_of_one_minus_eps⟩
  have h₀ := construction_simultaneous_vanishing_lift hT R
  have hR₀ : ∀ j, R j ≤ (fun b => iterated_exp_growth b + ∑ i ∈ Finset.range (b + 1), R i) j := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
      (Nat.le_add_left _ _)
  have hT₀ : ∀ j, iterated_exp_growth j ≤ (fun b => iterated_exp_growth b + ∑ i ∈ Finset.range (b + 1), R i) j := fun _ =>
    Nat.le_add_right _ _
  unfold iterated_function_with_sum
  generalize (fun b => iterated_exp_growth b + ∑ i ∈ Finset.range (b + 1), R i) = G₀ at h₀ hR₀ hT₀ ⊢
  have hH := h₀.iterated_99_composition
  have drop_prefix_x : ∀ G', (∀ b, G₀ b ≤ G' b) → group_hypotheses_conjunction G' := fun G' h => hT.2.2.2.2 G' fun b => (hT₀ b).trans (h b)
  have tt : lift_chain_structure (iterated_99_composition G₀)^[99 ^ 0] group_hypotheses_conjunction := fun G' h => drop_prefix_x G' fun b => (h₀.G_le_f_omega b).trans (by simpa using h b)
  have va : lift_chain_structure (iterated_99_composition G₀)^[99 ^ 0] flatness_divisibility :=
    fun G' h => h_homogeneous_in_set _ G' ⟨h₀, fun b => by simpa using h b⟩ (drop_prefix_x _ fun _ => le_rfl)
  have fa := hH.lift_induction_step 0 fun _ h => weighted_monomial_function _ _ h (tt.at hH 0) (va.at hH 0)
  have pa := hH.lift_induction_step 0 fun _ h => h_lift_preserves_pair _ _ h (tt.at hH 0)
  have fn := hH.lift_induction_step 1 fun _ h => h_sum_elim_eq _ _ h
  have pr := hH.lift_induction_step 1 fun _ h => hpres subfield_membership_2 _ _ h (tt.at hH 1)
  have co := hH.lift_induction_step 1 fun _ h => hcone _ _ h (tt.at hH 1) (pa.at hH 1)
  have pointwise_eq_of_set_family := hH.lift_induction_step 1 fun _ h => cone_witt_cond _ _ h (tt.at hH 1) (fa.at hH 1)
  have hle : ∀ b, G₀ b ≤ (iterated_99_composition G₀)^[99 ^ 2] b := fun b => by
    have h := hH.lift_iterate_monotone (i := 1) (j := 99 ^ 2) (b := b) (b' := b) (by norm_num) le_rfl
    rw [Function.iterate_one] at h
    exact (h₀.G_le_f_omega b).trans h
  have re : growth_bound_vanishing M₂ (iterated_99_composition G₀)^[99 ^ 2] := fun g =>
    ⟨(hR g).1, fun M hM hd => monotone_in_s_simultaneous_vanishing_lift ((hR₀ _).trans (hle _)) ((hR g).2 M hM hd)⟩
  have li : Lift (iterated_99_composition G₀)^[99 ^ 2] (iterated_99_composition^[3] G₀) := hH.lift_from_iterate_dominates 2 fun b =>
    (hH.pow_99_iterate_bounded_by_f_omega (i := 3) (by norm_num) b).trans
      (by simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h₀.iterate_f_omega_monotone 2 1 b)
  exact hbelow h_cone_extension M₁ M₂ _ _ li hL re (fn.at hH 2) (pr.at hH 2) (co.at hH 2) (pointwise_eq_of_set_family.at hH 2)

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
