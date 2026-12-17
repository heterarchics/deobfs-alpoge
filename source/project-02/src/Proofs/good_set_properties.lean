import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem all_theorem.all {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (m : integral_valuation_structure L t) {κ : Type}
    (s : Finset κ) (p : κ → ring_hom_data L t → Prop) (h : ∀ x ∈ s, generic_valuation_property (p x)) : generic_valuation_property fun b => ∀ x ∈ s, p x b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s _ ih =>
    simpa using m.both _ _ (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem all_theorem.mono {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {p q : ring_hom_data L t → Prop}
    (h : generic_valuation_property p) (hq : ∀ b, p b → q b) : generic_valuation_property q := h.imp fun _ h => ⟨h.1, fun b hb => hq b (h.2 b hb)⟩

open IntermediateField Polynomial all_theorem in
theorem placeholder_theorem_one : prop_m_implication_chain_h_to_conclusion := by
  intro grothendieck_group _ L Ω F _ _ _ _ _ _ t ht hg C
  have m := grothendieck_group.combined_axioms.mean L Ω t ht
  have := ht.closed
  have cs : ∀ a : Ω, generic_valuation_property fun b : ring_hom_data L t => a = 0 ∨ b.1 a = 1 := fun a =>
    (eq_or_ne a 0).elim (fun h => ⟨1, one_ne_zero, fun _ _ => Or.inl h⟩) fun h => ⟨a, h, fun _ => Or.inr⟩
  have q_cross_term : ∀ p : Polynomial Ω, generic_valuation_property fun b : ring_hom_data L t => ∀ w, valuation_subring_condition_Frame b.1 w C.X.x →
      w (aeval C.X.x p) ≤ 1 ∧ (w (aeval C.X.x p))⁻¹ ≤ 1 := fun p => by
    refine mono (m.both _ _ (cs p.leadingCoeff) (all m p.roots.toFinset _ fun a _ => cs a)) fun b hb w hw => ?_
    have e : w (aeval C.X.x p) = b.1 p.leadingCoeff := by
      conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
      rw [map_mul, map_mul, aeval_C, hw.val_eq_b_on_algebra_map, map_multiset_prod, map_multiset_prod, Multiset.prod_eq_one, mul_one]
      simp only [Multiset.map_map, Multiset.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      rcases hb.2 a (Multiset.mem_toFinset.2 ha) with h | h <;> simpa [h] using (hw a).2
    rcases hb.1 with h | h <;> simp [e, h]
  have le : ∀ f : F, generic_valuation_property fun b : ring_hom_data L t => ∀ w, valuation_subring_condition_Frame b.1 w C.X.x → w f ≤ 1 := fun f => by
    have := (grothendieck_group.def_X.derivation_negativity_degree Ω F C.X.x fun c h => by simpa [h] using C.X.hD).1
    obtain ⟨p, hp, h0⟩ := Algebra.IsIntegral.isIntegral (R := Ω⟮C.X.x⟯) f
    refine mono (all m (Finset.range p.natDegree) (fun i b => ∀ w, valuation_subring_condition_Frame b.1 w C.X.x → w (p.coeff i : F) ≤ 1)
      fun i _ => ?_) fun b hb w hw => not_lt.1 fun h1 => ?_
    · obtain ⟨u, v, h⟩ := (mem_adjoin_simple_iff Ω _).1 (p.coeff i).2
      refine mono (m.both _ _ (q_cross_term u) (q_cross_term v)) fun b hb w hw => ?_
      rw [h, map_div₀, div_eq_mul_inv]
      exact mul_le_one' (hb.1 w hw).1 (hb.2 w hw).2
    · rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
        add_eq_zero_iff_eq_neg] at h0
      have := w.map_sum_lt (s := Finset.range p.natDegree) (f := fun i => algebraMap _ F (p.coeff i) * f ^ i)
        (pow_ne_zero p.natDegree (zero_lt_one.trans h1).ne') fun i hi => by
          rw [map_mul, map_pow]
          exact (mul_le_of_le_one_left' (hb i hi w hw)).trans_lt (pow_lt_pow_right₀ h1 (Finset.mem_range.1 hi))
      rw [h0] at this
      simp at this
  refine fun f pair_zero_eq_encode_decode_state => mono (m.both _ _ (le f) (le f⁻¹)) fun b hb w hw => (hb.1 w hw).antisymm ?_
  simpa [inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero w).2 pair_zero_eq_encode_decode_state))] using hb.2 w hw

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
