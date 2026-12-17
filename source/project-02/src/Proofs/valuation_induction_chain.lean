import Proofs.algebraic_adjoin_transitivity_2

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal

theorem valuation_interpolation_implies_bound_induction : valuation_interpolation_implies_bound_setup := by
  intro hP
  refine ⟨?_, fun m hC F M E _ _ _ _ _ _ _ ι a s W hW hF => ?_⟩
  · rintro F M E _ _ _ _ _ _ _ ι a s W - hF n e ⟨f, -, hl⟩
    have h := hF.fin
    rw [Nat.choose_zero_right, mul_one, degree_2]
    rw [range_eq_empty, adjoin_empty] at h ⊢
    have : FiniteDimensional F E := .trans F (⊥ : IntermediateField F E) E
    simpa using (hl.map' (IsScalarTower.toAlgHom F M E).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraMap M E).injective)).fintype_card_le_finrank
  have hc : (Fin.cons s fun _ => s : Fin (m + 1) → Finset ι) = fun _ => s := funext (Fin.cases rfl fun _ => rfl)
  have h_k_g_snd := hC F M E ι a s s W hW
  rw [hc] at h_k_g_snd
  have halg : ∀ z : M, z ∈ bounded_set_by_valuation_function F 0 → IsAlgebraic F z := fun z hz => by_contra fun hn => by
    obtain ⟨v, frame_derivative_formula, h2⟩ := hP F M Unit (fun _ => z) (fun _ => 2) (algebraicIndependent_unique_type_iff.2 hn) (by simp)
    have := hz v frame_derivative_formula
    rw [h2 ()] at this
    norm_num at this
  have h0 : bounded_independent_size F (bounded_set_by_valuation_function F (0 - norm_of_finset a s)) 0 := by
    rintro (_ | e) ⟨f, hf, hl⟩
    · rfl
    obtain ⟨h1, h2⟩ := (bounded_set_by_valuation_function.mul_inverse_iff a s).1 (hf 0)
    refine ((algIndep_outside_adjoin hF.free (range .inl) .inr Sum.inr_injective (by simp)).transcendental 0 ?_).elim
    refine mem_algebraicClosure_iff.1 (sum_mem fun i hi => ?_)
    refine mem_algebraicClosure_iff.2 (.mul ?_ (.tower_top _ (.algebraMap (R := F) ?_)))
    · exact is_algebraic_intermediate_field (subset_adjoin _ _ ⟨.inl (0, i), mem_range_self _, rfl⟩)
    simpa [hl.ne_zero 0] using (halg _ h1).inv.mul (halg _ (h2 i hi))
  intro n
  induction n with
  | zero => simpa using h_k_g_snd hF 0 0 0 (by simp) h0
  | succ n ih =>
    have := h_k_g_snd hF (n + 1) _ _ le_rfl (by rwa [succ_nsmul, add_sub_cancel_right])
    rw [← mul_add, add_comm ((n + (m + 1)).choose _), ← add_assoc, add_right_comm n m, ← Nat.choose_succ_succ'] at this
    exact this

theorem valuation_secondary_result : prop_i_field_extension_valuation := by
  intro hC hU hL hI hS h_last_component_13 hO F M _ _ _ _ r x hx
  obtain ⟨E, _, _, W, hW⟩ := (hL M (Fin (r + 1) × M)).1
  let _ : Algebra F E := ((algebraMap M E).comp (algebraMap F M)).toAlgebra
  have : IsScalarTower F M E := .of_algebraMap_eq fun _ => rfl
  have hu : ∀ m, valuation_bound_m m := fun m => m.rec hU.1 fun m h => hU.2 m (hC m h)
  have hf := fun A => hI F M E _ x W A hx hW
  exact ⟨fun A => degree_2 F (scaled_y0 W id A), fun σ A => hS F M E M _ W id A σ hW, fun A h => (hf A h).finrank_ge_one,
    fun A h => hO F M E ‹_› r x W A hx hW h, fun A h => hu _ F M E M id A W hW.free (hf _ fun _ => h),
    fun A B h h' => hC r (hu r) F M E M id B A W hW.free (hf _ (Fin.cases h' fun _ => h)),
    fun A h => h_last_component_13 F M E _ W A hW h (hf _ fun _ => h)⟩

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
