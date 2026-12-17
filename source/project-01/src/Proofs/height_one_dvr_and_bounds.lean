import Proofs.homogeneous_ideal_properties

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E
namespace ideal_saturation_main_theorems.W
theorem dvr_of_valuation_powers.is_discrete_valuation_ring_of_valuation_powers {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : IsDiscreteValuationRing (v.valuation K).valuationSubring :=
  inferInstance
theorem dvr_of_valuation_powers.exists_bounded (up : inductive_step_property_ideal_theory_main) : ∃ U : ℕ → ℕ, Computable U ∧ ∀ (a b : ℕ) (c κ : ℕ → ℕ → ℕ → ℕ), computable_ideal_enumeration.bounded_support_step a b c →
    (∀ N d r, 1 ≤ r → ∃ σ, N + d ≤ σ ∧ U σ ≤ κ N d r ∧ c N (U σ) r ≤ κ N d r) → good_ideal_structure_2.bounded_support_step a b κ := by
  obtain ⟨U, hU, h⟩ := up
  refine ⟨U, hU, fun a b c κ w k N n d K _ _ S => ?_⟩
  obtain ⟨σ, nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := k N d (finrank ℚ K) finrank_pos
  have c0 : 0 ≤ derivation_frame_existence.computable_ideal_enumeration.computable_cond S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _))
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have l := mul_le_mul_of_nonneg_right (Nat.cast_le.2 pair_three_eq_mul) c0
  obtain ⟨T, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := w N n (U σ) K S
  exact ⟨T, t1.trans (Real.exp_le_exp.2 l), fun J m => (t2 J m).imp fun G g => ⟨g.1, fun f x => ⟨(g.2 f x).1.totalDegree_le.trans pair_two_eq_add, fun α => ((g.2 f x).2 α).trans l⟩⟩,
    fun I m ln g => bound_on_bind_one_pow_height_bound_parameters I (h σ N n d a b K I nat_index_eq m).1 ln fun v x => (h σ N n d a b K I nat_index_eq m).2 _ (dvr_of_valuation_powers.is_discrete_valuation_ring_of_valuation_powers v) (g v x)⟩
theorem auxiliary_implication_chain_to_conjunction : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → monotone_majorization → inductive_step_property_ideal_theory_main → height_bound_implication_chain := by
  intro _ k cm up
  obtain ⟨U, hU, h⟩ := dvr_of_valuation_powers.exists_bounded up
  have c : ∀ g, Computable g → Computable fun σ => g (σ + U σ) + U σ := fun g x => ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1
  constructor <;> rintro ⟨G, hG, w⟩ <;> obtain ⟨g, x, m, l⟩ := cm G hG
  · exact ⟨_, c g x, fun a a0 => h a 0 _ _ (w a a0) fun N d r r1 => ⟨N + d + a, le_self_add, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
      Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩⟩
  · exact ⟨_, c g x, fun a b a0 index_three => h a b _ _ (w a b a0 index_three) fun N d r _ => ⟨N + d + a + b + r, by omega, le_add_self, ((l _).trans (m (by omega))).trans le_self_add⟩⟩
end ideal_saturation_main_theorems.W
