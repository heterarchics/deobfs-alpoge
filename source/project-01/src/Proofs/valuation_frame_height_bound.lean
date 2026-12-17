import Proofs.derivation_valuation_frame
import Proofs.valuation_embedding_chain

set_option autoImplicit false

open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.D

namespace ideal_saturation_main_theorems.K

theorem frames_2.frames (fin_measurable : finite_set_valuation_frame_property) : valuation_transfer_scheme fun K _ _ _ _ _ _ _ x ψ τ _ => ∃ (M : ℕ) (f : K), f ≠ 0 ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ ρ, Frame ℚ O {z | good_basis_data ψ O x → O.valuation z = 1} τ ρ ∧
      ∀ i, f * one_2 τ i * ρ ^ M ∈ O := by
  intro K ι _ _ _ s p m x ψ τ π top forall_measurable pi_ne_zero_3 fr
  have hT : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) ''
      {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔ good_basis_data ψ O x) := by
    refine fun O fiber_over_set => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩
    · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
      have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
        induction P using MvPolynomial.induction_on with
        | C c => rw [aeval_C]; exact fiber_over_set c
        | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
        | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
      have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
      rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
      exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
    · rw [z, map_zero] at e
      exact zero_ne_one e
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])
  obtain ⟨M, f, pair_zero_eq_eq, h⟩ := fin_measurable K p m _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range x, top⟩)
    ((Set.toFinite {l | aeval x (ψ l) ≠ 0}).image fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) (by
      rintro _ ⟨l, -, rfl⟩
      exact ⟨(Set.finite_range x).insert _, top_unique (top.ge.trans
        (IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)))⟩) forall_measurable pi_ne_zero_3 fun O fiber_over_set => by
      simpa only [hT O fiber_over_set, good_basis_data] using fr O fiber_over_set
  exact ⟨M, f, pair_zero_eq_eq, fun O fiber_over_set => by simpa only [hT O fiber_over_set] using h O fiber_over_set⟩

theorem valuation_frame_implies_height_bound (fin_measurable : finite_set_valuation_frame_property) (partial_sum_mul_element : height_bound_via_frame) : height_bound_via := by
  intro K ι _ _ _ s p m x ψ τ π top forall_measurable pi_ne_zero_3 fr
  obtain ⟨M, f, pair_zero_eq_eq, h⟩ := frames_2.frames fin_measurable K ι s p m x ψ τ π top forall_measurable pi_ne_zero_3 fr
  exact partial_sum_mul_element K ι s p M x ψ τ f top forall_measurable pair_zero_eq_eq h

theorem auxiliary_polynomial_height_bound_conclusion (fin_measurable : finite_set_valuation_frame_property) (paired_weight_bracket_h_e_op_o : height_bound_algebraic_independent_specialization_derivation_frame_existence_3) : B.height_bound_via_auxiliary_polynomial := by
  intro K ι _ _ _ s p m x ψ τ π top forall_measurable pi_ne_zero_3 fr u₀ w r hw
  by_cases c : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, 0, by simp, fun F _ _ y M _ M0 on _ good => ?_⟩
    obtain ⟨-, l, e⟩ := good ⊤ (le_antisymm ((ValuationSubring.valuation_le_one_iff ⊤ (M : F)).2 trivial) (by
      have := (ValuationSubring.valuation_le_one_iff ⊤ (M : F)⁻¹).2 trivial
      rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 M0.ne'))] at this))
    rw [on _ (not_not.1 fun n => c ⟨l, n⟩), map_zero] at e
    exact absurd e zero_ne_one
  obtain ⟨M, f, pair_zero_eq_eq, h⟩ := frames_2.frames fin_measurable K ι s p m x ψ τ π top forall_measurable pi_ne_zero_3 fr
  obtain ⟨u, w', u0, hw', hb⟩ := paired_weight_bracket_h_e_op_o K ι s p M x ψ τ f top c forall_measurable pair_zero_eq_eq h
  obtain ⟨c, hb⟩ := hb r
  refine ⟨u, c, u0, fun F _ _ y N hr theta_nonvanishing_bound on ne good a => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at ne
  have e := on (w a * u - w' a * u₀) (by rw [map_sub, map_mul, map_mul, hw, hw']; ring)
  rw [map_sub, map_mul, map_mul, sub_eq_zero, ← div_eq_div_iff ne.2 ne.1] at e
  exact e ▸ hb F y N hr theta_nonvanishing_bound on ne.1 good a

theorem auxiliary_to_division_height_bound (h : B.height_bound_via_auxiliary_polynomial) : division_height_bound := by
  intro K ι _ _ _ s p m x ψ τ π top forall_measurable pi_ne_zero_3 fr u₀ w r j hw
  obtain ⟨u, c, u0, hb⟩ := h K ι s p m x ψ τ π top forall_measurable pi_ne_zero_3 fr u₀ w r hw
  exact ⟨u, c, u0, fun F _ _ y M a b d e g i => (hb F y M a b d e g i).trans (le_add_of_nonneg_right
    (div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (by positivity)))⟩

end ideal_saturation_main_theorems.K
