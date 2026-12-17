import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace valuation_symmetry_and_equality

theorem eq_of_val_and_v_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : log_cubed_bound a = log_cubed_bound b) (h2 : valuation_int_part a = valuation_int_part b) :
    a = b := by
  simp only [log_cubed_bound, valuation_int_part, ha, hb, ↓reduceDIte, neg_inj] at h1 h2
  rw [← WithZero.coe_unzero ha, ← WithZero.coe_unzero hb]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem finset_sup_perm_invariant_valuation_symmetry_and_equality {α β : Type*} [Fintype α] [SemilatticeSup β] [OrderBot β] (e : α ≃ α)
    (f : α → β) : Finset.univ.sup (f ∘ e) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := f ∘ e) (Finset.mem_univ (e.symm i))
    simpa using this

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem perm_invariance_of (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  exact finset_sup_perm_invariant_valuation_symmetry_and_equality σ (fun i => w (u i))

theorem derivation_symmetric_fn_perm_invariant (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    pair_sup D w (u ∘ σ) = pair_sup D w u := by
  unfold pair_sup
  have h : ∀ c : Fin 4 × Fin 4, pp D w (u ∘ σ) c.1 c.2 =
      ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) c := by
    intro c
    simp only [pp, perm_invariance_of]
    rfl
  rw [show (fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2) =
    ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) from funext h]
  exact finset_sup_perm_invariant_valuation_symmetry_and_equality _ _

theorem dependent_condition_perm_invariant {D : Derivation K F F} {u : Fin 4 → F} (h : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (σ : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, hij⟩ := h.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem derivative_component_bound [CharZero K] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 := by
  have kernel_nonzero_3 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have hc := S.const d 2
  rw [map_ofNat] at hc
  have e : S.w d 2 = S.base_valuation 2 := by
    refine eq_of_val_and_v_eq ((Valuation.ne_zero_iff _).2 kernel_nonzero_3) ((Valuation.ne_zero_iff _).2 kernel_nonzero_3)
      (S.size d 2) ?_
    rw [hc, S.valuation_int_zero]
  rw [e]
  simpa only [Nat.cast_ofNat] using S.small

end valuation_symmetry_and_equality

theorem valuation_symmetry_and_equality : implication_chain_to_sub_flat_consequence := by
  intro h_axioms_conj h_nu_in_lattice exponential_over_theta hO h_rank_eq_key K F _ _ _ _ _ D u h_solution_exists S q0 q hb rational_in_zmultiples_implies_zero hf
  have h0 : S.base_valuation 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  by_cases ideal_restriction_norm_bound : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u
  · by_cases hz : exists_small_pair D S.base_valuation u
    · obtain ⟨i, hi⟩ := hz
      set σ : Perm (Fin 4) := swap 1 i.succ with hσ
      have weight_orthogonality_transfer := (h_axioms_conj K F D u h_solution_exists S.base_valuation S.δ0 q0 h0 S.alpha_idempotent_on_projection rational_in_zmultiples_implies_zero).2.1
      have h_sum_extend := valuation_symmetry_and_equality.dependent_condition_perm_invariant h_solution_exists σ
      have low_bound_apply : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 (u ∘ σ) := by
        intro τ E hE
        rw [weight_orthogonality_transfer σ]
        exact ideal_restriction_norm_bound (σ * τ) E hE
      have hnn : cross_pair_norm D S.base_valuation (u ∘ σ) < pair_sup D S.base_valuation (u ∘ σ) := by
        rw [valuation_symmetry_and_equality.derivation_symmetric_fn_perm_invariant]
        exact hi
      obtain ⟨f, hf1, hf2, degree_bound_result⟩ := (h_rank_eq_key K F D (u ∘ σ) h_sum_extend S q0 q hb rational_in_zmultiples_implies_zero hf low_bound_apply hnn).1
      refine ⟨f, hf1, fun d => ?_, degree_bound_result⟩
      have e := (h_axioms_conj K F D u h_solution_exists (S.w d) (S.δ d) (q d) (valuation_symmetry_and_equality.derivative_component_bound S d) (S.ap d)
        (hf d)).2.1 σ
      have h := hf2 d
      unfold ratio_mod_p at h ⊢
      rwa [e] at h
    · by_cases ho : all_sums_small S.base_valuation u
      · exact (hO K F D u h_solution_exists S q0 q hb rational_in_zmultiples_implies_zero hf ideal_restriction_norm_bound hz ho).1
      · exact (exponential_over_theta K F D u h_solution_exists S q0 q hb rational_in_zmultiples_implies_zero hf ideal_restriction_norm_bound hz ho).1
  · exact h_nu_in_lattice K F D u h_solution_exists S q0 q hb rational_in_zmultiples_implies_zero hf ideal_restriction_norm_bound

end bounded_height_framework.valuation_dichotomy_main
