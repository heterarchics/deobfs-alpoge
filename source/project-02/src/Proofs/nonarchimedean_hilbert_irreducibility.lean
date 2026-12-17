import Proofs.valuation_structure_transfer

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open Module special_subvariety_dynamical_conjectures scheme_height_bounds morphism_structure_transfer
open scoped Classical

namespace nonarchimedean_sup_bound

theorem nonarchimedean_product_sup_bound {I J : Type} [Fintype I] [Finite J] (s : I → dual_algebraic_closure_Q) (t : J → dual_algebraic_closure_Q) (j : J) (hj : t j ≠ 0) (M : I → ℕ)
    (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (hna : IsNonarchimedean v) (frame_derivative_formula : ∀ i, v (M i) * v (s i / t j) ≤ 1) :
    v (∏ i, M i : ℕ) * ((⨆ i, v (s i)) / ⨆ j, v (t j)) ≤ 1 := by
  have logHeight_nat_bound : ∀ m : ℕ, v (m : dual_algebraic_closure_Q) ≤ 1 := fun m => hna.apply_natCast_le_one (by simp) (by simp)
  have hMs : ∀ i, v ((∏ i, M i : ℕ) : dual_algebraic_closure_Q) ≤ v (M i : dual_algebraic_closure_Q) := fun i => by
    rw [Nat.cast_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun _ _ => logHeight_nat_bound _)
  have h1 : v (t j) ≤ ⨆ j, v (t j) := le_ciSup (f := fun j => v (t j)) (Finite.bddAbove_range _) j
  have h2 := v.pos hj
  rw [← mul_div_assoc, div_le_one (h2.trans_le h1), Real.mul_iSup_of_nonneg (v.nonneg _)]
  refine Real.iSup_le (fun i => le_trans ?_ h1) (h2.le.trans h1)
  have := frame_derivative_formula i
  rw [map_div₀, ← mul_div_assoc, div_le_one h2] at this
  exact (mul_le_mul_of_nonneg_right (hMs i) (v.nonneg _)).trans this

end nonarchimedean_sup_bound

theorem implies_main_structure_to_generic_point : cone_lift_transfer_2 := by
  intro hP hD A hA P _ V κ _ a R h_fintype_kappa coeff_derivative_map thin f ⟨I, J, S, T, hS, hT, hf⟩
  have := hS.1.1
  have := hT.1.1
  have hQ : indexed_compatible_family V (fun π => I π × J π) fun π τ j => S π τ j.1 / T π τ j.2 := ⟨hS.1.finprod_2 hT.1,
    A.div (A.pull (ρ := fun p : Σ π, I π × J π => ⟨p.1, p.2.1⟩) hS.2 ((admissible_growth.approx_pi .id').sigma_mk _))
      (A.pull (ρ := fun p : Σ π, I π × J π => ⟨p.1, p.2.2⟩) hT.2 ((admissible_growth.approx_pi .id').sigma_mk _))⟩
  obtain ⟨c, matrix_product_identity_implication, hc⟩ := hA P V κ a R h_fintype_kappa coeff_derivative_map thin _ _ hQ
  have binary_op_e_definable := hS.1.2
  refine ⟨fun π => (Nat.card (I π) * c π * c π : ℕ), by fun_prop, fun π σ y hy F _ _ _ hF => ?_⟩
  let s : I π → dual_algebraic_closure_Q := S π ⟨dual_algebraic_closure_Q, y, .trivial⟩
  let t : J π → dual_algebraic_closure_Q := T π ⟨dual_algebraic_closure_Q, y, .trivial⟩
  obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := Function.ne_iff.1 (hf π ⟨dual_algebraic_closure_Q, y, .trivial⟩).1
  obtain ⟨h1, h2⟩ := hc π σ y .trivial hy
  have key : ∀ i, ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ c π * finrank ℚ F * (c π * (ht (y ∘ a π) + 1)) ∧
      ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, IsNonarchimedean v → v M * v (s i / t j) ≤ 1 := fun i => by
    obtain ⟨q, q0, q_bracket_bound, pm_identity⟩ := h2 F hF (i, j)
    obtain ⟨M, M0, gram_determinant_properties, M2⟩ := hD F (s i / t j) q q0 pm_identity
    obtain ⟨p0, p1⟩ := hP.part.1 _ _ (fun j : I π × J π => s j.1 / t j.2) ![s i / t j] fun l =>
      .inr (.inr ⟨(i, j), by simp⟩)
    refine ⟨M, M0, gram_determinant_properties.trans ?_, M2⟩
    gcongr
    exact p1.trans h1
  choose M M0 gram_determinant_properties M2 using key
  have := Fintype.ofFinite (I π)
  refine ⟨∏ i, M i, Finset.prod_ne_zero_iff.2 fun i _ => M0 i, ?_, fun v hna => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (M0 i)]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => gram_determinant_properties i).trans (le_of_eq ?_)
    simp only [Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
    push_cast
    ring
  · have e : f π ⟨dual_algebraic_closure_Q, y, v⟩ = (⨆ i, v (s i)) / ⨆ j, v (t j) := (hf π _).2.trans (congrArg₂ _
      (iSup_congr fun i => congrArg v (algebraic_independent_cons hS π y _ _ i)) (iSup_congr fun i => congrArg v (algebraic_independent_cons hT π y _ _ i)))
    rw [e]
    exact nonarchimedean_sup_bound.nonarchimedean_product_sup_bound s t j hj M v hna fun i => M2 i v hna

end bounded_height_framework.algebraic_independence_bounding
