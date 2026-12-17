import Proofs.roth_theorem_height

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial NumberField Module Height bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace derives_final_conclusion

variable {σ ν μ F : Type}

theorem pderiv_inr_neq_zero [DecidableEq σ] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ) {l l' : ν} (h : l' ≠ l) :
    pderiv (.inr l') (rename_option_to_sum R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hm)
  cases o <;> simp_all

theorem rename_compat_rename_option_to_sum_regularity (R : ν → MvPolynomial (Option σ) ℤ) (k : μ → ν) (l : μ) :
    rename (Sum.map id k) (rename_option_to_sum (R ∘ k) l) = rename_option_to_sum R (k l) := by
  simp only [rename_option_to_sum, rename_rename, Function.comp_apply]
  rw [show (Sum.map id k ∘ fun o : Option σ => o.elim (.inr l) .inl) = fun o => o.elim (.inr (k l)) .inl from
    funext fun o => by cases o <;> rfl]

theorem aeval_pderiv_rename [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) (m : σ ⊕ μ) (l : μ) :
    aeval (x ∘ Sum.map id k) (pderiv m (rename_option_to_sum (R ∘ k) l)) =
      aeval x (pderiv (Sum.map id k m) (rename_option_to_sum R (k l))) := by
  rw [← rename_compat_rename_option_to_sum_regularity R k l, pderiv_rename (Function.injective_id.sumMap hk), aeval_rename]

theorem jacobian_matrix_diagonal [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) :
    Matrix.of (fun i j => aeval (x ∘ Sum.map id k) (pderiv (.inr j) (rename_option_to_sum (R ∘ k) i))) =
      Matrix.diagonal fun i => aeval x (pderiv (.inr (k i)) (rename_option_to_sum R (k i))) := by
  ext i j
  rw [Matrix.of_apply, aeval_pderiv_rename R hk]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij, Sum.map_inr, pderiv_inr_neq_zero R (hk.ne (Ne.symm hij)), map_zero]

theorem regularity_preserved_under_rename [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν} (hk : Function.Injective k)
    (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (h : trivial_square_zero_spec (rename_option_to_sum R) x v) :
    trivial_square_zero_spec (rename_option_to_sum (R ∘ k)) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
  obtain ⟨h0, det_bound_divisibility, boolean_component_weight, hsum⟩ := h
  have hdiag : ∀ l, aeval x (pderiv (.inr l) (rename_option_to_sum R l)) ≠ 0 := by
    have := jacobian_matrix_diagonal R Function.injective_id x
    simp only [Function.comp_id, Sum.map_id_id] at this
    rw [show (Matrix.of fun i j => aeval x (pderiv (.inr j) (rename_option_to_sum R i))) = _ from this,
      Matrix.det_diagonal] at det_bound_divisibility
    exact fun l => Finset.prod_ne_zero_iff.1 det_bound_divisibility l (Finset.mem_univ l)
  refine ⟨fun l => ?_, ?_, fun s t => boolean_component_weight s t, fun s l => ?_⟩
  · rw [← aeval_rename, rename_compat_rename_option_to_sum_regularity]
    exact h0 (k l)
  · rw [jacobian_matrix_diagonal R hk, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag (k i)
  · rw [← hsum s (k l)]
    refine Fintype.sum_of_injective (Sum.map id k) (Function.injective_id.sumMap hk) _ _ ?_ ?_
    · rintro (t | l') hl'
      · exact absurd ⟨.inl t, rfl⟩ hl'
      · have kernel_nonzero : l' ≠ k l := fun h => hl' ⟨.inr l, by rw [h]; rfl⟩
        rw [pderiv_inr_neq_zero R kernel_nonzero, map_zero, mul_zero]
    · intro m
      exact congrArg (v s (Sum.map id k m) * ·) (aeval_pderiv_rename R hk x m l)

theorem nonzero_determinant_implies_nonzero_diag [Fintype σ] [DecidableEq σ] [Field F] {ι : Type} (x : ι → F) (v : σ → ι → F) (I : σ → ι)
    (h : cauchy_determinant x v I ≠ 0) (s : σ) : x (I s) ≠ 0 := by
  intro hs
  exact h (Matrix.det_eq_zero_of_column_eq_zero s fun t => by simp [hs])

theorem regularity_lift_from_restriction [Fintype σ] [DecidableEq σ] [Field F] [NumberField F] {k : μ → ν} (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k) (c : ℝ)
    (h : bounded_height_condition_height_bound_roth_theorem (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) c) : bounded_height_condition_height_bound_roth_theorem x v c := by
  have hrange : ∀ (I : σ → σ ⊕ ν), cauchy_determinant x v I ≠ 0 → ∀ s, ∃ m, Sum.map id k m = I s := by
    intro I hI s
    have hs := nonzero_determinant_implies_nonzero_diag x v I hI s
    rcases hIs : I s with t | l
    · exact ⟨.inl t, rfl⟩
    · obtain ⟨m, rfl⟩ := hx l (hIs ▸ hs)
      exact ⟨.inr m, rfl⟩
  intro a b ha hb
  choose a' ha' using fun w => hrange (a w) (ha w)
  choose b' hb' using fun w => hrange (b w) (hb w)
  obtain rfl : a = fun w => Sum.map id k ∘ a' w := funext fun w => funext fun s => (ha' w s).symm
  obtain rfl : b = fun w => Sum.map id k ∘ b' w := funext fun w => funext fun s => (hb' w s).symm
  exact h a' b' ha hb

end derives_final_conclusion

open derives_final_conclusion in
theorem main_result_31 : derives_final_conclusion := by
  intro h_intro_vars h_intro_42 h_intro_31 n β σ ν _ _ _ _ R hσ hν hR F _ _ x v hT
  dsimp only
  set m := n + finrank ℚ F
  set J := ∑ i, logHeight₁ (x (.inl i)) with left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ J := Finset.sum_nonneg fun i _ => Real.log_nonneg (one_le_mulHeight₁ _)
  have bounded_integral_power_and_root : 0 < exponential_bound_height_bound_roth_theorem m β := by unfold exponential_bound_height_bound_roth_theorem; positivity
  have hE : 2 ^ size (scaled_depth_bound m β) ≤ error_schedule_ab m β :=
    (Nat.le_add_left _ 1).trans ((Nat.le_mul_of_pos_left _ bounded_integral_power_and_root).trans (h_intro_31 m β))
  by_cases h_generic : ∃ i, x (.inl i) = 0
  · left
    obtain ⟨i, hi⟩ := h_generic
    refine ⟨X i, X_ne_zero i, ⟨?_, ?_⟩, by simp [hi]⟩
    · rw [totalDegree_X]
      exact Nat.one_le_two_pow.trans hE
    · simp [support_X, Nat.one_le_two_pow]
  simp only [not_exists] at h_generic
  have : DecidablePred fun l : ν => x (.inr l) ≠ 0 := Classical.decPred _
  set e := (Fintype.equivFin {l : ν // x (.inr l) ≠ 0}).symm
  set k : Fin (card {l : ν // x (.inr l) ≠ 0}) → ν := fun j => (e j).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  have hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k := fun l hl => ⟨e.symm ⟨l, hl⟩, by simp [k]⟩
  have hP : valid_polynomial_system m β (R ∘ k) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
    refine ⟨Nat.add_le_add_right hσ _, (Fintype.card_subtype_le _).trans hν, fun l => hR (k l), ?_,
      regularity_preserved_under_rename R hk x v hT⟩
    rintro (i | j)
    · exact h_generic i
    · exact (e j).2
  have hN : (exponential_bound_height_bound_roth_theorem m β : ℝ) * (1 + ((2 ^ size (scaled_depth_bound m β) : ℕ) : ℝ)) ≤ error_schedule_ab m β := by
    exact_mod_cast h_intro_31 m β
  have homogeneous_scaling_identity : 0 ≤ (1 / 2 ^ β : ℝ) * J := by positivity
  by_cases h_det_norm_lower_bound : ((2 ^ size (scaled_depth_bound m β) : ℕ) : ℝ) ≤ J
  · rcases h_intro_vars F σ m β _ (R ∘ k) _ _ hP h_det_norm_lower_bound with hex | hfb
    · left
      obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := hex
      exact ⟨H, hH, ⟨hd.trans hE, hc.trans (Nat.pow_le_pow_right two_pos hE)⟩, h0⟩
    · right
      intro a b ha hb
      have h1 := regularity_lift_from_restriction x v hx _ hfb a b ha hb
      have h2 : (0 : ℝ) ≤ error_schedule_ab m β := Nat.cast_nonneg _
      have h3 : J / 2 ^ β = (1 / 2 ^ β : ℝ) * J := by ring
      change _ ≤ _ + J / 2 ^ β at h1
      linarith
  · right
    intro a b ha hb
    have h1 := regularity_lift_from_restriction x v hx _ (h_intro_42 F σ m β _ (R ∘ k) _ _ hP) a b ha hb
    change _ ≤ _ + (exponential_bound_height_bound_roth_theorem m β : ℝ) * (1 + J) at h1
    have h2 : (exponential_bound_height_bound_roth_theorem m β : ℝ) * (1 + J) ≤ exponential_bound_height_bound_roth_theorem m β * (1 + ((2 ^ size (scaled_depth_bound m β) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end bounded_height_framework.V.height_bound_roth_theorem
