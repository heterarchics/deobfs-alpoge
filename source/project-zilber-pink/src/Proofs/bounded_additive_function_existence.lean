module

public import Proofs.integral_bound_properties

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weighted_sum_splitting.mirror_pair_structure
open main_implication_framework cone_color_count

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  [Inhabited P] (D : mirror_pair_structure P Z Ω)

private theorem push_preserves_nonzero_weight_system_pairing {V V' : Type} {X : V → Type} (h : V → V') {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) : entropy_decomposition_determinant.push h T ≠ 0 := fun e =>
  hT (funext fun t => by simpa [entropy_decomposition_determinant.push] using congrFun e fun _ => t)

theorem order_dual_separating_function : ∃ ψ : indexed_function ℚ (P ⊕ Z) → ℝ, multiplicative_submultiplicative ψ ∧
    (∀ W : indexed_function ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : valuation_data_entropy_decomposition_determinant_3 P, x.T ≠ 0 →
      Real.exp (D.F.val x / D.G) ≤ ψ (mk_indexed_function (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : indexed_function ℚ (P ⊕ Z), sign_type_approximation_property D.O S.f T.f → ψ S ≤ ψ T := by
  obtain ⟨ψ, hψ, hR⟩ := (order_dual_integral_bound (D := D)).closure_transfer_across_spans (nu_of_one_eq_one (D := D))
    ({r | ∃ W : indexed_function ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)} ∪
      {r | ∃ x : valuation_data_entropy_decomposition_determinant_3 P, x.T ≠ 0 ∧
        r = (D.φ (push x.y x.T), 1, 1, mk_indexed_function (push (Sum.inl ∘ x.y) x.T))} ∪
      {r | ∃ S T : indexed_function ℚ (P ⊕ Z), sign_type_approximation_property D.O S.f T.f ∧ r = (1, S, 1, T)}) (by
    rintro _ ((⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨S, T, hST, rfl⟩) U <;> dsimp only <;>
      rw [one_mul]
    · exact nu_scaled_bound (by rw [mirror_pair_structure.u, if_neg hW]; exact Real.exp_pos _) fun r h =>
        (h.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun _ x => ((), x)) fun _ => (one_mul _).symm)).integral_map_bound W.f
    · rw [← le_inv_mul_iff₀ (D.phi_positive _)]
      exact nu_scaled_bound (inv_pos.2 (D.phi_positive _)) fun r h =>
        (integral_bound_exists_valuation_approximation_2.integral_injective_bound (push_preserves_nonzero_weight_system_pairing x.y hx) (h.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub'
          (fun w a => (a.1 (Sum.elim id (fun _ => default) w), a.2)) fun _ => rfl))).lift_zmod_equidistribution_approximation
            (approximation_data_structure_inner_product_convergence.sub' (fun _ z => z.2) fun _ => one_mul _)
    · exact nu_scaled_bound one_pos fun r h => by rw [one_mul]; exact h.integral_domination_bound hST)
  exact ⟨ψ, hψ, fun W hW => by simpa [hψ.one] using hR _ (Or.inl (Or.inl ⟨W, hW, rfl⟩)),
    fun x hx => by
      simpa [hψ.one, mirror_pair_structure.φ, D.F.push _ _ _ hx] using hR _ (Or.inl (Or.inr ⟨x, hx, rfl⟩)),
    fun S T h => by simpa using hR _ (Or.inr ⟨S, T, h, rfl⟩)⟩

theorem exists_extension_bounded_by : ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), G.cell_lifting_data D.O ∧ G.preimage_2 Sum.inl = D.F ∧
    ∀ x, G.val x ≤ step_mean D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hF, infimum_related_value⟩ := D.order_dual_separating_function
  obtain ⟨F, h_f⟩ := valuation_class_entropy_decomposition_determinant_3.log_construction_from_potential hψ
  have up : ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), D.G * F.val x ≤ step_mean D.F D.w D.σ x := by
    rintro ⟨V, X, T, y⟩
    by_cases hT : T = 0
    · subst hT
      exact (mul_eq_zero_of_right _ (F.zero (X := X) y)).trans_le (weighted_entropy_sum_nonneg_weighted_entropy_extension _ _ D.nonneg _)
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_preserves_nonzero_weight_system_pairing y hT)
    have h2 := hu (mk_indexed_function (push y T)) (push_preserves_nonzero_weight_system_pairing y hT)
    rw [mirror_pair_structure.u, if_neg (push_preserves_nonzero_weight_system_pairing y hT)] at h2
    rw [h_f, ← push_invariance_of]
    exact (le_div_iff₀' D.denominator_positive_valuation_approximation_2).1
      ((Real.log_le_iff_le_exp (one_pos.trans_le (hψ.lam_ge_1 _ t ht))).2 h2)
  refine ⟨F.scaling D.G D.denominator_positive_valuation_approximation_2.le, fun {V} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, ?_, up⟩
  · refine mul_le_mul_of_nonneg_left ?_ D.denominator_positive_valuation_approximation_2.le
    cases isEmpty_or_nonempty V
    · rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main S y fun u => isEmptyElim u, F.main_conclusion_from_eleven_hypotheses_integral_section_main T y fun u => isEmptyElim u]
    rw [h_f, h_f]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_preserves_nonzero_weight_system_pairing y hS)
    exact Real.log_le_log (one_pos.trans_le (hψ.lam_ge_1 _ t ht)) (infimum_related_value _ _ (h.push y))
  have ext : ∀ A B : valuation_class_entropy_decomposition_determinant_3 P, A.val = B.val → A = B := by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  refine ext _ _ (funext fun x => le_antisymm ((up _).trans_eq (D.integral_identity_equals_valuation x)) ?_)
  rcases x with ⟨V, X, T, y⟩
  by_cases hT : T = 0
  · subst hT
    exact (D.F.zero (X := X) y).trans_le (mul_nonneg D.denominator_positive_valuation_approximation_2.le (F.s_nonneg _))
  have pow_mem_2 := hF (approx_of_leq_R T y) hT
  show _ ≤ D.G * F.val (approx_of_leq_R T (Sum.inl ∘ y))
  rw [h_f, ← div_le_iff₀' D.denominator_positive_valuation_approximation_2, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le pow_mem_2)]
  exact pow_mem_2

end entropy_decomposition_determinant.weighted_sum_splitting.mirror_pair_structure
