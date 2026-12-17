import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

inductive submodule_growth_relation (L Ω : Type) {K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    [AddCommGroup W] [Module K W] (B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) (G : Finset W) (D : lattice_integral_closure K) :
    Submodule K W → lattice_integral_closure K → ℝ → Prop
  | bot : submodule_growth_relation L Ω B G D ⊥ 0 0
  | step {A : Submodule K W} {c : lattice_integral_closure K} {r : ℝ} {w : W} {M : lattice_integral_closure K} : submodule_growth_relation L Ω B G D A c r →
      matrix_reduction_step L Ω G A w M → submodule_growth_relation L Ω B G D (A ⊔ K ∙ w) (c + (M - D)) (r + B (M - D) (M - D))

theorem finrank_adjoin_singleton {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {P : Submodule K W} {w : W} (h : w ∉ P) : finrank K ↥(P ⊔ K ∙ w) = finrank K P + 1 := by
  have h0 : w ≠ 0 := fun e => h (e ▸ P.zero_mem)
  have hd : P ⊓ K ∙ w = ⊥ := by
    rw [eq_bot_iff]
    intro v frame_derivative_formula
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp frame_derivative_formula.2
    by_cases ha : a = 0
    · simp [ha]
    have := P.smul_mem a⁻¹ frame_derivative_formula.1
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    exact absurd this h
  have := Submodule.finrank_sup_add_finrank_inf_eq P (K ∙ w)
  rw [hd, finrank_span_singleton h0] at this
  simp at this
  omega

theorem opaque_implication_chain_four : unique_extension_to_complement_data_implication := by
  intro sl_condition h_intro_var_22 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D h_deformation
  have := hx.closed
  have hex : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∃ c r, submodule_growth_relation L Ω B G D A c r := by
    intro n
    induction n with
    | zero =>
      intro A hA
      rw [Submodule.finrank_eq_zero] at hA
      subst hA
      exact ⟨0, 0, .bot⟩
    | succ n ih =>
      intro A hA
      have kernel_nonzero : A ≠ ⊥ := by rintro rfl; simp at hA
      obtain ⟨w, h_w_ne_zero, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
      obtain ⟨f, hfw, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K W)) (v := w)
        (by simpa using hw0)
      have w_not_in_ker : w ∉ A ⊓ LinearMap.ker f := fun h => hfw (LinearMap.mem_ker.mp h.2)
      have hsup : A ⊓ LinearMap.ker f ⊔ K ∙ w = A := by
        apply le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_w_ne_zero))
        intro v frame_derivative_formula
        refine Submodule.mem_sup.mpr ⟨v - (f v / f w) • w, ⟨A.sub_mem frame_derivative_formula (A.smul_mem _ h_w_ne_zero), ?_⟩,
          (f v / f w) • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), sub_add_cancel _ _⟩
        show f (v - (f v / f w) • w) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw, sub_self]
      have hr := finrank_adjoin_singleton w_not_in_ker
      rw [hsup, hA] at hr
      obtain ⟨c, r, frame_derivative_formula⟩ := ih (A ⊓ LinearMap.ker f) (by omega)
      obtain ⟨M, hM⟩ := (sl_condition L Ω K t x ht hx W G (A ⊓ LinearMap.ker f) w).1 h_deformation w_not_in_ker
      exact ⟨_, _, hsup ▸ frame_derivative_formula.step hM⟩
  have hinv : ∀ {A c r}, submodule_growth_relation L Ω B G D A c r → (A = ⊥ ∧ c = 0 ∧ r = 0) ∨ ∃ A₀ c₀ r₀ w M,
      submodule_growth_relation L Ω B G D A₀ c₀ r₀ ∧ matrix_reduction_step L Ω G A₀ w M ∧ A = A₀ ⊔ K ∙ w ∧ c = c₀ + (M - D) ∧
        r = r₀ + B (M - D) (M - D) := by
    intro A c r h
    cases h with
    | bot => exact Or.inl ⟨rfl, rfl, rfl⟩
    | step frame_derivative_formula hs => exact Or.inr ⟨_, _, _, _, _, frame_derivative_formula, hs, rfl, rfl, rfl⟩
  have hnb : ∀ (A₀ : Submodule K W) w M, matrix_reduction_step L Ω G A₀ w M → A₀ ⊔ K ∙ w ≠ ⊥ := fun A₀ w M s h => by
    have : w ∈ (⊥ : Submodule K W) := by
      rw [← h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    exact s.1 ((Submodule.mem_bot K).mp this ▸ A₀.zero_mem)
  have huniq : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∀ c r c' r', submodule_growth_relation L Ω B G D A c r →
      submodule_growth_relation L Ω B G D A c' r' → linear_constraints L Ω c c' ∧ r = r' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hn c r c' r' h h'
    rcases hinv h with ⟨rfl, rfl, rfl⟩ | ⟨A₁, c₁, r₁, w₁, M₁, v₁, s₁, rfl, rfl, rfl⟩ <;>
      rcases hinv h' with ⟨hA2, rfl, rfl⟩ | ⟨A₂, c₂, r₂, w₂, M₂, v₂, s₂, heq, rfl, rfl⟩
    · exact ⟨linear_constraints.rfl, rfl⟩
    · exact absurd heq.symm (hnb _ _ _ s₂)
    · exact absurd hA2 (hnb _ _ _ s₁)
    have hr1 := finrank_adjoin_singleton s₁.1
    have norm_inv_two_real_le_one := finrank_adjoin_singleton s₂.1
    rw [← heq] at norm_inv_two_real_le_one
    by_cases hA : A₁ = A₂
    · subst hA
      obtain ⟨l, e⟩ := ih _ (by omega) A₁ rfl c₁ r₁ c₂ r₂ v₁ v₂
      have hM := (sl_condition L Ω K t x ht hx W G A₁ w₁).2 M₁ w₂ M₂ s₁ s₂ heq
      refine ⟨l.add (hM.sub_2 linear_constraints.rfl), ?_⟩
      rw [e, linear_constraints.both hB (hM.sub_2 linear_constraints.rfl) (hM.sub_2 linear_constraints.rfl)]
    have padic_val_bound : A₁ ≤ A₁ ⊔ K ∙ w₁ := le_sup_left
    have h_card_sum_2 : A₂ ≤ A₁ ⊔ K ∙ w₁ := heq ▸ le_sup_left
    have squared_norm_bound_2 : ¬ A₁ ≤ A₂ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega))
    have not_le_dim : ¬ A₂ ≤ A₁ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
    obtain ⟨u₁, witness_exists_5, h_not_le_witness⟩ := SetLike.not_le_iff_exists.mp squared_norm_bound_2
    obtain ⟨sum_problem_instance_parameters, h_not_le_exists, h_not_le_witness_2⟩ := SetLike.not_le_iff_exists.mp not_le_dim
    have sup_eq_finrank : A₁ ⊔ K ∙ sum_problem_instance_parameters = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le padic_val_bound ((Submodule.span_singleton_le_iff_mem _ _).mpr (h_card_sum_2 h_not_le_exists)))
      (by rw [finrank_adjoin_singleton h_not_le_witness_2]; omega)
    have sup_eq_finrank_2 : A₂ ⊔ K ∙ u₁ = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le h_card_sum_2 ((Submodule.span_singleton_le_iff_mem _ _).mpr (padic_val_bound witness_exists_5)))
      (by rw [finrank_adjoin_singleton h_not_le_witness]; omega)
    have sup_eq_2 : A₁ ⊔ A₂ = A₁ ⊔ K ∙ w₁ := le_antisymm (sup_le padic_val_bound h_card_sum_2)
      (sup_eq_finrank ▸ sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h_not_le_exists) _)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
    rw [sup_eq_2] at hdim
    have h_not_in_inf : u₁ ∉ A₁ ⊓ A₂ := fun h => h_not_le_witness h.2
    have h_not_in_meet : sum_problem_instance_parameters ∉ A₁ ⊓ A₂ := fun h => h_not_le_witness_2 h.1
    have spectrum_map_comp : A₁ ⊓ A₂ ⊔ K ∙ u₁ = A₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr witness_exists_5))
      (by rw [finrank_adjoin_singleton h_not_in_inf]; omega)
    have implication_chain_2 : A₁ ⊓ A₂ ⊔ K ∙ sum_problem_instance_parameters = A₂ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr h_not_le_exists))
      (by rw [finrank_adjoin_singleton h_not_in_meet]; omega)
    obtain ⟨c₀, r₀, v₀⟩ := hex _ (A₁ ⊓ A₂) rfl
    obtain ⟨N₁, t₁⟩ := (sl_condition L Ω K t x ht hx W G (A₁ ⊓ A₂) u₁).1 h_deformation h_not_in_inf
    obtain ⟨N₂, t₂⟩ := (sl_condition L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ u₁) sum_problem_instance_parameters).1 h_deformation (by rw [spectrum_map_comp]; exact h_not_le_witness_2)
    obtain ⟨N₃, t₃⟩ := (sl_condition L Ω K t x ht hx W G (A₁ ⊓ A₂) sum_problem_instance_parameters).1 h_deformation h_not_in_meet
    obtain ⟨N₄, t₄⟩ := (sl_condition L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ sum_problem_instance_parameters) u₁).1 h_deformation (by rw [implication_chain_2]; exact h_not_le_witness)
    obtain ⟨hS, hBe⟩ := h_intro_var_22 L Ω K t x ht hx B hB W G (A₁ ⊓ A₂) u₁ sum_problem_instance_parameters N₁ N₂ N₃ N₄ t₁ t₂ t₃ t₄
    have period_matrix_col0 := v₀.step t₁
    rw [spectrum_map_comp] at period_matrix_col0
    have between_points_inequality := v₀.step t₃
    rw [implication_chain_2] at between_points_inequality
    obtain ⟨l1, e1⟩ := ih _ (by omega) A₁ rfl _ _ _ _ v₁ period_matrix_col0
    obtain ⟨q_times_H1_times_exp_le_H1_pi, e2⟩ := ih _ (by omega) A₂ rfl _ _ _ _ v₂ between_points_inequality
    rw [spectrum_map_comp] at t₂
    rw [implication_chain_2] at t₄
    have m1 := (sl_condition L Ω K t x ht hx W G A₁ w₁).2 M₁ sum_problem_instance_parameters N₂ s₁ t₂ sup_eq_finrank.symm
    have double_poly_map := (sl_condition L Ω K t x ht hx W G A₂ w₂).2 M₂ u₁ N₄ s₂ t₄ (by rw [← heq, sup_eq_finrank_2])
    have L1 : linear_constraints L Ω (c₁ + (M₁ - D)) (c₀ + (N₁ - D) + (N₂ - D)) := l1.add (m1.sub_2 linear_constraints.rfl)
    have L2 : linear_constraints L Ω (c₂ + (M₂ - D)) (c₀ + (N₃ - D) + (N₄ - D)) := q_times_H1_times_exp_le_H1_pi.add (double_poly_map.sub_2 linear_constraints.rfl)
    have pade_approximation_main : linear_constraints L Ω (c₀ + (N₁ + N₂ - (D + D))) (c₀ + (N₃ + N₄ - (D + D))) := linear_constraints.rfl.add (hS.valuation_eventually_max.sub_2 linear_constraints.rfl)
    rw [show c₀ + (N₁ + N₂ - (D + D)) = c₀ + (N₁ - D) + (N₂ - D) by abel,
      show c₀ + (N₃ + N₄ - (D + D)) = c₀ + (N₃ - D) + (N₄ - D) by abel] at pade_approximation_main
    refine ⟨L1.trans (pade_approximation_main.trans L2.symm), ?_⟩
    have exponential_size_bound : B (M₁ - D) (M₁ - D) = B (N₂ - D) (N₂ - D) := linear_constraints.both hB (m1.sub_2 linear_constraints.rfl) (m1.sub_2 linear_constraints.rfl)
    have product_le_exponential : B (M₂ - D) (M₂ - D) = B (N₄ - D) (N₄ - D) := linear_constraints.both hB (double_poly_map.sub_2 linear_constraints.rfl) (double_poly_map.sub_2 linear_constraints.rfl)
    have hX : B (N₁ + N₂) D = B (N₃ + N₄) D := linear_constraints.both hB hS.valuation_eventually_max linear_constraints.rfl
    rw [e1, e2, exponential_size_bound, product_le_exponential]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hX ⊢
    rw [hB.symm D N₁, hB.symm D N₂, hB.symm D N₃, hB.symm D N₄]
    linarith
  choose cc rr h_basis_ext using fun A : Submodule K W => hex _ A rfl
  refine ⟨cc, rr, ⟨h_deformation, ?_, ?_⟩⟩
  · rcases hinv (h_basis_ext ⊥) with ⟨-, h1, h2⟩ | ⟨A₀, _, _, w, M, _, s, heq, -, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd heq.symm (hnb _ _ _ s)
  · intro A w M hs
    obtain ⟨l, e⟩ := huniq _ _ rfl _ _ _ _ (h_basis_ext (A ⊔ K ∙ w)) ((h_basis_ext A).step hs)
    refine ⟨?_, by rw [e]; ring⟩
    have := l.sub_2 (linear_constraints.rfl : linear_constraints L Ω (cc A) (cc A))
    rwa [add_sub_cancel_left] at this

end bounded_height_framework.scheme_height_bounds.integral_element_structure
