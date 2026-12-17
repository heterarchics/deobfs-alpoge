import Proofs.derivation_height_bundle
import Proofs.derivation_monotonicity_valuations
import Proofs.valuation_height_properties

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open diophantine_approximation_height_bounds NumberField MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2
open Fintype (card)

namespace auxiliary_system_monotonicity

theorem monotone_in_parameters_auxiliary_system_monotonicity {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g g₁ e e₁ : ℕ} {Λ Λ₁ : ℝ}
    (hg : g ≤ g₁) (he : e₁ ≤ e) (hΛ : Λ₁ ≤ Λ) (h : auxiliary_system_exists_height_conjecture_bundle g₁ e₁ Λ₁ x) : auxiliary_system_exists_height_conjecture_bundle g e Λ x := by
  obtain ⟨s, hs, u, htan, h_deformation, heq, hinf, hfin⟩ := h
  refine ⟨s, hs.trans he, u, fun a p hp => htan a p (lifted_derivative_evaluation.poly_degree_monotone_algebraic_independence_bounding hg hp), fun n hn T => ?_, heq,
    fun v a l => (hinf v a l).trans (Real.exp_le_exp.2 hΛ), hfin⟩
  rcases h_deformation n (hn.trans hg) T with h | h
  · exact Or.inl (lifted_derivative_evaluation.eval_vanishes_monotone he h)
  · exact Or.inr h

theorem single_element_implies_auxiliary_system_exists {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g e : ℕ} (Λ : ℝ)
    (hx : ∀ l, bounded_algebraic_dependence e fun _ : Fin 1 => x l) : auxiliary_system_exists_height_conjecture_bundle g e Λ x := by
  refine ⟨0, Nat.zero_le _, fun a => a.elim0, fun a => a.elim0, fun n _ T => ?_, fun _ _ _ _ a => a.elim0,
    fun _ a => a.elim0, fun _ => ⟨fun a => a.elim0, fun a => a.elim0,
      fun _ _ _ => ⟨0, by simp, fun _ => by simp, fun a => a.elim0⟩⟩⟩
  rcases n with _ | n
  · exact Or.inr (linearIndependent_empty_type)
  · left
    obtain ⟨H, h0, hb, he⟩ := hx (T 0)
    have hf : Function.Injective fun _ : Fin 1 => (0 : Fin (n + 1)) := fun a b _ => Subsingleton.elim a b
    refine ⟨rename (fun _ : Fin 1 => (0 : Fin (n + 1))) H,
      fun h => h0 (rename_injective _ hf (h.trans (map_zero _).symm)),
      (bounded_poly_closure_properties_holds (Fin 1) (Fin (n + 1)) e 0 H 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
    rw [aeval_rename]
    exact he

end auxiliary_system_monotonicity

open auxiliary_system_monotonicity in
theorem opaque_result : lift_preserves_property_f_height_conjecture_bundle := by
  intro base exists_orthogonal_nilpotent_element G H G' _ hGH hL adjoin deep low g ι F _ _ _ x hι hF hx0
  have hH := hL.1
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = ∑ l, ht (x l) := ⟨_, rfl⟩
  rw [← left_kernel_of_one_minus_eps]
  have j_squared_eq_neg_one : 0 ≤ J := left_kernel_of_one_minus_eps ▸ Finset.sum_nonneg fun l _ => valuation_height_bounds_3.ht_nonneg_height_degree_bounds_3 (x l)
  have hxJ : ∀ l, ht (x l) ≤ J := fun l =>
    left_kernel_of_one_minus_eps ▸ Finset.single_le_sum (fun l _ => valuation_height_bounds_3.ht_nonneg_height_degree_bounds_3 (x l)) (Finset.mem_univ l)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = 2 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have h_g_le_g0 : g ≤ g₀ := by rw [hg₀]; nlinarith
  have h1 : g + 1 ≤ H^[1] g := Nat.succ_le_of_lt (hH.lower_tail_sup g)
  have h2 : 2 ≤ H^[1] g := (Nat.le_add_left 2 g).trans (hH.grows_at_least_b_plus_two g)
  have h_g0_iter3 : g₀ ≤ H^[3] g := by
    rw [hg₀]
    exact hH.entropy_subadditive (i := 2) (hH.up h2 (by norm_num)) (hH.two_pow_q_le_C (i := 1) h1 h2)
  have hb : H (H g₀) ≤ G' g := hL.le (hH.iterate_bound_apply_g (hH.iterate_bound_apply_g h_g0_iter3)) (by norm_num)
  by_cases h_j_bound_5 : J < H g₀
  · refine monotone_in_parameters_auxiliary_system_monotonicity le_rfl hb le_rfl (single_element_implies_auxiliary_system_exists _ fun l => ?_)
    exact (low (H g₀) F (x l)).1 (hF.trans (h_g_le_g0.trans (hH.lower_tail_sup _).le)) ((hxJ l).trans h_j_bound_5.le)
  · have h_det_norm_lower_bound : (H g₀ : ℝ) ≤ J := not_lt.1 h_j_bound_5
    have h_one_le_j : (1 : ℝ) ≤ J := (Nat.one_le_cast.2 (Nat.one_le_of_lt (hH.lower_tail_sup g₀))).trans h_det_norm_lower_bound
    have h_extra_hypothesis_7 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hF
    have h_two_g_le_g0 : (2 * g : ℝ) ≤ g₀ := by rw [hg₀]; push_cast; nlinarith
    obtain ⟨X₀, h_x_nonneg⟩ := base
    have hcard : card (ι × Fin (finrank ℚ F + 1)) ≤ g₀ := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul hι (Nat.add_le_add_right hF 1)).trans (by rw [hg₀]; nlinarith)
    have h_approx_bound_16 : ∀ t : ι × Fin (finrank ℚ F + 1), ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ g₀ * J := fun t =>
      calc ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ finrank ℚ F * (ht (x t.1) + 1) := exists_orthogonal_nilpotent_element F (x t.1) t.2
        _ ≤ g * (J + J) := mul_le_mul h_extra_hypothesis_7 (add_le_add (hxJ _) h_one_le_j)
          (by linarith [valuation_height_bounds_3.ht_nonneg_height_degree_bounds_3 (x t.1)]) (by positivity)
        _ = (2 * g) * J := by ring
        _ ≤ g₀ * J := mul_le_mul_of_nonneg_right h_two_g_le_g0 j_squared_eq_neg_one
    obtain ⟨X', ε, g₁, ⟨a, ha, -⟩, hg₁, h_remainder_9, h_intro_hypothesis_2⟩ :=
      adjoin X₀ g₀ J (ι × Fin (finrank ℚ F + 1)) (fun t => (minpoly ℚ (x t.1)).coeff t.2) hcard h_approx_bound_16
        (h_x_nonneg H g₀ J h_det_norm_lower_bound)
    have h_g_leq : g ≤ g₁ := h_g_le_g0.trans hg₁
    have hD := deep X' g₁ J ι F x (fun l k => a (l, k)) h_intro_hypothesis_2 (hι.trans h_g_leq) (hF.trans h_g_leq) hx0
      fun l k => ha (l, k)
    refine monotone_in_parameters_auxiliary_system_monotonicity h_g_leq ((hGH g₁).trans ((hH.1 h_remainder_9).trans hb)) ?_ hD
    exact div_le_div_of_nonneg_left j_squared_eq_neg_one (by positivity) (by exact_mod_cast Nat.add_le_add_right h_g_leq 1)

end bounded_height_framework.height_conjecture_bundle
