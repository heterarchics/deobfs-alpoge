import Proofs.derivation_approximation
import Proofs.derivation_pow_subgroup

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.injective_reindex_bounded_degree
open Submodule Set
theorem subgroup_closure_from_finite_rank : derivation_approximation_framework.derivation_submodule_filter_derivation_approximation_framework := by
  intro Ω R _ _ _ _ _ κ _ _ y D G_composition M x θ e N ex_mem_degree_sum τ _ δ V m ρ hδ fg m0
  have o : 1 ∈ card_product_bound_T Ω x := subset_span (ex_mem_degree_sum.mem (.inl rfl))
  have period_matrix_col0 : 1 ∈ derivative_span_submodule_derivation_approximation_framework Ω (D ·) x := by
    have : ∀ b : Option κ, ∃ i, x i = b.elim 1 y := fun b => ex_mem_degree_sum.mem (by
      cases b
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    choose J left_kernel_of_one_minus_eps using this
    exact subset_span ⟨J, matrix_det_one_option (D ·) (x ∘ J) (left_kernel_of_one_minus_eps none) (fun a => (D a).map_one_eq_zero) fun a b => (congrArg (D a) (left_kernel_of_one_minus_eps (some b))).trans (G_composition.dual a b)⟩
  obtain ⟨c, d, d0, d1, h⟩ := construct_submodule_family x rfl o ex_mem_degree_sum.top ex_mem_degree_sum.ne δ hδ fg
  obtain ⟨l, hl⟩ : ∃ l, l = ρ * (Fintype.card κ + 1) + 3 * c * ρ := ⟨_, rfl⟩
  have b : ∀ i ≤ ρ, c * (3 * (ρ - i)) + 3 * c * i ≤ m * l - i * m * (Fintype.card κ + 1) := fun i hi => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m0
    rw [Nat.add_sub_cancel_left, hl]
    refine Nat.le_sub_of_add_le (Nat.le.intro (k := (m + 1) * t * (Fintype.card κ + 1) + m * (3 * c * (i + t))) ?_)
    ring
  refine ⟨l, fun i => (card_product_bound_T Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ (m * l) * d ^ (3 * (ρ - i)))), hl ▸ Nat.le_add_right _ _, ?_, ?_,
    d ^ (3 * (ρ - 0)), equiv_fin_to_finsupp o (pm d1 _) (((Nat.le_add_right _ _).trans (b 0 (Nat.zero_le _))).trans (Nat.sub_le _ _)), pow_ne_zero _ d0, 1, one_le_I1 o _, mul_one _⟩
  · rintro i hi v ratio_le_sum_cross _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h (m * l) (3 * (ρ - (i + 1))) (3 * c * i) v ratio_le_sum_cross u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    have := mul_mem_mul (mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ (m * l))) (one_le_I1 period_matrix_col0 (i * m))) (equiv_fin_to_finsupp o (mul_mem_pow_subgroup (pm d1 (3 * (ρ - i))) hu) (b i hi))
    rw [mul_one, ← mul_assoc] at this
    exact this
end derivation_approximation_framework.injective_reindex_bounded_degree
