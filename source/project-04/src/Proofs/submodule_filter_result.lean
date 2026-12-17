import Proofs.derivation_approximation
import Proofs.derivation_pow_subgroup

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.injective_reindex_bounded_degree
open Submodule Set
theorem existence_filtered_submodule_chain : derivation_approximation_framework.frequently_rank_product_bound := by
  intro Ω R _ _ _ _ _ κ _ _ y D teichmuller_rep_eval M x θ e N half_dim_intersection τ _ δ V m ρ hδ fg m0
  have o : 1 ∈ span_of_images Ω x := subset_span (half_dim_intersection.mem (.inl rfl))
  have period_matrix_col0 : 1 ∈ bounded_growth_witness Ω (D ·) x := by
    have : ∀ b : Option κ, ∃ i, x i = b.elim 1 y := fun b => half_dim_intersection.mem (by
      cases b
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    choose J left_kernel_of_one_minus_eps using this
    exact subset_span ⟨J, matrix_det_one_option (D ·) (x ∘ J) (left_kernel_of_one_minus_eps none) (fun a => (D a).map_one_eq_zero) fun a b => (congrArg (D a) (left_kernel_of_one_minus_eps (some b))).trans (teichmuller_rep_eval.dual a b)⟩
  obtain ⟨c, d, d0, d1, h⟩ := multidegree_induction x rfl o half_dim_intersection.top half_dim_intersection.ne δ hδ fg
  obtain ⟨l, hl⟩ : ∃ l, l = ρ * (Fintype.card κ + 1) + 3 * c * ρ := ⟨_, rfl⟩
  have b : ∀ i ≤ ρ, c * (3 * (ρ - i)) + 3 * c * i ≤ m * l - i * m * (Fintype.card κ + 1) := fun i hi => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m0
    rw [Nat.add_sub_cancel_left, hl]
    refine Nat.le_sub_of_add_le (Nat.le.intro (k := (m + 1) * t * (Fintype.card κ + 1) + m * (3 * c * (i + t))) ?_)
    ring
  refine ⟨l, fun i => (span_of_images Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ (m * l) * d ^ (3 * (ρ - i)))), hl ▸ Nat.le_add_right _ _, ?_, ?_,
    d ^ (3 * (ρ - 0)), deg_lex_monomial_order o (pm d1 _) (((Nat.le_add_right _ _).trans (b 0 (Nat.zero_le _))).trans (Nat.sub_le _ _)), pow_ne_zero _ d0, 1, one_le_I1 o _, mul_one _⟩
  · rintro i hi v fatou_component _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h (m * l) (3 * (ρ - (i + 1))) (3 * c * i) v fatou_component u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    have := mul_mem_mul (mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ (m * l))) (one_le_I1 period_matrix_col0 (i * m))) (deg_lex_monomial_order o (mul_mem_pow_subgroup (pm d1 (3 * (ρ - i))) hu) (b i hi))
    rw [mul_one, ← mul_assoc] at this
    exact this
end derivation_approximation_framework.injective_reindex_bounded_degree
