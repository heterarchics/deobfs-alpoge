module
public import Proofs.power_basis_height_bound

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

open NumberField Module

namespace norm_structure_quotient_norm_decomposition

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private lemma norm_zero_at_zero (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma norm_neg_eq_pos (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) (s : E) :
    N.toFun w (-s) = N.toFun w s := by
  rw [← neg_one_smul K s, N.smul, InfinitePlace.coe_apply, AbsoluteValue.map_neg,
    AbsoluteValue.map_one, one_mul]

private lemma norm_nonneg_norm_axioms_number_field_3 (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, norm_zero_at_zero, norm_neg_eq_pos] at h
  linarith

private lemma norm_sum_triangle_inequality_norm_axioms_number_field (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) {α : Type*}
    (t : Finset α) (f : α → E) : N.toFun w (∑ i ∈ t, f i) ≤ ∑ i ∈ t, N.toFun w (f i) :=
  Finset.le_sum_of_subadditive (N.toFun w) (N.norm_zero_at_zero w).le (N.add_le w) t f

end norm_structure_quotient_norm_decomposition

theorem norm_coefficient_bound_from_basis : coefficient_bound_from_basis := by
  intro K _ _ E _ _ N ι _ b N' b' h_poly_witness lam δ C' C'' hN' hb' h_norm_pos_2 is_homogeneous_2 hC' hC'' h_matrix_identity_2 hδ hsize
    w s
  have hq : (Submodule.span K {b none}).mkQ s = ∑ a, b.repr s (some a) • b' a := by
    conv_lhs => rw [← b.sum_repr s]
    rw [map_sum, Fintype.sum_option, map_smul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _), smul_zero,
      zero_add]
    simp only [map_smul, hb']
  have hypothesis_name : ∀ a, w (b.repr s (some a)) ≤ C' * N.toFun w s / h_poly_witness a := by
    intro a
    have h := b'.repr_sum_self (fun a => b.repr s (some a))
    rw [← hq] at h
    rw [← congrFun h a]
    exact (h_matrix_identity_2 a w _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hN' w s) hC') (h_norm_pos_2 a).le)
  refine ⟨?_, hypothesis_name⟩
  have hc : b.repr s none • b none = s - ∑ a, b.repr s (some a) • b (some a) := by
    rw [eq_sub_iff_add_eq, ← Fintype.sum_option (fun o => b.repr s o • b o), b.sum_repr]
  have log_height_bound : ∀ a, N.toFun w (b.repr s (some a) • b (some a)) ≤ C' * C'' * N.toFun w s := by
    intro a
    rw [N.smul]
    calc w (b.repr s (some a)) * N.toFun w (b (some a))
        ≤ C' * N.toFun w s / h_poly_witness a * (C'' * h_poly_witness a) :=
          mul_le_mul (hypothesis_name a) (hsize a w) (N.norm_nonneg_norm_axioms_number_field_3 w _)
            (div_nonneg (mul_nonneg hC' (N.norm_nonneg_norm_axioms_number_field_3 w s)) (h_norm_pos_2 a).le)
      _ = C' * C'' * N.toFun w s := by field_simp [(h_norm_pos_2 a).ne']
  have v_le_bound_expr : w (b.repr s none) * N.toFun w (b none) ≤
      (1 + Fintype.card ι * C' * C'') * N.toFun w s := by
    rw [← N.smul, hc, sub_eq_add_neg]
    calc N.toFun w (s + -∑ a, b.repr s (some a) • b (some a))
        ≤ N.toFun w s + ∑ a, N.toFun w (b.repr s (some a) • b (some a)) := by
          refine (N.add_le w _ _).trans ?_
          gcongr
          rw [N.norm_neg_eq_pos]
          exact N.norm_sum_triangle_inequality_norm_axioms_number_field w _ _
      _ ≤ N.toFun w s + ∑ _a : ι, C' * C'' * N.toFun w s := by
          gcongr with a
          exact log_height_bound a
      _ = (1 + Fintype.card ι * C' * C'') * N.toFun w s := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have corollary_Q := N.norm_nonneg_norm_axioms_number_field_3 w (b none)
  have h_delta_4 : 0 < δ := by
    by_contra h
    have : δ * N.toFun w (b none) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) corollary_Q
    linarith [hδ w]
  rw [le_div_iff₀ is_homogeneous_2]
  calc w (b.repr s none) * lam ≤ w (b.repr s none) * (δ * N.toFun w (b none)) :=
        mul_le_mul_of_nonneg_left (hδ w) (by positivity)
    _ = δ * (w (b.repr s none) * N.toFun w (b none)) := by ring
    _ ≤ δ * ((1 + Fintype.card ι * C' * C'') * N.toFun w s) :=
        mul_le_mul_of_nonneg_left v_le_bound_expr h_delta_4.le
    _ = δ * (1 + Fintype.card ι * C' * C'') * N.toFun w s := by ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
