import Proofs.span_submodule_heights
import Proofs.nonarch_valuation_separation
set_option autoImplicit false

open theta_abelian_variety_heights.nonarchimedean_valuation_and_product_span in
theorem theta_abelian_variety_heights.P.valuation_determinant_bound_from_approximation (ex : theta_abelian_variety_heights.log_determinant_comparison_inequality) : theta_abelian_variety_heights.valuation_determinant_lower_bound := by
  intro ι Z _ y S p v r k a t g z z' P P' ϖ I a_anticommutes_with_b residual_vector hS d d' sp hP h0 h1 cl fr
  have nonarchimedean_valuation_sum_bound := a_anticommutes_with_b.2.1
  obtain ⟨θ, x_max, ξ, h_commutator_defect, h⟩ := commutator_defect_with_ab nonarchimedean_valuation_sum_bound (fin_succ_is_type_fn t y) P P' hP (product_span_nonvanishing residual_vector t) (Sum.elim z z') h0 h1
  have q := fun i => h (.inl i) _ _ rfl rfl
  have q' := fun i => h (.inr i) _ _ rfl rfl
  simp only [Sum.elim_inl, Sum.elim_inr] at q q'
  have u : ∀ i, z i ∈ S ∧ (θ ^ a) (z i) ≠ 0 := fun i => ⟨(hS i).1, pow_ne_zero a (q i).1⟩
  have u' : ∀ i, z' i ∈ S ∧ (θ ^ a) (z' i) ≠ 0 := fun i => ⟨(hS i).2, pow_ne_zero a (q' i).1⟩
  obtain ⟨M, T, inj, e⟩ := schwarz_baker_type_matrix_factorization residual_vector u d sp (finite_set_power_finite x_max a) (finite_set_power_finite h_commutator_defect a)
  have w : ∀ x, v ((ξ ^ a) x / (θ ^ a) x) = v (ξ x / θ x) ^ a := fun x => by
    rw [Pi.pow_apply, Pi.pow_apply, ← div_pow, map_pow]
  have p0 := v.pos h0
  have index_three := pow_pos p0 a
  have lo : ∀ i, v ϖ ^ a ≤ v ((ξ ^ a) (z i) / (θ ^ a) (z i)) := fun i => by
    rw [w]
    exact pow_le_pow_left₀ p0.le (q i).2.1 a
  have f := ex v r (theta_abelian_variety_heights.rank_in_subset k y S) _ _ M T _ _ ((v ϖ ^ a) ^ (r - I.card)) ((v ϖ ^ a) ^ theta_abelian_variety_heights.rank_in_subset k y S) d d' inj
    (fun i => v.pos_iff.1 (index_three.trans_le (lo i))) (e z u) (e z' u') (pow_pos index_three _) fun J left_kernel_of_one_minus_eps =>
      ⟨prod_card_bound index_three.le (pow_le_one₀ p0.le h1.le) lo (fun i m => by
        have theta_nonvanishing_bound := mul_pos (primrec2_double_plus_one (v := v) (fr i m).1) (primrec2_double_plus_one (v := v) (fr i m).2.1)
        rw [w]
        exact one_le_pow₀ ((q i).2.2.2 theta_nonvanishing_bound (tail_span theta_nonvanishing_bound (fr i m).2.2))) J, by
        rw [← left_kernel_of_one_minus_eps, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => by
          rw [w]
          exact pow_le_pow_left₀ (v.nonneg _) ((q' i).2.2.1 (cl i)) a⟩
  have c : I.card ≤ r := I.card_le_univ.trans_eq (Fintype.card_fin r)
  rw [theta_abelian_variety_heights.wt, if_pos nonarchimedean_valuation_sum_bound, Real.log_one] at f
  simp only [Real.log_pow, Nat.cast_sub c] at f
  linarith
