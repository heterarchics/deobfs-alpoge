import Proofs.transcendence_bounded_freeness
import Proofs.truncated_algebraic_closure
set_option autoImplicit false

namespace transcendence_bounded_freeness.transcendental_valuation_approximation_2
open Polynomial IntermediateField reduction_valuation_roth
noncomputable section

theorem approximation_statement_proved : approximation_statement_transcendence_bounded_freeness := fun k L _ _ _ _ _ n D y c g A l s e_two_arg_function reg O o comap_uniformizer_surjectivity => by_contra fun bad_place_set => by
  have top : ∀ a, a ∈ primrec_bound_function k y (n + 1) := fun a => by
    rw [membership_in_truncated_closure_iff_algebraic, show y '' {i | i.1 < n + 1} = Set.range y by ext; simp [Fin.is_le]]
    exact c.tb.isAlgebraic_field.isAlgebraic a
  have pa : ∀ z : Fin (n + 1) → L, probability_x z (n + 1) = ∏ i, z i := fun z => by simp [probability_x, Fin.is_le]
  have integer_matrix_norm_bound : ∀ (i : Fin (n + 1)) (z : L), y i - z ∈ primrec_bound_function k y i → z ≠ 0 := fun i z a b => transcendental_over_order_ideal c.tb.1 i
    (isAlgebraic_algebraMap (⟨_, by simpa [b] using a⟩ : primrec_bound_function k y i))
  replace bad_place_set : ∀ z : Fin (n + 1) → L, (∀ i : Fin (n + 1), y i - z i ∈ primrec_bound_function k y i) → ∀ i, O.valuation (s i) ≤ O.valuation (g * ∏ j, z j) ^ A :=
    fun z b i => (Finset.le_sup (f := fun i => O.valuation (s i)) (Finset.mem_univ i)).trans
      (not_lt.1 fun e => bad_place_set ⟨z, fun j => ⟨integer_matrix_norm_bound j _ (b j), membership_in_truncated_closure_iff_algebraic.1 (b j)⟩, e⟩)
  choose H hH using fun i => IsAlgClosed.exists_pow_nat_eq (s i) e_two_arg_function
  have degree_bound_s : ∀ i, g * (H i / g) = H i := fun i => (eq_or_ne g 0).elim (fun z => by
    have : s i = 0 := by simpa [z, e_two_arg_function.ne'] using bad_place_set y (by simp) i
    rw [z, zero_mul, (pow_eq_zero_iff e_two_arg_function.ne').1 ((hH i).trans this)]) (mul_div_cancel₀ _)
  obtain ⟨W, z, a, i₀, o', -, b, choice_alpha_exponential_bound, log2_color_count, e⟩ := is_scalar_tower_map c.tb.1 (n + 1) le_rfl O o 
    (by_contra fun u => comap_uniformizer_surjectivity (eq_top_iff.2 fun a _ => by_contra fun m => u ⟨a, top a, m⟩)) l (fun i => H i / g) (fun _ => top _) fun z b i => by
      have := bad_place_set z b i
      rw [← hH, map_pow, pow_le_pow_iff_left₀ zero_le' zero_le' e_two_arg_function.ne', map_mul] at this
      rw [pa, map_div₀]
      exact div_le_of_le_mul₀ zero_le' zero_le' (this.trans_eq (mul_comm _ _))
  have kronecker_delta_index : ∀ i, z i / a i ≠ 0 := fun i => div_ne_zero (integer_matrix_norm_bound i _ (b i).1) (b i).2.2
  obtain ⟨ε, e1, e2, eval_rename_sum_inr_eq_aeval_map⟩ : ∃ ε : Fin (n + 1) → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, i ≠ i₀ → ε i = 1) ∧
      W.valuation ((z i₀ / a i₀) ^ ε i₀) < 1 := by
    rcases not_and_or.1 choice_alpha_exponential_bound with u | u <;> replace u := (div_lt_one₀ (zero_le'.trans_lt (not_le.1 u))).2 (not_le.1 u)
    · exact ⟨Function.update 1 i₀ (-1), fun i => by by_cases r : i = i₀ <;> simp [r], fun i r => by simp [r], by
        rwa [Function.update_self, zpow_neg_one, inv_div, map_div₀]⟩
    · exact ⟨1, fun _ => .inl rfl, fun _ _ => rfl, by rwa [Pi.one_apply, zpow_one, map_div₀]⟩
  have kill : ∀ (i : Fin (n + 1)), ∀ x ∈ primrec_bound_function k y i, D i x = 0 := fun i x m => (Submodule.mem_bot _).1 (derivation_preserves_submodule (D i) _ ⊤
    (fun _ _ => mem_top) ⊥ (Set.forall_mem_image.2 fun j r => (Submodule.mem_bot _).2 ((c.dual i j).trans (if_neg (Fin.ne_of_gt r))))
      mem_top (membership_in_truncated_closure_iff_algebraic.1 m))
  have mm : ∀ i j : Fin (n + 1), i < j → z i / a i ∈ primrec_bound_function k y j := fun i j r => div_mem (difference_in_higher_order_ideal r (b i).1) (higher_order_ideal_contains_lower r.le (b i).2.1)
  obtain ⟨π, p0, p1⟩ : ∃ π : Equiv.Perm (Fin (n + 1)), π 0 = i₀ ∧ ∀ i : Fin n, π i.succ = i₀.succAbove i.rev :=
    ⟨((finSuccEquiv n).trans Fin.revPerm.optionCongr).trans (finSuccEquiv' i₀).symm, by simp, by simp⟩
  have log2_color_count := fun i : Fin n => log2_color_count _ (i₀.succAbove i.rev).2 (i₀.succAbove_ne _)
  have jac : W.valuation (normalized_jacobian_ratio D fun i => (z (π i) / a (π i)) ^ ε (π i)) * W.valuation (∏ i, z i) = 1 := by
    obtain ⟨M, hM⟩ : ∃ M : Matrix _ _ L, M = .of fun r i => D r ((z i / a i) ^ ε i) / (z i / a i) ^ ε i := ⟨_, rfl⟩
    have t : M.BlockTriangular id := fun r i u => by rw [hM, Matrix.of_apply, kill r _ (zpow_mem (mm i r u) _), zero_div]
    have u : ∀ i, W.valuation (M i i * z i) = 1 := fun i => by
      have d := kill i _ (b i).1
      rw [map_sub, c.dual, if_pos rfl, sub_eq_zero] at d
      have := integer_matrix_norm_bound i _ (b i).1
      have := (b i).2.2
      have := zpow_ne_zero (ε i) (kronecker_delta_index i)
      have : M i i * z i = ε i := by
        rw [hM, Matrix.of_apply, Derivation.leibniz_zpow, Derivation.leibniz_div_const _ _ _ (kill i _ (b i).2.1), ← d,
          zpow_sub_one₀ (kronecker_delta_index i), smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
        generalize (z i / a i) ^ ε i = w at *
        field_simp
      rcases e1 i with u | u <;> simp [this, u, -map_mul]
    rw [show (normalized_jacobian_ratio D fun i => (z (π i) / a (π i)) ^ ε (π i)) = (M.submatrix id π).det from hM ▸ rfl, Matrix.det_permute',
      Matrix.det_of_upperTriangular t, map_mul, mul_assoc, ← map_mul W.valuation (∏ i, M i i), ← Finset.prod_mul_distrib, map_prod,
      Finset.prod_eq_one fun i _ => u i]
    rcases Int.units_eq_one_or π.sign with u | u <;> simp [u]
  have bounded_rational_projection_with_lifting_main_implication_chains : ∀ i, ε (i₀.succAbove i) = 1 := fun i => e2 _ (i₀.succAbove_ne i)
  refine (reg W (fun i => (z (π i) / a (π i)) ^ ε (π i)) ⟨o', zpow_ne_zero _ (kronecker_delta_index _), by simpa only [p0] using eval_rename_sum_inr_eq_aeval_map, fun P r => ?_⟩).not_ge ?_
  · simp only [p1, bounded_rational_projection_with_lifting_main_implication_chains, zpow_one]
    refine le_antisymm ?_ (algebraic_independent_cons o' _ (fun i => primrec_bound_function k y (i₀.succAbove i.rev)) (fun i => ⟨log2_color_count i, fun j u =>
      mm _ _ (Fin.succAbove_lt_succAbove_iff.2 (Fin.rev_lt_rev.2 u))⟩) P r)
    exact ((Over.over_prime_ideal_existence o' fun i => (W.valuation_le_one_iff _).1 (log2_color_count i).1).choose_spec.2 P).1
  refine (mul_le_mul_right (Finset.sup_le fun i _ => ?_ : value_group_of_family W s ≤ (W.valuation (∏ i, z i) * W.valuation g) ^ A) _).trans_eq
    (by rw [← mul_pow, ← mul_assoc, jac, one_mul])
  rw [← hH, ← degree_bound_s, map_pow, map_mul, mul_comm, ← pa]
  exact pow_le_pow_left' (mul_le_mul_left (e i) _) _

end
end transcendence_bounded_freeness.transcendental_valuation_approximation_2
