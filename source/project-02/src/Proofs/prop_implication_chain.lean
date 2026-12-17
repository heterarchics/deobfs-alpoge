import Proofs.bounded_height_approximation

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem
open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures
open scoped Classical

theorem prop_implication_chain_d_holds : long_chain_to_extension_height_implication := by
  intro P L hD ⟨c₁, matrix_product_identity_implication, hc⟩
  have t1 : admissible_growth fun n : ℕ => Real.log n.factorial := .log_of_nat_bounded (by fun_prop)
  refine ⟨fun p => Real.log p.2.2.factorial + p.2.2 * c₁ (p.1, p.2.1) +
    p.2.2 * (p.1 ^ 2 * p.2.1 + 1 : ℕ) * Real.log p.1.factorial,
    ((t1.comp (by fun_prop)).real_add (by fun_prop)).real_add (.real_mul (by fun_prop) (t1.comp (by fun_prop))),
    fun N₀ m N hm => ⟨_, rfl, ?_⟩⟩
  obtain ⟨A, eA, -, hA⟩ := hc N₀ m hm
  obtain ⟨k, hk⟩ : ∃ k, k = N₀ ^ 2 * m + 1 := ⟨_, rfl⟩
  dsimp only
  rw [← eA, ← hk]
  clear eA hc
  intro F K _ _ _ _ _ _ n C E _ _ _ E' _ _ _ T X Y s b f γ γ' hT hE hP hf hN
  obtain ⟨D⟩ := P.below E E' T hE
  obtain ⟨p1, -, -, -, p2⟩ := P.plain E'
  obtain ⟨two_pow_le_ack_three, pow_four_le_two_pow⟩ := p2 _ N₀.factorial_ne_zero
  obtain ⟨l, l1, q_times_H1_times_exp_le_H1_pi⟩ := p1 T (fun v => Real.log (D.inf v (γ (D.inf v)).det) - (Real.log N.factorial + N * A))
    fun v => D.t v * Real.log (D.fin v (γ' (D.fin v)).det) + N * k * Real.log (v N₀.factorial)
  have pair_zero_eq_encode_decode_state : (Function.support fun v : FinitePlace E => Real.log (v (γ' v).det)).Finite :=
    hN.unit.subset fun v frame_derivative_formula h => frame_derivative_formula (by simp [h])
  have f1 : (Function.support fun v => D.t v * Real.log (D.fin v (γ' (D.fin v)).det)).Finite :=
    (pair_zero_eq_encode_decode_state.preimage' fun w _ => D.fibre w).subset fun v frame_derivative_formula => right_ne_zero_of_mul frame_derivative_formula
  have f2 : (Function.support fun v : FinitePlace E' => N * k * Real.log (v N₀.factorial)).Finite :=
    two_pow_le_ack_three.subset fun v frame_derivative_formula => right_ne_zero_of_mul frame_derivative_formula
  obtain ⟨-, -, y⟩ := (L.form K X).2.2 Y
  obtain ⟨parameter_y_at_least_one, y2, -⟩ := y m
  have mem : ∀ a : Fin N → dual_algebraic_closure_Q, ∑ j, a j • f j ∈ X.R m 0 := fun a => sum_mem fun j _ => Submodule.smul_mem _ _ (hf j)
  have eq : ∀ a : Fin N → dual_algebraic_closure_Q, ∑ j, a j • (f j * Y.D X.x ^ m) = (∑ j, a j • f j) * Y.D X.x ^ m := fun a => by
    simp only [Finset.sum_mul, smul_mul_assoc]
  have det := fun v (M : Matrix (Fin N) (Fin N) E) B hB => hD K Y s b hP.branch v m N (fun j => f j * Y.D X.x ^ m)
    ((algebraMap E dual_algebraic_closure_Q).mapMatrix M) B hm hB fun j => (parameter_y_at_least_one _).1 (hf j)
  simp only [eq, ← RingHom.map_det] at det
  refine ⟨l, ?_, ?_, ?_⟩
  · simp only [q_times_H1_times_exp_le_H1_pi]
    exact (f1.union f2).subset (Function.support_add _ _)
  · rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩) Q hQ
    · obtain ⟨σ, hσ⟩ := hT.inf v
      obtain ⟨n1, shift_two_2⟩ := hN.inf (D.inf v)
      have := (det (T.inf v) (γ (D.inf v)) _ (Real.exp_pos A).le (fun i Q hQ ρ hρ h => by
        rw [hσ]
        exact hA F K n C X Y s b σ hP _ (mem _) (shift_two_2 i σ fun a => by rw [← hσ, D.inf_eq]) Q hQ ρ hρ
          fun j => hσ _ ▸ h j) Q hQ).1
      rw [l1, Real.exp_sub, Real.exp_add, Real.exp_log (InfinitePlace.pos_iff.2 n1), Real.exp_log (by positivity),
        Real.exp_nat_mul, div_mul_eq_mul_div, div_le_one (by positivity), ← D.inf_eq]
      exact this
    · obtain ⟨n1, shift_two_2⟩ := hN.fin (D.fin v)
      obtain ⟨v', r1, r2⟩ := P.root E (T.fin v) (D.fin v) ⟨hT.fin v, D.t v, one_pos.trans_le (D.pos v), D.finite_homogeneous_polynomial_vanishing v⟩
      have c : T.fin v N₀.factorial = v N₀.factorial := by simpa using T.finite_homogeneous_polynomial_vanishing v N₀.factorial
      have c0 : 0 < v N₀.factorial := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
      have := (det (T.fin v) (γ' (D.fin v)) (1 / v N₀.factorial ^ k) (by positivity) (fun i Q hQ ρ hρ h => by
        rw [le_div_iff₀' (by positivity), ← c, hk]
        exact L.fin K Y s b hP.branch _ N₀ m (hT.fin v) (le_of_add_le_left hP.le) _ ((parameter_y_at_least_one _).1 (mem _))
          (fun V hV => y2 _ _ (shift_two_2 i v' V r1 fun a => (hV a).trans (r2 a).symm)) Q hQ ρ hρ h) Q hQ).2 (hT.fin v)
      rw [q_times_H1_times_exp_le_H1_pi, Real.exp_add, mul_comm (D.t v), Real.exp_mul, Real.exp_log (FinitePlace.pos_iff.2 n1), mul_assoc (N : ℝ),
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log c0, ← D.finite_homogeneous_polynomial_vanishing, mul_right_comm, ← le_div_iff₀ (by positivity),
        ← one_div_pow]
      exact this
  · have d0 : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
    have s0 : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
    have s1 := D.place_bound_2 fun v => Real.log (v (γ v).det)
    have s2 := D.place_sum_scaling_by_degree _ pair_zero_eq_encode_decode_state
    simp only [Ext.sum_phi, l1, q_times_H1_times_exp_le_H1_pi, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, s0]
    rw [finsum_add_distrib f1 f2, ← mul_finsum, pow_four_le_two_pow, main_approximation_theorem.atom_2, ← mul_div_assoc, mul_add, ← s1, ← s2, ← mul_add,
      mul_div_cancel_left₀ _ d0.ne']
    exact le_of_eq (by ring)

end bounded_height_framework.algebraic_independence_bounding
