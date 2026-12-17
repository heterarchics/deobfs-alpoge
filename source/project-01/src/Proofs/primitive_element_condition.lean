import Proofs.prime_pullback_transcendence
import Proofs.directional_derivative_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial E291425
variable {κ : Type} [Field κ]

def primitive_element_condition : Prop := index_type_main fun _ _ f => ∀ q c k, Prime q → complex_structure_matrix q → f.pull q = C c * q ^ f.d → ¬ Associated f.to_matrix (q ^ k)

set_option maxHeartbeats 400000 in
theorem primitive_element_condition_holds (frobenius_composition : main_conjecture_approximation_germ_main) (shifted_weierstrass_polynomial : no_cubic_prime_pullback) : primitive_element_condition := fun κ _ _ _ f d2 q c k hq scale_integer_matrix h ⟨u, hu⟩ => by
  obtain ⟨single_element, hb⟩ : ∃ single_element : hermitian_complex_structure κ 2 → hermitian_complex_structure κ 2 → hermitian_complex_structure κ 2 → hermitian_complex_structure κ 2, ∀ Q A B, single_element Q A B =
    (Matrix.of ![fun a => pderiv a Q, fun a => pderiv a A, fun a => pderiv a B]).det := ⟨_, fun _ _ _ => rfl⟩
  have hb' : ∀ Q A B, single_element Q A B = (pderiv 1 Q * pderiv 2 A - pderiv 2 Q * pderiv 1 A) * pderiv 0 B + (pderiv 2 Q * pderiv 0 A -
      pderiv 0 Q * pderiv 2 A) * pderiv 1 B + (pderiv 0 Q * pderiv 1 A - pderiv 1 Q * pderiv 0 A) * pderiv 2 B := fun Q A B => by
    refine (hb _ _ _).trans ((Matrix.det_fin_three _).trans ?_)
    simp only [Matrix.of_apply, Matrix.cons_val]
    ring
  have c0 : c * f.d ≠ 0 := mul_ne_zero (fun e => (f.pull_preserves_irreducibility_and_degree scale_integer_matrix).1.1 (by simp [h, e])) (Nat.cast_ne_zero.2 f.d_pos.ne')
  have key : ∀ i j, q ^ (f.d - 1) * (single_element q (f.F i) (f.F j) * (C (c * f.d) * (u : hermitian_complex_structure κ 2))) =
      q ^ k * (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det := fun i j => by
    have : single_element (f.pull q) (f.F i) (f.F j) = (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det * f.to_matrix := by
      refine (hb _ _ _).trans (.trans (congrArg _ (Matrix.ext fun a b => ?_)) (Matrix.det_mul _ _))
      fin_cases a
      exacts [f.pderiv_pull_chain_rule q b, ((single_dotProduct (fun l => pderiv b (f.F l)) 1 i).trans (one_mul _)).symm,
        ((single_dotProduct (fun l => pderiv b (f.F l)) 1 j).trans (one_mul _)).symm]
    rw [← hu, mul_right_comm, mul_comm f.to_matrix, ← this, h, hb', hb', map_mul, map_natCast]
    simp only [pderiv_C_mul, pderiv_pow]
    ring
  obtain ⟨b, nb⟩ := prime_not_divides_own_partial_derivative hq hq.squarefree dvd_rfl
  rcases lt_trichotomy k (f.d - 1) with l | l | l
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt l
    have adjugate_times_eval : ∀ i j, q ∣ (Matrix.of ![fun l => f.pull (pderiv l q), Pi.single i 1, Pi.single j 1]).det := fun i j =>
      ⟨_, mul_left_cancel₀ (pow_ne_zero k hq.ne_zero) (by rw [← key, hn, add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc])⟩
    obtain ⟨q', a1, -, a2⟩ := (frobenius_composition.1 κ 2 f).1 q hq
    refine nb ((a1.associated_of_dvd hq ((a2 q).1 (h ▸ (dvd_pow_self q f.d_pos.ne').mul_left _))).symm.dvd.trans ((a2 _).1 ?_))
    fin_cases b
    exacts [by simpa [Matrix.det_fin_three] using adjugate_times_eval 1 2, by simpa [Matrix.det_fin_three] using adjugate_times_eval 2 0,
      by simpa [Matrix.det_fin_three] using adjugate_times_eval 0 1]
  · obtain ⟨c', -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
    have := (scale_integer_matrix.2.pow k).inj_right (by rw [← hu, hc, mul_comm]; exact f.jacobian_is_homogeneous.C_mul c') (pow_ne_zero k hq.ne_zero)
    exact shifted_weierstrass_polynomial κ f d2 q c hq ((Nat.eq_of_mul_eq_mul_right (by omega) (l ▸ this) : q.totalDegree = 3) ▸ scale_integer_matrix.2) h
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt l
  have adjugate_times_eval : ∀ i j, q ∣ single_element q (f.F i) (f.F j) := fun i j => ((c0.isUnit.map C).mul u.isUnit).dvd_mul_right.1
    ⟨_, mul_left_cancel₀ (pow_ne_zero (f.d - 1) hq.ne_zero) (by rw [key, hn, add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc])⟩
  have := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  obtain ⟨K, _, _, ψ, hψ⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra κ K) (ψ : hermitian_complex_structure κ 2 →ₐ[κ] K), ∀ A, ψ A = 0 ↔ q ∣ A :=
    ⟨FractionRing (hermitian_complex_structure κ 2 ⧸ Ideal.span {q}), inferInstance, inferInstance, (IsScalarTower.toAlgHom κ (hermitian_complex_structure κ 2 ⧸ Ideal.span {q}) _).comp
      (Ideal.Quotient.mkₐ κ (Ideal.span {q})), fun A => ((IsFractionRing.to_map_eq_zero_iff (R := hermitian_complex_structure κ 2 ⧸ Ideal.span {q})).trans
        Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton⟩
  have := charZero_of_injective_algebraMap (algebraMap κ K).injective
  have lb : ∀ A B B', single_element q A (B * B') = B * single_element q A B' + B' * single_element q A B := fun A B B' => by simp only [hb', pderiv_mul]; ring
  have mem : ∀ A, ψ (f.pull A) ∈ Algebra.adjoin κ (ψ '' Set.range f.F) := fun A => by
    rw [← Set.range_comp, Algebra.adjoin_range_eq_range_aeval]; exact ⟨A, (comp_aeval_apply f.F ψ A).symm⟩
  have z : ∀ i a, q ∣ single_element q (f.F i) (X a) := fun i a => by
    let D : hermitian_complex_structure κ 2 →ₗ[κ] hermitian_complex_structure κ 2 := ⟨⟨single_element q (f.F i), fun A B => by simp only [hb', map_add]; ring⟩, fun t A => by
      simp only [hb', RingHom.id_apply, smul_eq_C_mul, pderiv_C_mul]; ring⟩
    have h_comp_eq_7 : ∀ A, (ψ.toLinearMap ∘ₗ D) A = ψ (single_element q (f.F i) A) := fun A => rfl
    rw [← hψ, ← h_comp_eq_7]
    refine reduction_valuation_roth.problem_valid.evaluation_map_zero ψ (ψ.toLinearMap ∘ₗ D) (fun A B => ?_) (fun A e => ?_) (Set.range f.F)
      (Set.forall_mem_range.2 fun j => ?_) ?_
    · simp only [h_comp_eq_7]
      rw [lb, map_add, map_mul, map_mul]
    · rw [h_comp_eq_7]
      refine (hψ _).2 ?_
      obtain ⟨w, rfl⟩ := (hψ A).1 e
      exact ⟨single_element q (f.F i) w, (lb _ _ _).trans (by rw [hb' q _ q]; ring)⟩
    · rw [h_comp_eq_7]
      exact (hψ _).2 (adjugate_times_eval i j)
    · obtain ⟨p, hp, hp'⟩ := f.pull_is_integral (X a)
      refine IsIntegral.isAlgebraic ⟨p.map ((ψ.comp f.pull).codRestrict _ mem).toRingHom, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact (Polynomial.hom_eval₂ p f.pull.toRingHom ψ.toRingHom (X a)).symm.trans ((congrArg _ hp').trans (map_zero _))
  have residual_vector : (fun a => ψ (X a)) = 0 := by_contra fun e => f.eval_nonzero e (funext fun i => by
    refine (comp_aeval_apply X ψ _).symm.trans ((hψ _).2 ?_)
    rw [aeval_X_left_apply]
    refine (((Nat.cast_ne_zero (R := κ)).2 f.d_pos.ne').isUnit.map C).dvd_mul_left.1 ((hq.dvd_or_dvd ?_).resolve_left nb)
    obtain ⟨kronecker_delta_index, z0⟩ := z i 0
    obtain ⟨period_matrix_col0, term_one_x⟩ := z i 1
    obtain ⟨period_matrix_col1, total_scale⟩ := z i 2
    have e1 := (Fin.sum_univ_three _).symm.trans (f.hom i).sum_X_mul_pderiv
    have e2 := (Fin.sum_univ_three _).symm.trans scale_integer_matrix.2.sum_X_mul_pderiv
    rw [nsmul_eq_mul] at e1 e2
    simp [hb'] at z0 term_one_x total_scale
    rw [map_natCast, ← e1]
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    exacts [⟨(q.totalDegree : hermitian_complex_structure κ 2) * pderiv 0 (f.F i) + X 1 * period_matrix_col1 - X 2 * period_matrix_col0, by
      linear_combination pderiv 0 (f.F i) * e2 + X 1 * total_scale - X 2 * term_one_x⟩, ⟨(q.totalDegree : hermitian_complex_structure κ 2) * pderiv 1 (f.F i) + X 2 * kronecker_delta_index - X 0 * period_matrix_col1, by
      linear_combination pderiv 1 (f.F i) * e2 + X 2 * z0 - X 0 * total_scale⟩, ⟨(q.totalDegree : hermitian_complex_structure κ 2) * pderiv 2 (f.F i) + X 0 * period_matrix_col0 - X 1 * kronecker_delta_index, by
      linear_combination pderiv 2 (f.F i) * e2 + X 0 * term_one_x - X 1 * z0⟩])
  obtain ⟨w, hw⟩ := (hq.associated_of_dvd X_prime ((hψ _).1 (congrFun residual_vector 0))).symm.dvd.trans ((hψ _).1 (congrFun residual_vector 1))
  simpa using congrArg (eval (Pi.single 1 1)) hw

end height_chain_conjectures.approximation_germ_main
