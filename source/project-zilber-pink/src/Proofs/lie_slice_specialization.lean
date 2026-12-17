import Proofs.diophantine_dependence_transfer
import Proofs.height_machine_bundle
import Proofs.integral_closure_valuation_subring

set_option autoImplicit false
namespace approximation_growth_bounds.Q
open MvPolynomial matrix_quadratic_form_bounds matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds

theorem specialized_aeval (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {ι : Type} [Fintype ι] {P : MvPolynomial (Option ι) ℤ} {b : ℕ} {B : ℝ} (p0 : P ≠ 0)
    (h : integer_matrix_properties P b B) : ∃ (n : ℤ) (Q : MvPolynomial ι ℤ), Q ≠ 0 ∧ integer_matrix_properties Q b (B * (b + 1) ^ b) ∧
      ∀ y : ι → ℂ, aeval y Q = aeval (fun o : Option ι => n * o.elim 1 y) P := by
  have e : ∀ (n : ℤ) (y : ι → ℂ), aeval y (aeval (fun o : Option ι => (C n * o.elim 1 X : MvPolynomial ι ℤ)) P) =
      aeval (fun o : Option ι => n * o.elim 1 y) P := fun n y => (comp_aeval_apply _ _ P).trans
    (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  by_contra! a
  refine p0 (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.Icc 1 (b + 1 : ℤ)) (fun i => by
    simpa using Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans (p1 _ P _ _ h).1)) fun x hx => ?_)
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 (hx none)
  have a3 : (x none : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have a_le_t_minus_invR_times_J_with_Q : |(x none : ℝ)| * 1 ≤ b + 1 := by
    rw [mul_one]
    exact_mod_cast abs_le.2 ⟨by omega, a2⟩
  have ackermann_bound_by_A := e (x none) fun i => x (some i) / x none
  rw [not_not.1 fun c => (a (x none) _ c ((h.comp (E := 1) (le_add_of_nonneg_left b.cast_nonneg) (Option.rec
    (((integer_matrix_properties.C _).mul integer_matrix_properties.one_2).mono (Nat.zero_le _) a_le_t_minus_invR_times_J_with_Q) fun i => ((integer_matrix_properties.C _).mul (integer_matrix_properties.X i)).mono le_rfl a_le_t_minus_invR_times_J_with_Q)).mono (one_mul b).le
      le_rfl)).elim fun y c => c (e _ y), map_zero] at ackermann_bound_by_A
  exact Int.cast_eq_zero.1 ((comp_aeval_apply x (Algebra.ofId ℤ ℂ) P).trans (Eq.trans (congrArg (aeval · P)
    (funext fun o => by cases o <;> simp [mul_div_cancel₀ _ a3])) ackermann_bound_by_A.symm))

theorem gen (lie_algebra_decomp : axiom_dimension_formula) (a2' : differential_order) (p2 : F.lie_adjoint_and_bilinear_forms) (monomial_to_poly : m_property) (al : primality_on_support) (existence_of_torsion_free_subalgebra : hypotheses_structure_linearization_hypotheses) {g M : ℕ}
    {𝒯 : Finset (Finset (separating_model_data g M))} (lv : filtration_pair g M 𝒯) (g1 : galois_conjugation_condition g M) {c₀ : separating_model_data g M}
    {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (h0 : rational_theta_series M τ c₀ ≠ 0) : ∃ p ∈ symm_implies g, rational_theta_series M p c₀ ≠ 0 ∧
      (∃ j : good_uniformization_hypotheses.finset_inr_univ g → separating_model_data g M, AlgebraicIndependent ℚ (growth_factor_growth_sequence_moments M c₀ p ∘ j)) ∧ ∀ Q : MvPolynomial (separating_model_data g M) F.algebraic_closure_Q_in_C,
        aeval (growth_factor_growth_sequence_moments M c₀ p) Q = 0 → ∀ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 → aeval (growth_factor_growth_sequence_moments M c₀ τ) Q = 0 := by
  classical
  obtain ⟨s1, s2⟩ := (existence_of_torsion_free_subalgebra g M _ lv g1).sub _ (existence_of_torsion_free_subalgebra g M _ lv g1).top
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := p2 _ _ _ _ _ (monomial_to_poly g M _ lv)
  obtain ⟨p, hp, ge⟩ := matrix_right_inverse _ F.algebraic_closure_Q_in_C s1 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)
  have p0 : rational_theta_series M p c₀ ≠ 0 := fun h => h0 ((ge hτ).2 (rational_theta_series M · c₀) ⟨1, X c₀, isHomogeneous_X _ _, fun m => by
    rw [← map_X F.algebraic_closure_Q_in_C.subtype, coeff_map]; exact Subtype.prop _, funext fun _ => (eval_X _).symm⟩ h)
  obtain ⟨q_bracket_bound, pm_identity⟩ := (matrix_left_inverse s2 F.algebraic_closure_Q_in_C (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed p hp).2 c₀ p0
  rw [← ge.antisymm (Set.sep_subset _ _)] at q_bracket_bound pm_identity
  obtain ⟨𝔰, a1, a2, a3⟩ : ∃ 𝔰, good_sequence_properties 𝔰 p ∧ h_omega_set 𝔰 = symm_implies g ∧ product_height 𝔰 p = g * (g + 1) / 2 := by
    first | exact ((lie_algebra_decomp g p).2.2.2 hp).2.2 | exact ((lie_algebra_decomp g p).2.2.2.2 hp).2.2
  obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (lie_algebra_decomp g p).2.1 𝔰 a1
  have card_le_two_pow_T := ((al g M _ lv).1 𝔰 p bound_iterated).2
  rw [← k_leq_R_bound, a2, (a2' g M _ lv).2.2.2.2.2.1 _ s1.1, a3] at card_le_two_pow_T
  obtain ⟨j, hj⟩ := (pm_identity (Fintype.card (good_uniformization_hypotheses.finset_inr_univ g))).1 (le_of_le_of_eq (by
    rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Nat.choose_two_right, Fintype.card_fin, mul_comm]
    rfl) card_le_two_pow_T.symm)
  refine ⟨p, hp, p0, ⟨j ∘ Fintype.equivFin _, (hj.restrictScalars (algebraMap ℚ F.algebraic_closure_Q_in_C).injective).comp _ (Equiv.injective _)⟩,
    fun Q h τ a b => (eval_map _ _ Q).symm.trans (q_bracket_bound.ge (Ideal.subset_span ⟨fun m => ?_, (eval_map _ _ Q).trans h⟩) _
      ⟨τ, ⟨a, b⟩, rfl⟩)⟩
  rw [coeff_map]
  exact Subtype.prop _

theorem diophantine_consequence_from_lie_slice (lie_algebra_decomp : axiom_dimension_formula) (a2' : differential_order) (p2 : F.lie_adjoint_and_bilinear_forms) (monomial_to_poly : m_property) (al : primality_on_support) (existence_of_torsion_free_subalgebra : hypotheses_structure_linearization_hypotheses) (p1 : linear_recurrence_and_polynomial_bounds.poly_q) : diophantine_finite_zero_set_consequence :=
    fun eq cut g M b G lv c₀ => by
  by_cases h0 : ∃ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => Finset.mem_singleton.1 h ▸ integer_matrix_properties.one_2.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun τ a b => absurd ⟨τ, a, b⟩ h0, fun x h => absurd (h 1 (Finset.mem_singleton_self _)) (by simp)⟩
  obtain ⟨τ, h1, h2⟩ := h0
  obtain ⟨p, a1, a2, ⟨j, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := gen lie_algebra_decomp a2' p2 monomial_to_poly al existence_of_torsion_free_subalgebra G.compatible_structure_canonical_family G.p_adic_main_theorem h1 h2
  obtain ⟨h_size_bound_2, bound_iterated, k_leq_R_bound⟩ := eq g M lv c₀
  have M0 : 8 * M ^ 2 ≠ 0 := by have := G.to_nat_primrec; positivity
  have hz : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 M0), mul_one, Complex.exp_two_pi_mul_I]
  have a := fun j => Le.le_of_le_R (j := j) (le_refl b)
  have l := fun j n (h : n ≤ 65536) => Le.self_2 (j := j) (R := b) h
  have n1 := le_one_of_le_enum G.tower_one_lower_bound (((a 0).add (l 0 1 (by norm_num))).mono (by norm_num))
  have shift_two := le_one_of_le_enum G.tower_one_lower_bound (((l 2 8 (by norm_num)).mul ((Le.le_of_le_R G.le.1).pow (l 0 2 (by norm_num)))).mono (by norm_num))
  have degree_triple := (le_one_of_le_enum G.tower_one_lower_bound ((((l 1 2 (by norm_num)).pow (a 1)).mul (((a 0).add (l 0 1 (by norm_num))).pow (a 1))).mono
    (by norm_num))).trans Nat.lt_two_pow_self.le
  have square_cubic_bound : E 5 (E 1 b) ≤ E 8 b := (E_add_cancel 5 1 b).trans_le (E_mono_left (by norm_num) b)
  have triple_product_cubic_bound := G.tower_one_lower_bound.E 1
  have product_bound_cubic_analytic_iteration_bounds := G.le.2
  generalize ex (1 / (8 * M ^ 2)) = ζ, E 1 b = R, E 8 b = R' at *
  obtain ⟨𝓔, c1, c2⟩ := cut (Option (separating_model_data g M)) _ (fun o => o.elim ζ (growth_factor_growth_sequence_moments M c₀ p)) (some ∘ j) R triple_product_cubic_bound (by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    omega) a3 (by
    rintro (_ | c)
    · exact ⟨X none ^ (8 * M ^ 2) - 1, fun h => by simpa [zero_pow M0] using congrArg constantCoeff h,
        (((integer_matrix_properties.X _).pow _).sub_2 (integer_matrix_properties.one_2.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
          rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)), by simp [hz]⟩
    obtain ⟨P, d1, d2, d3⟩ := G.rel_zero_explicit_form fun o => o.elim c₀ fun o => o.elim c j
    obtain ⟨n, Q, e1, e2, g_inverse_lipschitz⟩ := specialized_aeval p1 d1 d2
    refine ⟨Q, e1, e2.mono (by omega) (by exact_mod_cast degree_triple), (g_inverse_lipschitz _).trans (Eq.trans (congrArg (aeval · P)
      (funext fun o => ?_)) (d3 p a1 (n / rational_theta_series M p c₀)))⟩
    rcases o with _ | _ | i <;> simp [growth_factor_growth_sequence_moments, a2, div_mul_eq_mul_div, mul_div_assoc])
  obtain ⟨z, int_weight_to_lie⟩ : ∃ z : F.algebraic_closure_Q_in_C, algebraMap _ ℂ z = ζ :=
    ⟨⟨ζ, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero M0) (hz ▸ isAlgebraic_one))⟩, rfl⟩
  have e : ∀ (x : separating_model_data g M → ℂ) (P : MvPolynomial (Option (separating_model_data g M)) ℤ), aeval (fun o : Option (separating_model_data g M) => o.elim ζ x) P =
      aeval x (aeval (fun o : Option (separating_model_data g M) => o.elim (C z) X) P) := fun x P => Eq.trans (congrArg (aeval · P)
    (funext (Option.rec ((aeval_C x z).trans int_weight_to_lie).symm fun i => (aeval_X (R := F.algebraic_closure_Q_in_C) x i).symm)))
      (comp_aeval_apply _ (aeval (R := F.algebraic_closure_Q_in_C) x).toRingHom.toIntAlgHom P).symm
  exact ⟨𝓔, fun P h => (c1 P h).1.mono square_cubic_bound (pow_le_pow_right₀ one_le_two square_cubic_bound), fun τ a b P h => (e _ P).trans (a_le_t_minus_invR_times_J_with_Q _
    ((e _ P).symm.trans (c1 P h).2) τ a b), fun x h => k_leq_R_bound x fun P h' => c2 _ h P (bound_iterated p a1 a2 P h')⟩

end approximation_growth_bounds.Q
