import Proofs.diophantine_dependence_transfer
import Proofs.height_machine_bundle
import Proofs.integral_closure_valuation_subring

set_option autoImplicit false
namespace approximation_growth_bounds.Q
open MvPolynomial matrix_quadratic_form_bounds matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds

theorem specialized_aeval (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {ι : Type} [Fintype ι] {P : MvPolynomial (Option ι) ℤ} {b : ℕ} {B : ℝ} (p0 : P ≠ 0)
    (h : T_structure P b B) : ∃ (n : ℤ) (Q : MvPolynomial ι ℤ), Q ≠ 0 ∧ T_structure Q b (B * (b + 1) ^ b) ∧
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
  have iterated_double_bound_ackermann_five := e (x none) fun i => x (some i) / x none
  rw [not_not.1 fun c => (a (x none) _ c ((h.comp (E := 1) (le_add_of_nonneg_left b.cast_nonneg) (Option.rec
    (((T_structure.C _).mul T_structure.one_2).mono (Nat.zero_le _) a_le_t_minus_invR_times_J_with_Q) fun i => ((T_structure.C _).mul (T_structure.X i)).mono le_rfl a_le_t_minus_invR_times_J_with_Q)).mono (one_mul b).le
      le_rfl)).elim fun y c => c (e _ y), map_zero] at iterated_double_bound_ackermann_five
  exact Int.cast_eq_zero.1 ((comp_aeval_apply x (Algebra.ofId ℤ ℂ) P).trans (Eq.trans (congrArg (aeval · P)
    (funext fun o => by cases o <;> simp [mul_div_cancel₀ _ a3])) iterated_double_bound_ackermann_five.symm))

theorem gen (lie_algebra_decomp : axiom_dimension_formula) (a2' : index_type_option) (p2 : F.lie_adjoint_and_bilinear_forms) (equiv_fin_to_finsupp : exists_reduction_family) (al : primality_on_support) (s_component_2 : spec_condition_c) {g M : ℕ}
    {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (lv : filtration_pair g M 𝒯) (g1 : galois_conjugation_condition g M) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M}
    {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) (h0 : rational_theta_series M τ c₀ ≠ 0) : ∃ p ∈ symm_implies g, rational_theta_series M p c₀ ≠ 0 ∧
      (∃ j : good_uniformization_hypotheses.finset_inr_univ g → extended_index_type_sieve_bilinear_intersection_axioms g M, AlgebraicIndependent ℚ (boltzmann_factor M c₀ p ∘ j)) ∧ ∀ Q : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) F.algebraic_closure_Q_galois_stabilizer_arithmetic,
        aeval (boltzmann_factor M c₀ p) Q = 0 → ∀ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 → aeval (boltzmann_factor M c₀ τ) Q = 0 := by
  classical
  obtain ⟨s1, s2⟩ := (s_component_2 g M _ lv g1).sub _ (s_component_2 g M _ lv g1).top
  obtain ⟨nat_index_eq, pair_two_eq_add⟩ := p2 _ _ _ _ _ (equiv_fin_to_finsupp g M _ lv)
  obtain ⟨p, hp, ge⟩ := nat_index_eq _ F.algebraic_closure_Q_galois_stabilizer_arithmetic s1 ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)
  have p0 : rational_theta_series M p c₀ ≠ 0 := fun h => h0 ((ge hτ).2 (rational_theta_series M · c₀) ⟨1, X c₀, isHomogeneous_X _ _, fun m => by
    rw [← map_X F.algebraic_closure_Q_galois_stabilizer_arithmetic.subtype, coeff_map]; exact Subtype.prop _, funext fun _ => (eval_X _).symm⟩ h)
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := (pair_two_eq_add s2 F.algebraic_closure_Q_galois_stabilizer_arithmetic (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed p hp).2 c₀ p0
  rw [← ge.antisymm (Set.sep_subset _ _)] at field_extension_valuation_closure existence_of_t_and_pi
  obtain ⟨𝔰, a1, a2, a3⟩ : ∃ 𝔰, good_sequence_properties 𝔰 p ∧ h_omega_set 𝔰 = symm_implies g ∧ ex_mem_degree_sum 𝔰 p = g * (g + 1) / 2 := by
    first | exact ((lie_algebra_decomp g p).2.2.2 hp).2.2 | exact ((lie_algebra_decomp g p).2.2.2.2 hp).2.2
  obtain ⟨box_power, box_scalar_multiple, -⟩ := (lie_algebra_decomp g p).2.1 𝔰 a1
  have card_le_two_pow_threshold := ((al g M _ lv).1 𝔰 p box_power).2
  rw [← box_scalar_multiple, a2, (a2' g M _ lv).2.2.2.2.2.1 _ s1.1, a3] at card_le_two_pow_threshold
  obtain ⟨j, hj⟩ := (existence_of_t_and_pi (Fintype.card (good_uniformization_hypotheses.finset_inr_univ g))).1 (le_of_le_of_eq (by
    rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Nat.choose_two_right, Fintype.card_fin, mul_comm]
    rfl) card_le_two_pow_threshold.symm)
  refine ⟨p, hp, p0, ⟨j ∘ Fintype.equivFin _, (hj.restrictScalars (algebraMap ℚ F.algebraic_closure_Q_galois_stabilizer_arithmetic).injective).comp _ (Equiv.injective _)⟩,
    fun Q h τ a b => (eval_map _ _ Q).symm.trans (field_extension_valuation_closure.ge (Ideal.subset_span ⟨fun m => ?_, (eval_map _ _ Q).trans h⟩) _
      ⟨τ, ⟨a, b⟩, rfl⟩)⟩
  rw [coeff_map]
  exact Subtype.prop _

theorem diophantine_consequence_from_lie_slice (lie_algebra_decomp : axiom_dimension_formula) (a2' : index_type_option) (p2 : F.lie_adjoint_and_bilinear_forms) (equiv_fin_to_finsupp : exists_reduction_family) (al : primality_on_support) (s_component_2 : spec_condition_c) (p1 : linear_recurrence_and_polynomial_bounds.poly_q) : diophantine_finite_zero_set_consequence :=
    fun eq cut g M b G lv c₀ => by
  by_cases h0 : ∃ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => Finset.mem_singleton.1 h ▸ T_structure.one_2.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun τ a b => absurd ⟨τ, a, b⟩ h0, fun x h => absurd (h 1 (Finset.mem_singleton_self _)) (by simp)⟩
  obtain ⟨τ, h1, h2⟩ := h0
  obtain ⟨p, a1, a2, ⟨j, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := gen lie_algebra_decomp a2' p2 equiv_fin_to_finsupp al s_component_2 G.fin_prod_embedding G.implies_4 h1 h2
  obtain ⟨h_size_bound_2, box_power, box_scalar_multiple⟩ := eq g M lv c₀
  have M0 : 8 * M ^ 2 ≠ 0 := by have := G.to_nat_primrec; positivity
  have hz : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 M0), mul_one, Complex.exp_two_pi_mul_I]
  have a := fun j => Le.le_of_le_R (j := j) (le_refl b)
  have l := fun j n (h : n ≤ 65536) => Le.le_of_le_x (j := j) (R := b) h
  have n1 := le_one_of_le_enum G.sigma_tendsto_at_top (((a 0).add (l 0 1 (by norm_num))).mono (by norm_num))
  have real_combined_power_bound := le_one_of_le_enum G.sigma_tendsto_at_top (((l 2 8 (by norm_num)).mul ((Le.le_of_le_R G.le.1).pow (l 0 2 (by norm_num)))).mono (by norm_num))
  have degree_triple := (le_one_of_le_enum G.sigma_tendsto_at_top ((((l 1 2 (by norm_num)).pow (a 1)).mul (((a 0).add (l 0 1 (by norm_num))).pow (a 1))).mono
    (by norm_num))).trans Nat.lt_two_pow_self.le
  have square_cubic_bound : E 5 (E 1 b) ≤ E 8 b := (E_add_cancel 5 1 b).trans_le (E_mono_left (by norm_num) b)
  have triple_product_cubic_bound := G.sigma_tendsto_at_top.E 1
  have product_bound_cubic_analytic_iteration_bounds := G.le.2
  generalize ex (1 / (8 * M ^ 2)) = ζ, E 1 b = R, E 8 b = R' at *
  obtain ⟨𝓔, c1, c2⟩ := cut (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) _ (fun o => o.elim ζ (boltzmann_factor M c₀ p)) (some ∘ j) R triple_product_cubic_bound (by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    omega) a3 (by
    rintro (_ | c)
    · exact ⟨X none ^ (8 * M ^ 2) - 1, fun h => by simpa [zero_pow M0] using congrArg constantCoeff h,
        (((T_structure.X _).pow _).sub_2 (T_structure.one_2.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
          rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)), by simp [hz]⟩
    obtain ⟨P, d1, d2, d3⟩ := G.rel_zero_explicit_form fun o => o.elim c₀ fun o => o.elim c j
    obtain ⟨n, Q, e1, e2, phi_preserves_sum_condition⟩ := specialized_aeval p1 d1 d2
    refine ⟨Q, e1, e2.mono (by omega) (by exact_mod_cast degree_triple), (phi_preserves_sum_condition _).trans (Eq.trans (congrArg (aeval · P)
      (funext fun o => ?_)) (d3 p a1 (n / rational_theta_series M p c₀)))⟩
    rcases o with _ | _ | i <;> simp [boltzmann_factor, a2, div_mul_eq_mul_div, mul_div_assoc])
  obtain ⟨z, int_mv_polynomial_eval⟩ : ∃ z : F.algebraic_closure_Q_galois_stabilizer_arithmetic, algebraMap _ ℂ z = ζ :=
    ⟨⟨ζ, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero M0) (hz ▸ isAlgebraic_one))⟩, rfl⟩
  have e : ∀ (x : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ) (P : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℤ), aeval (fun o : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) => o.elim ζ x) P =
      aeval x (aeval (fun o : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) => o.elim (C z) X) P) := fun x P => Eq.trans (congrArg (aeval · P)
    (funext (Option.rec ((aeval_C x z).trans int_mv_polynomial_eval).symm fun i => (aeval_X (R := F.algebraic_closure_Q_galois_stabilizer_arithmetic) x i).symm)))
      (comp_aeval_apply _ (aeval (R := F.algebraic_closure_Q_galois_stabilizer_arithmetic) x).toRingHom.toIntAlgHom P).symm
  exact ⟨𝓔, fun P h => (c1 P h).1.mono square_cubic_bound (pow_le_pow_right₀ one_le_two square_cubic_bound), fun τ a b P h => (e _ P).trans (a_le_t_minus_invR_times_J_with_Q _
    ((e _ P).symm.trans (c1 P h).2) τ a b), fun x h => box_scalar_multiple x fun P h' => c2 _ h P (box_power p a1 a2 P h')⟩

end approximation_growth_bounds.Q
