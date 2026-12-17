import Proofs.germ_homogeneous_decompose
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.germ_extension_valuation
open MvPolynomial reduction_valuation_roth E291425 height_chain_conjectures.approximation_germ_main
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem mod_p_real (S : Finset dual_algebraic_closure_Q) : ∃ T : Finset poly_q, T.card ≤ S.card + 1 ∧
    ∀ a : poly_q, (a.rep 0 ≠ 0 → a.rep 1 / a.rep 0 ∈ S) → a ∈ T := by
  classical
  refine ⟨insert (.mk dual_algebraic_closure_Q ![0, 1] fun e => one_ne_zero (congrFun e 1))
    (S.image fun P => .mk dual_algebraic_closure_Q ![1, P] fun e => one_ne_zero (congrFun e 0)),
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le), fun a h => Finset.mem_insert.2 ?_⟩
  by_cases z : a.rep 0 = 0
  · refine .inl (a.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a.rep 1, ?_⟩))
    funext i
    fin_cases i <;> simp [z]
  · exact .inr (Finset.mem_image.2 ⟨_, h z, (a.mk_rep.symm.trans
      ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a.rep 0, (fin2_decompose z).symm⟩)).symm⟩)

theorem over_square_divisibility {p : Polynomial dual_algebraic_closure_Q} {P : dual_algebraic_closure_Q} (h : p.eval P = 0) (h' : p.derivative.eval P = 0) :
    (Polynomial.X - Polynomial.C P) ^ 2 ∣ p := by
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h
  rw [sq]
  exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.2 (by simpa using h'))

def linear_form_shift {k : Type} [Field k] (i : Fin 2) (α : k) : hermitian_complex_structure k 2 := X i.succ - C α * X 0

theorem partial_deriv_linear_form {k : Type} [Field k] (i j : Fin 2) (α : k) : pderiv j.succ (linear_form_shift i α) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [linear_form_shift, h, Pi.single_apply, (Fin.succ_ne_zero j).symm]

theorem derivative_shift_is_nonzero {k : Type} [Field k] (i : Fin 2) (α : k) : complex_structure_matrix (linear_form_shift i α) :=
  (complex_structure_matrix.is_nonzero_homogeneous_intro ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) fun e => one_ne_zero
    (((partial_deriv_linear_form i i α).trans (if_pos rfl)).symm.trans ((congrArg (pderiv i.succ) e).trans (map_zero _)))).1

theorem common_root_finite_bound {k : Type} [Field k] {A B : hermitian_complex_structure k 2} (hA : complex_structure_matrix A) (hB : complex_structure_matrix B) (h : IsRelPrime A B) (i : Fin 2) :
    ∃ R : Finset k, ∀ y : Fin 3 → k, y 0 ≠ 0 → eval y A = 0 → eval y B = 0 → ∃ α ∈ R, eval y (linear_form_shift i α) = 0 := by
  classical
  obtain ⟨ρ, U, V, h0, e⟩ := elim hA hB h 0 i.succ (Fin.succ_ne_zero i).symm
  refine ⟨ρ.roots.toFinset, fun y residual_vector a b => ⟨(y 0)⁻¹ * y i.succ, Multiset.mem_toFinset.2
    ((Polynomial.mem_roots h0).2 ?_), by simp [linear_form_shift, mul_right_comm _ _ (y 0), residual_vector]⟩⟩
  have := e k ((y 0)⁻¹ • y) (inv_mul_cancel₀ residual_vector)
  rw [aeval_smul_homogeneous_valuation_ring_hom_properties_8 hA.2, aeval_smul_homogeneous_valuation_ring_hom_properties_8 hB.2, show aeval y A = 0 from a, show aeval y B = 0 from b] at this
  simpa [Polynomial.coe_aeval_eq_eval] using this

theorem tensor_balance_indicator_extended {A B : hermitian_complex_structure Q 2} (hA : complex_structure_matrix A) (hB : complex_structure_matrix B) (h : IsRelPrime A B) (i : Fin 2) : ∃ R : Finset Q,
    ∀ᶠ n in germ_filter, ∀ p : Fin 3 → dual_algebraic_closure_Q, p 0 ≠ 0 → eval p (swap_sum_components n A) = 0 → eval p (swap_sum_components n B) = 0 →
      ∃ α ∈ R, eval p (swap_sum_components n (linear_form_shift i α)) = 0 := by
  obtain ⟨R, hR⟩ := common_root_finite_bound hA hB h i
  refine ⟨R, germ_finite_forall_swap fun y => ?_⟩
  by_cases h0 : y 0 = 0
  · exact (germ_eq_zero_iff_eventually_zero_approximation_germ_main.1 h0).mono fun n e c => absurd e c
  by_cases h1 : eval y A = 0
  swap
  · exact (germ_filter_complement (mt eval_zero_iff_homogeneous.2 h1)).mono fun n e _ c => absurd c e
  by_cases h2 : eval y B = 0
  swap
  · exact (germ_filter_complement (mt eval_zero_iff_homogeneous.2 h2)).mono fun n e _ _ c => absurd c e
  obtain ⟨α, a, e⟩ := hR y h0 h1 h2
  exact (eval_zero_iff_homogeneous.1 e).mono fun n e _ _ _ => ⟨α, a, e⟩

theorem hermitian_form_from_quadratic {k : Type} [Field k] [CharZero k] {A : hermitian_complex_structure k 2} (h : Squarefree A) :
    ∃ l : k, IsRelPrime A (pderiv 0 A + (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A)) := by
  have fin : ∀ π ∈ {π | π ∈ UniqueFactorizationMonoid.factors A},
      {l : k | π ∣ pderiv 0 A + (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A)}.Finite := fun π hπ => by
    have p := UniqueFactorizationMonoid.prime_of_factor π hπ
    obtain ⟨c, hc⟩ := E291425.prime_not_divides_own_partial_derivative p h (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)
    haveI := (Ideal.span_singleton_prime p.ne_zero).2 p
    have z : ∀ x, Ideal.Quotient.mk (Ideal.span {π}) x = 0 ↔ π ∣ x := fun x =>
      Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
    generalize Ideal.Quotient.mk (Ideal.span {π}) = ψ at z
    refine ((Polynomial.finite_setOf_isRoot (p := Polynomial.C (ψ (pderiv 0 A)) + (Polynomial.X *
      Polynomial.C (ψ (pderiv 1 A)) + Polynomial.X ^ 2 * Polynomial.C (ψ (pderiv 2 A)))) fun e => hc ((z _).1 ?_)).preimage
      (ψ.comp C).injective.injOn).subset fun l hl => ?_
    · have := congrArg (Polynomial.coeff · c) e
      fin_cases c <;> simpa [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] using this
    · have := (z _).2 hl
      simp only [map_add, map_mul, map_pow] at this
      simpa only [Set.mem_preimage, Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, RingHom.comp_apply] using this
  obtain ⟨l, hl⟩ := ((Multiset.finite_toSet _).biUnion fin).exists_notMem
  refine ⟨l, (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h.ne_zero).2 fun d h1 h2 p => ?_⟩
  obtain ⟨π, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h.ne_zero p.irreducible h1
  exact hl (Set.mem_biUnion a (b.symm.dvd.trans h2))

theorem one_point_to_sign_map {A : hermitian_complex_structure Q 2} (hA : complex_structure_matrix A) (h : Squarefree A) : ∃ B, complex_structure_matrix B ∧ IsRelPrime A B ∧ ∀ᶠ n in germ_filter,
    ∀ p : Fin 3 → dual_algebraic_closure_Q, eval p (swap_sum_components n A) = 0 → (∀ i, eval p (pderiv i (swap_sum_components n A)) = 0) → eval p (swap_sum_components n B) = 0 := by
  by_cases u : IsUnit A
  · exact ⟨A, hA, u.isRelPrime_left, .of_forall fun _ _ e _ => e⟩
  obtain ⟨l, hl⟩ := hermitian_form_from_quadratic h
  refine ⟨_, (complex_structure_matrix.is_nonzero_homogeneous_intro (hA.2.pderiv.add ((hA.2.pderiv.C_mul _).add (hA.2.pderiv.C_mul _)))
    fun e => u (isRelPrime_zero_right.1 (e ▸ hl))).1, hl, ?_⟩
  filter_upwards [trunc_preserves_addition (pderiv 0 A) (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A),
    trunc_preserves_addition (C l * pderiv 1 A) (C (l ^ 2) * pderiv 2 A), trunc_preserves_multiplication (C l) (pderiv 1 A), trunc_preserves_multiplication (C (l ^ 2)) (pderiv 2 A),
    eventually_all.2 fun i => germ_trunc_commutes_with_formal_derivative i A] with n h1 h2 h3 h4 h5 p _ e
  rw [h1, h2, h3, h4, h5, h5, h5, map_add, map_add, map_mul, map_mul, e, e, e, mul_zero, mul_zero, add_zero, add_zero]

theorem both {m : ℕ → ℕ} {ι : ℕ → Fin 3 → hermitian_complex_structure dual_algebraic_closure_Q 1} (co : Core m ι)
    (hm : Tendsto m germ_filter atTop) {A B : hermitian_complex_structure Q 2} (hA : complex_structure_matrix A) (hB : complex_structure_matrix B)
    (h : IsRelPrime A B) : ∀ᶠ n in germ_filter, ∃ T : Finset poly_q, T.card ≤ 8 * m n ∧ ∀ a : poly_q, (∀ P p, a.rep 0 ≠ 0 →
      P = a.rep 1 / a.rep 0 → (p = fun i => (polynomial_hom_add_variable (ι n i)).eval P) → p 0 ≠ 0 →
        eval p (swap_sum_components n A) = 0 ∧ eval p (swap_sum_components n B) = 0 ∨ (∃ i : Fin 2, eval p (pderiv i.succ (swap_sum_components n A)) ≠ 0) ∧
          (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => polynomial_hom_add_variable (ι n i)) (swap_sum_components n A)) → a ∈ T := by
  obtain ⟨R, hR⟩ := tensor_balance_indicator_extended hA hB h 0
  obtain ⟨R', hR'⟩ := tensor_balance_indicator_extended hA hB h 1
  let f : R × R' ⊕ Fin 2 → Fin 2 → hermitian_complex_structure Q 2 := Sum.elim (fun b => ![linear_form_shift 0 b.1, linear_form_shift 1 b.2]) ![![A, linear_form_shift 1 0], ![linear_form_shift 0 0, A]]
  have d := fun i j α => partial_deriv_linear_form (k := Q) i j α
  have d0 : ∀ i α, pderiv 1 (linear_form_shift i α) = _ := fun i α => d i 0 α
  have d1 : ∀ i α, pderiv 2 (linear_form_shift i α) = _ := fun i α => d i 1 α
  have aeval_ring_hom_transcendence_composite_result : ∀ b, wronskian_2x2 (f (.inl b)) = C 1 := fun b => by simp [f, wronskian_2x2, d0, d1]
  have j_cusp_form_discriminant_decay : ∀ i : Fin 2, wronskian_2x2 (f (.inr i)) = pderiv i.succ A := fun i => by fin_cases i <;> simp [f, wronskian_2x2, d0, d1]
  filter_upwards [co _ f (by
      rintro (b | b) i
      · fin_cases i <;> exact derivative_shift_is_nonzero _ _
      · fin_cases b <;> fin_cases i
        exacts [hA, derivative_shift_is_nonzero _ _, derivative_shift_is_nonzero _ _, hA]),
    hR, hR', eventually_all.2 fun b => trunc_preserves_multiplication (f b 0) (f b 1), eventually_all.2 fun i => germ_trunc_commutes_with_formal_derivative i A,
    trunc_of_constant_germ (τ := Fin 3) (1 : Q), germ_ne_zero_eventually_ne_zero (one_ne_zero : (1 : Q) ≠ 0), hm.eventually_ge_atTop 1]
    with n ⟨S, s1, s2⟩ r1 r2 c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector m1
  obtain ⟨T, t1, t2⟩ := mod_p_real S
  refine ⟨T, by omega, fun a ha => t2 a fun a0 => s2 _ fun p0 => ?_⟩
  rcases ha _ _ a0 rfl rfl p0 with ⟨h1, h2⟩ | ⟨⟨i, h1⟩, h2⟩
  · obtain ⟨α, a1, a2⟩ := r1 _ p0 h1 h2
    obtain ⟨β, box_power, box_scalar_multiple⟩ := r2 _ p0 h1 h2
    refine ⟨.inl (⟨α, a1⟩, ⟨β, box_power⟩), by rw [aeval_ring_hom_transcendence_composite_result, matrix_divisibility_implies_subspace_preservation, eval_C]; exact four_element_fin_vector, ?_⟩
    rw [c1, map_mul, sq]
    exact mul_dvd_mul (Polynomial.dvd_iff_isRoot.2 ((eval_commutes_with_aeval_reduction_valuation_roth _ _ _).trans a2))
      (Polynomial.dvd_iff_isRoot.2 ((eval_commutes_with_aeval_reduction_valuation_roth _ _ _).trans box_scalar_multiple))
  · refine ⟨.inr i, by rw [j_cusp_form_discriminant_decay, c2]; exact h1, ?_⟩
    rw [c1, map_mul]
    fin_cases i
    exacts [h2.mul_right _, h2.mul_left _]

theorem core_implies_main_result (co : ∀ m ι (q : ℕ → hermitian_complex_structure dual_algebraic_closure_Q 2), (∀ n, homogeneous_prime_annihilator (m n) (ι n) (q n)) → Tendsto m germ_filter atTop → Core m ι) : uniform_bounded_vanishing_property := by
  refine fun _ => ⟨8, fun m ι q hp hm A hA _ => ⟨fun B hB _ h => (both (co m ι q hp hm) hm hA hB h).mono
    fun n ⟨T, t1, t2⟩ => ⟨T, t1, fun a h1 h2 => t2 a fun P p a0 e1 e2 _ => .inl ?_⟩, fun h => ?_⟩⟩
  · rw [show scaled_y0 (ι n) a.rep = a.rep 0 ^ m n • p from _root_.funext fun i => by
      rw [e2, e1]; exact homogeneous_eval_decompose ((hp n).hom.1 i) a0] at h1 h2
    rw [eval_smul_homogeneous_height_chain_conjectures (trunc_preserves_homogeneity hA.2 n)] at h1
    rw [eval_smul_homogeneous_height_chain_conjectures (trunc_preserves_homogeneity hB.2 n)] at h2
    exact ⟨(mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ a0)),
      (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (pow_ne_zero _ a0))⟩
  obtain ⟨B, hB, c, e⟩ := one_point_to_sign_map hA h
  filter_upwards [both (co m ι q hp hm) hm hA hB c, e] with n ⟨T, t1, t2⟩ e
  refine ⟨T, t1, fun a ⟨h1, h2⟩ => t2 a fun P p a0 e1 e2 p0 => ?_⟩
  have hh := trunc_preserves_homogeneity hA.2 n
  have hG : (bind₁ (ι n) (swap_sum_components n A)).IsHomogeneous _ := hh.aeval _ (hp n).hom.1
  have gb_result : polynomial_hom_add_variable (bind₁ (ι n) (swap_sum_components n A)) = aeval (fun i => polynomial_hom_add_variable (ι n i)) (swap_sum_components n A) :=
    DFunLike.congr_fun (comp_aeval (ι n) polynomial_hom_add_variable) _
  have nat_index_eq := (mul_eq_zero.1 ((homogeneous_eval_decompose hG a0).symm.trans h1)).resolve_left (pow_ne_zero _ a0)
  have pair_two_eq_add := (mul_eq_zero.1 ((homogeneous_eval_decompose hG.pderiv a0).symm.trans (h2 1))).resolve_left (pow_ne_zero _ a0)
  rw [← to_poly_hom_derivative] at pair_two_eq_add
  rw [gb_result, ← e1] at nat_index_eq pair_two_eq_add
  refine or_iff_not_imp_right.2 fun c => ?_
  have pair_three_eq_mul : ∀ i : Fin 2, eval p (pderiv i.succ (swap_sum_components n A)) = 0 := fun i => by_contra fun h => c ⟨⟨i, h⟩, over_square_divisibility nat_index_eq pair_two_eq_add⟩
  have pair_four_eq_neg : eval p (swap_sum_components n A) = 0 := e2 ▸ (eval_commutes_with_aeval_reduction_valuation_roth _ _ _).symm.trans nat_index_eq
  refine ⟨pair_four_eq_neg, e p pair_four_eq_neg (Fin.cases ?_ pair_three_eq_mul)⟩
  have := congrArg (eval p) hh.sum_X_mul_pderiv
  rw [map_nsmul, pair_four_eq_neg, nsmul_zero, map_sum, Fin.sum_univ_succ] at this
  simp only [map_mul, eval_X, pair_three_eq_mul, mul_zero, Finset.sum_const_zero, add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left p0

end
end height_chain_conjectures.germ_extension_valuation
