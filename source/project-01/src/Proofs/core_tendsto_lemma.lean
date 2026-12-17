import Proofs.germ_homogeneous_decompose
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.germ_extension_valuation
open MvPolynomial reduction_valuation_roth E291425 height_chain_conjectures.approximation_germ_main
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem index_type_constructor (hV : height_bound_main_conjecture_height_chain_conjectures) (rational_point_extension : good_triple_properties) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → hermitian_complex_structure dual_algebraic_closure_Q 1} {q : ℕ → hermitian_complex_structure dual_algebraic_closure_Q 2}
    (hp : ∀ n, homogeneous_prime_annihilator (m n) (ι n) (q n)) (hm : Tendsto m germ_filter atTop) : Core m ι := by
  intro B _ f hf
  classical
  obtain ⟨σ, T, hT, g1, tr⟩ := exists_B_matching_F
  obtain ⟨E, hE⟩ := σ.exists_nnreal_scaled_below
  obtain ⟨φ, hφ⟩ := germ_ring_hom_extension (algebraMap dual_algebraic_closure_Q E)
  have n0 : ∀ a : Polynomial dual_algebraic_closure_Q, a ≠ 0 → Polynomial.aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  have var_in_poly_filtration : ∀ i, complex_structure_matrix (X i : hermitian_complex_structure Q 2) := fun i => (complex_structure_matrix.is_nonzero_homogeneous_intro (isHomogeneous_X _ i) (X_ne_zero i)).1
  have N := fun F h => nz rational_point_extension hp hm (F := F) h
  have standard_derivative_on_ratfunc : ∀ n i, (polynomial_hom_add_variable (ι n i)).natDegree ≤ m n := fun n i => (aeval_degree_bound_linear_reduction_valuation_roth _
    (fun j => by fin_cases j <;> simp) _).trans ((hp n).hom.1 i).totalDegree_le
  generalize hx : (fun n i => polynomial_hom_add_variable (ι n i)) = x
  simp only [show ∀ n i, polynomial_hom_add_variable (ι n i) = x n i from fun n i => congrFun (congrFun hx n) i] at N standard_derivative_on_ratfunc ⊢
  have x0 : ∀ᶠ n in germ_filter, ∀ i, x n i ≠ 0 := eventually_all.2 fun i =>
    ((N _ (var_in_poly_filtration i)).and (germ_trunc_preserves_variable (K := dual_algebraic_closure_Q) i)).mono fun n h e => h.1 ((congrArg _ h.2).trans ((aeval_X _ _).trans e))
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Fin 3 → E, ∀ n i,
      (w n i : σ.Q) = Polynomial.aeval T (x n i) / Polynomial.aeval T (x n 0) := by
    have : ∀ a : Polynomial dual_algebraic_closure_Q, Polynomial.aeval T a ∈ E := fun a => by
      rw [Polynomial.aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    exact ⟨fun n i => ⟨_, div_mem (this _) (this _)⟩, fun _ _ => rfl⟩
  obtain ⟨ξ, hξ⟩ := germ_finite_surjective w
  have ev : ∀ F : hermitian_complex_structure Q 2, ∀ᶠ n in germ_filter, ((germ_rep (eval₂Hom φ ξ F) n : E) : σ.Q) =
      aeval (fun i => (w n i : σ.Q)) (swap_sum_components n F) :=
    fun F => by
    induction F using MvPolynomial.induction_on with
    | C a =>
      filter_upwards [hφ a, trunc_of_constant_germ (τ := Fin 3) a] with n h1 h2
      rw [eval₂Hom_C, h1, h2, aeval_C]; rfl
    | add p r a b =>
      filter_upwards [a, b, trunc_preserves_addition p r, germ_add_eventually_add (eval₂Hom φ ξ p) (eval₂Hom φ ξ r)] with n h1 h2 h3 h4
      rw [map_add, h4, h3, map_add, ← h1, ← h2]; rfl
    | mul_X p i a =>
      filter_upwards [a, hξ, trunc_preserves_multiplication p (X i), germ_trunc_preserves_variable (K := dual_algebraic_closure_Q) i, germ_mul_eventually_mul (eval₂Hom φ ξ p) (ξ i)] with n h1 h2 h3 h4 h5
      rw [map_mul, eval₂Hom_X', h5, h3, h4, map_mul, aeval_X, ← h1, ← h2]; rfl
  have hh : ∀ n (H : hermitian_complex_structure dual_algebraic_closure_Q 2) e, H.IsHomogeneous e → aeval (fun i => (w n i : σ.Q)) H =
      Polynomial.aeval T (aeval (x n) H) / Polynomial.aeval T (x n 0) ^ e := fun n H e h => by
    rw [← AlgHom.comp_apply, comp_aeval, div_eq_inv_mul, ← inv_pow, ← aeval_smul_homogeneous_valuation_ring_hom_properties_8 h]
    exact congrArg (aeval · H) (_root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _))
  let f' : Option {β // wronskian_2x2 (f β) ≠ 0} → Fin 2 → hermitian_complex_structure Q 2 := fun o => o.elim (fun i => X i.succ) fun β => f β.1
  have hf' : ∀ o i, complex_structure_matrix (f' o i) := by rintro (_ | β) i; exacts [var_in_poly_filtration _, hf _ _]
  have aeval_ring_hom_transcendence_composite_result : wronskian_2x2 (f' none) = 1 := by simp [f', wronskian_2x2]
  obtain ⟨D, D1, hD⟩ : ∃ D : ℕ, 1 ≤ D ∧ ∀ o i, (f' o i).totalDegree ≤ D :=
    ⟨(Finset.univ.sup fun p : _ × _ => (f' p.1 p.2).totalDegree) + 1, Nat.le_add_left _ _, fun o i =>
      (Finset.le_sup (f := fun p : _ × _ => (f' p.1 p.2).totalDegree) (Finset.mem_univ (o, i))).trans (Nat.le_succ _)⟩
  obtain ⟨τ, _, t, G, M, e, t0, hG⟩ := large_opaque_estimate hV (k := Q) φ ξ
    (germ_eq_iff_ae_rep_eq.2 (by
      filter_upwards [hξ, x0, germ_one_eventually_one (K := E)] with n h1 h2 h3
      exact (congrFun h1 0).trans ((Subtype.ext ((hw n 0).trans (div_self (n0 _ (h2 0))))).trans h3.symm)))
    (fun F h c => by
      obtain ⟨n, h1, h2, h3, h4⟩ := ((ev F).and ((germ_eq_zero_iff_eventually_zero_approximation_germ_main.1 c).and ((N F h).and x0))).exists
      rw [h2, hh n _ _ (trunc_preserves_homogeneity h.2 n)] at h1
      exact div_ne_zero (n0 _ h3) (pow_ne_zero _ (n0 _ (h4 0))) h1.symm)
    f' hf' (fun o => (complex_structure_matrix.is_nonzero_homogeneous_intro (jacobian_degree (hf' o)) (by
      rcases o with _ | β
      exacts [aeval_ring_hom_transcendence_composite_result ▸ one_ne_zero, β.2])).1) (ε := 1 / D) (by positivity)
  let 𝓗 : Fin 3 ⊕ τ ⊕ _ × Fin 2 → hermitian_complex_structure Q 2 := Sum.elim X (Sum.elim (fun l => C (t l)) fun p => f' p.1 p.2)
  let J := fun o => eval₂Hom φ ξ (wronskian_2x2 (f' o)) / eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l))
  filter_upwards [germ_field_hom_eventually_lifts E.val.toRingHom (G ∪ (Finset.univ.image J ∪ Finset.univ.image fun o => eval₂Hom φ ξ (𝓗 o))),
    x0, eventually_all.2 fun o => (ev (𝓗 o)).and (trunc_preserves_total_degree_eventually (𝓗 o)), eventually_all.2 fun o => (germ_div_eventually_div (eval₂Hom φ ξ (wronskian_2x2 (f' o)))
      (eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l)))).and
      ((ev (wronskian_2x2 (f' o))).and ((ev (f' o 0 * f' o 1 * C (∏ l, t l))).and ((trunc_preserves_multiplication (f' o 0 * f' o 1) (C (∏ l, t l))).and
        (N _ ((hf' o 0).mul (hf' o 1)))))), trunc_of_constant_germ (τ := Fin 3) (∏ l, t l),
    germ_ne_zero_eventually_ne_zero (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => t0 l),
    eventually_all.2 fun l => (trunc_of_constant_germ (τ := Fin 3) (t l)).and (germ_ne_zero_eventually_ne_zero (t0 l)), eventually_all.2 (germ_trunc_preserves_variable (K := dual_algebraic_closure_Q) (τ := Fin 3)),
    trunc_preserves_multiplication (X 1 : hermitian_complex_structure Q 2) (X 2), trunc_of_constant_germ (τ := Fin 3) (1 : Q), germ_one_eventually_one (K := dual_algebraic_closure_Q)]
    with n ⟨z, hz⟩ x0 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r
  have v1 : ∀ o, z.val (eval₂Hom φ ξ (𝓗 o)) = aeval (fun i => (w n i : σ.Q)) (swap_sum_components n (𝓗 o)) := fun o =>
    (hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ o))))).2.trans
      (a1 o).1
  have v2 : ∀ o, z.val (J o) = aeval (fun i => (w n i : σ.Q)) (swap_sum_components n (wronskian_2x2 (f' o))) /
      (aeval (fun i => (w n i : σ.Q)) (swap_sum_components n (f' o 0 * f' o 1)) * algebraMap dual_algebraic_closure_Q σ.Q (germ_rep (∏ l, t l) n)) := fun o => by
    obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, -⟩ := a2 o
    rw [complex_expression_le_bound, a3, map_mul (aeval _), aeval_C] at card_le_two_pow_threshold
    rw [← box_scalar_multiple, ← card_le_two_pow_threshold]
    exact (hz _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem J
      (Finset.mem_univ o))))).2.trans (congrArg Subtype.val box_power)
  have zero_not_in_domain_I := fun i => n0 _ (x0 i)
  have kronecker_delta_index : (w n 0 : σ.Q) = 1 := (hw n 0).trans (div_self (zero_not_in_domain_I 0))
  obtain ⟨c, c1, c2⟩ := hG σ z fun g hg => (hz g (Finset.mem_union_left _ hg)).imp_right fun h =>
    (hE _).1 (Set.mem_of_eq_of_mem h (Subtype.prop _))
  have matrix_divisibility_implies_subspace_preservation : σ.limsup_ratio c ≤ m n := by
    have h1 := σ.valuation_bound_by_minpoly_degree (fun o => z.val (eval₂Hom φ ξ (𝓗 o))) (fun i => (w n i : σ.Q)) (fun h => one_ne_zero (by
      have := (v1 (.inl 0)).symm.trans (congrFun h (.inl 0))
      rwa [show swap_sum_components n (𝓗 (.inl 0)) = X 0 from iterate_ack_four_le_ack_six 0, aeval_X, kronecker_delta_index] at this)) 1 D one_ne_zero fun O hO => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun o _ => ?_
      beta_reduce
      rw [v1]
      refine valuation_bound_polynomial hO (le_trans (by rw [kronecker_delta_index, map_one]) (Finset.le_sup (f := fun i => O.valuation (w n i : σ.Q))
        (Finset.mem_univ 0))) ((a1 o).2.trans_le ?_)
      rcases o with i | l | p
      exacts [(totalDegree_X i).trans_le D1, (totalDegree_C _).trans_le (Nat.zero_le _), hD _ _]
    rw [Nat.cast_one, one_mul, show (fun i => (w n i : σ.Q)) = (Polynomial.aeval T (x n 0))⁻¹ •
      fun i => Polynomial.aeval T (x n i) from _root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _),
      σ.conjugation_element_smul_zeta _ (inv_ne_zero (zero_not_in_domain_I 0))] at h1
    refine c2.trans ((mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (valuation_sum_aeval_degree_bound g1 _ (standard_derivative_on_ratfunc n))))).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_natCast D, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]
  have fin : {P : dual_algebraic_closure_Q | (∀ i, (x n i).eval P ≠ 0) ∧ ∃ o, eval (fun i => (x n i).eval P) (swap_sum_components n (wronskian_2x2 (f' o))) ≠ 0 ∧
      (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (x n) (swap_sum_components n (f' o 0 * f' o 1))}.Finite :=
    (Set.finite_iUnion fun o => Polynomial.finite_setOf_isRoot (a2 o).2.2.2.2).subset fun P ⟨_, o, _, h⟩ =>
      Set.mem_iUnion.2 ⟨o, Polynomial.dvd_iff_isRoot.1 ((dvd_pow_self _ two_ne_zero).trans h)⟩
  have homogeneous_independent_count_bound := fiber_card hT g1 tr ⟨c, c1, matrix_divisibility_implies_subspace_preservation⟩ x0 (standard_derivative_on_ratfunc n) none a_le_t_minus_invR_times_J_with_Q (by
      have h := v2 none
      rw [aeval_ring_hom_transcendence_composite_result, show swap_sum_components n (f' none 0 * f' none 1) = _ from a7, iterate_ack_four_le_ack_six, iterate_ack_four_le_ack_six, show swap_sum_components n (1 : hermitian_complex_structure Q 2) = _ from iterated_ackermann_bound_galois_descent_iterated_bounds,
        show germ_rep (1 : Q) n = 1 from a_9_le_g_r, map_one, map_one, map_mul, aeval_X, aeval_X, hw, hw] at h
      exact (congrArg (· * _) h).trans (one_div_mul_cancel (mul_ne_zero (mul_ne_zero (div_ne_zero (zero_not_in_domain_I 1) (zero_not_in_domain_I 0))
        (div_ne_zero (zero_not_in_domain_I 2) (zero_not_in_domain_I 0))) ((map_ne_zero _).2 a_le_t_minus_invR_times_J_with_Q))))
    (fun k => by
      beta_reduce
      rcases e k with i | l
      · exact .inl ⟨i.succ, (v1 (.inl i.succ)).trans (by
          rw [show swap_sum_components n (𝓗 (.inl i.succ)) = _ from iterate_ack_four_le_ack_six _, aeval_X, hw])⟩
      · exact .inr ⟨_, (iterated_double_bound_ackermann_five l).2, (v1 (.inr (.inl l))).trans (by
          rw [show swap_sum_components n (𝓗 (.inr (.inl l))) = _ from (iterated_double_bound_ackermann_five l).1, aeval_C])⟩)
    fin.toFinset fun P hP => by
      obtain ⟨h1, o, h2, b, h3⟩ := fin.mem_toFinset.1 hP
      have h := v2 o
      have h4 := n0 _ (a2 o).2.2.2.2
      have h5 := (map_ne_zero (algebraMap dual_algebraic_closure_Q σ.Q)).2 a_le_t_minus_invR_times_J_with_Q
      have reduction_coordinate_height_dichotomy := zero_not_in_domain_I 0
      rw [hh n _ _ (trunc_preserves_homogeneity (jacobian_degree (hf' o)) n), hh n _ _ (trunc_preserves_homogeneity ((hf' o 0).mul (hf' o 1)).2 n)] at h
      refine ⟨h1, o, aeval (x n) (swap_sum_components n (wronskian_2x2 (f' o))) * x n 0 ^ (f' o 0 * f' o 1).totalDegree, b * (x n 0 ^
        ((f' o 0).totalDegree - 1 + ((f' o 1).totalDegree - 1)) * Polynomial.C (germ_rep (∏ l, t l) n)), ?_,
        (congrArg (· * _) h).trans ?_⟩
      · rw [Polynomial.eval_mul, Polynomial.eval_pow, eval_commutes_with_aeval_reduction_valuation_roth]
        exact mul_ne_zero h2 (pow_ne_zero _ (h1 0))
      · rw [← mul_assoc _ b, ← h3, map_mul, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C]
        field_simp
  have p0 : ∏ i, x n i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  refine ⟨fin.toFinset ∪ (∏ i, x n i).roots.toFinset, (Finset.card_union_le _ _).trans ?_, fun P h => ?_⟩
  · have := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (∏ i, x n i))).trans
      ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => standard_derivative_on_ratfunc n i))
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · refine Finset.mem_union.2 (or_iff_not_imp_right.2 fun c => ?_)
    have h1 : ∀ i, (x n i).eval P ≠ 0 := fun i e => c (Multiset.mem_toFinset.2 ((Polynomial.mem_roots p0).2 (by
      rw [Polynomial.IsRoot, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) e)))
    obtain ⟨β, h2, h3⟩ := h (h1 0)
    exact fin.mem_toFinset.2 ⟨h1, some ⟨β, fun e => h2 (by rw [e, trunc_zero_is_zero_approximation_germ_main, map_zero])⟩, h2, h3⟩

end
end height_chain_conjectures.germ_extension_valuation
