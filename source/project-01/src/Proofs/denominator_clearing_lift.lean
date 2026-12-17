import Proofs.diophantine_implication_chains
import Proofs.evaluation_ring_hom_props
import Proofs.log_height_evaluation
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Height IntermediateField
namespace ideal_saturation_main_theorems.D

namespace lie_adjoint_and_bilinear_forms
variable {E K F ι : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Field F]

theorem clear {x : ι → E} (t : adjoin ℚ (Set.range x) = ⊤) (T : Finset E) : ∃ (u : MvPolynomial ι ℚ) (n : E → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ ∀ g ∈ T, aeval x u * g = aeval x (n g) := by
  classical
  choose p q n e using log_height_evaluation_bounds.isomorphic_extension_criterion t
  refine ⟨∏ w ∈ T, q w, fun w => (∏ w ∈ T.erase w, q w) * p w, by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => n w, fun w hw => ?_⟩
  rw [← Finset.prod_erase_mul T q hw, map_mul, map_mul, mul_assoc, e]

theorem lift {x : ι → E} {y : ι → K} {u : MvPolynomial ι ℚ} (s : weight_data_structure_analytic_structural_axioms x y) (n : aeval y u ≠ 0) {B : Subalgebra ℚ K} {ev : K → F}
    (h : is_ring_hom_extension B ev) (d : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0) : ∃ (A : Subalgebra ℚ E) (e : E → F), is_ring_hom_extension A e ∧
      (∀ (g : E) (P : MvPolynomial ι ℚ) (v : K), aeval x u * g = aeval x P → aeval y P = aeval y u * v → v ∈ B → g ∈ A ∧ e g = ev v) ∧
      ∀ (g : E) (P P' : MvPolynomial ι ℚ), aeval x u * g = aeval x P → aeval x u * g⁻¹ = aeval x P' → g ∈ A ∨ g⁻¹ ∈ A ∧ e g⁻¹ = 0 := by
  have k : ∃ φ : log_height_evaluation_bounds.implies_loc x u →+* K, ∀ a : log_height_evaluation_bounds.implies_loc x u, log_height_evaluation_bounds.ev x y a = φ a := ⟨log_height_evaluation_bounds.hom s n, fun _ => rfl⟩
  obtain ⟨A, m, i⟩ := comp h k
  have l : ∀ (g : E) (P : MvPolynomial ι ℚ), aeval x u * g = aeval x P → g ∈ log_height_evaluation_bounds.implies_loc x u := fun g P e => ⟨P, 1, by rwa [pow_one]⟩
  refine ⟨A, _, i, fun g P v e f b => ?_, fun g P P' e e' => ?_⟩
  · have o : log_height_evaluation_bounds.ev x y g = v := log_height_evaluation_bounds.ev_eq_z s ⟨P, u, n, e, f.symm⟩
    exact ⟨(m g).2 ⟨l g P e, by rwa [o]⟩, congrArg ev o⟩
  · have o := ev_inv k (l g P e) (l _ P' e')
    exact (d (log_height_evaluation_bounds.ev x y g)).imp (fun b => (m g).2 ⟨l g P e, b⟩) fun b =>
      ⟨(m _).2 ⟨l _ P' e', by rw [o]; exact b.1⟩, (congrArg ev o).trans b.2⟩

end lie_adjoint_and_bilinear_forms

open lie_adjoint_and_bilinear_forms in
theorem chained_transcendence_implication : base_hypotheses_bundle → finite_set_height_bound_main_implication_chain_4 → transcendence_basis_height_finiteness → transcendence_criterion_statement := by
  intro _ log_house no E ι _ _ _ s p x ψ τ t weighted_root_sum K _ _ T fg
  classical
  obtain ⟨r, q, b, tb, no⟩ := no K fg
  obtain ⟨T₀, T₁, c, l₀, weighted_root_sum⟩ := weighted_root_sum r
  obtain ⟨T', c', s', τ', l', h_obtained_3, h'⟩ := log_house E p τ T₀ l₀
  obtain ⟨U, d, sU, -, -, d0, hU⟩ := log_house K q b T fun z _ => tb.isAlgebraic_field.isAlgebraic z
  obtain ⟨u, n, u0, hn⟩ := clear t (T' ∪ (T₁ ∪ T₁.image (·⁻¹)))
  obtain ⟨z, zeta_eval_triple, int_matrix_to_rat_integer_matrix_properties, root_in_subfield⟩ : ∃ z : Fin p ⊕ Fin T'.card → E, (∀ a, z (.inl a) = τ a) ∧ (∀ i, z i ∈ T') ∧ ∀ g ∈ T', ∃ i, z i = g :=
    ⟨Sum.elim τ fun i => T'.equivFin.symm i, fun _ => rfl, Sum.rec τ' fun i => (T'.equivFin.symm i).2,
      fun g m => ⟨.inr (T'.equivFin ⟨g, m⟩), congrArg Subtype.val (T'.equivFin.symm_apply_apply ⟨g, m⟩)⟩⟩
  have integer_matrix_norm_bound : ∀ i, aeval x u * z i = aeval x (n (z i)) := fun i => hn _ (Finset.mem_union_left _ (int_matrix_to_rat_integer_matrix_properties i))
  refine ⟨T'.card, u, fun i => n (z i), u0, fun a => by rw [← integer_matrix_norm_bound, zeta_eval_triple], fun i => by
    rw [← integer_matrix_norm_bound, mul_div_cancel_left₀ _ u0]; exact l' _ (int_matrix_to_rat_integer_matrix_properties i), ?_⟩
  refine Set.Finite.of_injOn (f := fun v => Sum.elim v (Subtype.val : U → K)) ?_
    (fun v _ v' _ e => funext fun i => congrFun e (.inl i)) (no ((Fin p ⊕ Fin T'.card) ⊕ U)
      (max (c' * (r + p * (|c| * (1 + T.card * (d * (r + 1)))))) (d * (r + 1))))
  intro v ratio_le_sum_cross F _ _ B ev fr term_inv dec le_power_sum_bound alg_equiv_2
  have commutator_N_d : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0 := fun g => dec {g} g (Finset.mem_singleton_self g)
  have norm_quotient_bound := field_sum_sq_bound (F := F)
  have S0 : 0 ≤ ∑ j, logHeight₁ (ev (b j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have P0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j)) := by linarith
  have poly_f : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have fr' : (Module.finrank ℚ F : ℝ) ≤ r := Nat.cast_le.2 fr
  have derivation_approximation_framework : (U : Set K) ⊆ B := fun g m => alg_equiv_2 (.inr ⟨g, m⟩)
  have hU' := fun g (m : g ∈ U) => (hU F B ev derivation_approximation_framework term_inv g m).trans (real_inequality_cds d0 poly_f fr' norm_quotient_bound S0)
  obtain ⟨M, M0, iterated_schwartz_lemma_alg_closed, hM⟩ := den T ev
  have log_m_bound : Real.log M ≤ T.card * (d * (r + 1)) * (1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j))) := by
    refine iterated_schwartz_lemma_alg_closed.trans ((Finset.sum_le_card_nsmul _ _ _ fun g m => hU' g (sU m)).trans_eq ?_)
    rw [nsmul_eq_mul, ← mul_assoc]
  have L : ∀ y : ι → K, weight_data_structure_analytic_structural_axioms x y → aeval y u ≠ 0 → (∀ i, aeval y (n (z i)) = aeval y u * v i) → ∃ (A : Subalgebra ℚ E) (e : E → F),
      is_ring_hom_extension A e ∧ galois_valuation_lifting A e T₁ ∧ (∀ i, z i ∈ A ∧ e (z i) = ev (v i)) ∧ ∀ i, y i ∈ B → x i ∈ A ∧ e (x i) = ev (y i) := fun y cross_term_matrix ny eval_mv_poly_map => by
    obtain ⟨A, e, i, f, g⟩ := lift cross_term_matrix ny term_inv commutator_N_d
    exact ⟨A, e, i, fun a m => g a _ _ (hn _ (Finset.mem_union_right _ (Finset.mem_union_left _ m)))
      (hn _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))),
      fun j => f _ _ _ (integer_matrix_norm_bound j) (eval_mv_poly_map j) (alg_equiv_2 (.inl j)), fun j m => f _ (u * X j) _ (by rw [map_mul, aeval_X]) (by rw [map_mul, aeval_X]) m⟩
  obtain ⟨y₀, s₀, n₀, -, e₀⟩ := ratio_le_sum_cross ⊤ fun _ _ => ValuationSubring.mem_top _
  obtain ⟨A₀, ring_hom_2, i₀, -, z₀, -⟩ := L y₀ s₀ n₀ e₀
  have bounded_growth_subalgebra : (T' : Set E) ⊆ A₀ := fun g m => by
    obtain ⟨i, rfl⟩ := root_in_subfield g m
    exact (z₀ i).1
  have hτ := weighted_root_sum F M A₀ ring_hom_2 fr M0 (fun g m => bounded_growth_subalgebra (s' m)) i₀ fun w e => by
    obtain ⟨O, h_aeval_in_o_2, subtype_base_element⟩ := ring term_inv commutator_N_d w
    obtain ⟨y, cross_term_matrix, ny, ⟨gy, l, gl_integral_lift⟩, eval_mv_poly_map⟩ := ratio_le_sum_cross O fun g m => (h_aeval_in_o_2 g).2 ⟨derivation_approximation_framework (sU m), hM w e g m⟩
    obtain ⟨A, e, iA, dA, one_point_measure_def, xA⟩ := L y cross_term_matrix ny eval_mv_poly_map
    have Y_function_t_eq_s_plus_one := fun i => (h_aeval_in_o_2 _).1 (gy i)
    refine ⟨A, e, iA, dA, fun g m => ?_, fun i => ⟨(xA i (Y_function_t_eq_s_plus_one i).1).1, by rw [(xA i (Y_function_t_eq_s_plus_one i).1).2]; exact (Y_function_t_eq_s_plus_one i).2⟩, l, ?_⟩
    · obtain ⟨i, rfl⟩ := root_in_subfield g (s' m)
      exact ⟨(one_point_measure_def i).1, (one_point_measure_def i).2.trans (z₀ i).2.symm⟩
    · have o : e ∘ x = ev ∘ y := funext fun i => (xA i (Y_function_t_eq_s_plus_one i).1).2
      rw [o, ← (ev_multivariate_polynomial term_inv (fun i => (Y_function_t_eq_s_plus_one i).1) _).2]
      exact subtype_base_element _ gl_integral_lift
  rintro (i | g)
  · refine ((congrArg logHeight₁ (z₀ i).2).ge.trans (h' F A₀ ring_hom_2 bounded_growth_subalgebra i₀ _ (int_matrix_to_rat_integer_matrix_properties i))).trans
      ((real_inequality_cdrbDSU h_obtained_3 poly_f fr' norm_quotient_bound S0 ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) P0))
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => (hτ a).trans (real_inequality_cLDS (Real.log_natCast_nonneg M) norm_quotient_bound S0 log_m_bound)).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  · exact (hU' g g.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) P0)

end ideal_saturation_main_theorems.D
