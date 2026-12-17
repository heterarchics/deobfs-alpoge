import Proofs.matrix_submodule_determinant
import Proofs.height_one_prime_index

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
namespace matrix_valuation_submodule
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem sum_elim_reindex (k : ℕ) : ∀ {n : ℕ} (s : Fin n → K) (M0 M : Submodule (𝓞 E) K), M0 ≤ M →
    M0.toAddSubgroup.relIndex M.toAddSubgroup = k → k ≠ 0 →
    ∀ h_beta_3 : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, good_function_structure_probabilistic_independence_bounds v M0 s (h_beta_3 v)) →
    {v : FinitePlace E | v (h_beta_3 v).det ≠ 1}.Finite →
    ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, good_function_structure_probabilistic_independence_bounds v M s (β v)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) =
        ∑ᶠ v : FinitePlace E, Real.log (v (h_beta_3 v).det) + Real.log k := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n s M0 M hle hk transition_matrix_existence h_beta_3 beta_ne_zero h_span_finite
  by_cases m_le_m_sq : M ≤ M0
  · have q_exists : M0 = M := le_antisymm hle m_le_m_sq
    subst q_exists
    refine ⟨h_beta_3, beta_ne_zero, h_span_finite, ?_⟩
    have h1 : k = 1 := by rw [← hk]; exact AddSubgroup.relIndex_self _
    rw [h1, Nat.cast_one, Real.log_one, add_zero]
  · obtain ⟨m, hmM, hm, P, hP⟩ := exists_element_in_height_one_prime M0 M (by rw [hk]; exact transition_matrix_existence) m_le_m_sq
    set gram_determinant_properties := M0 ⊔ Submodule.span (𝓞 E) {m} with hM1
    have padic_val_bound : M0 ≤ gram_determinant_properties := le_sup_left
    have h_card_sum_2 : gram_determinant_properties ≤ M := sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hmM)
    have hidx1 := rel_index_eq_abs_norm_of_height_one P M0 m hm hP
    have hmul := AddSubgroup.relIndex_mul_relIndex M0.toAddSubgroup gram_determinant_properties.toAddSubgroup M.toAddSubgroup
      padic_val_bound h_card_sum_2
    set k' := gram_determinant_properties.toAddSubgroup.relIndex M.toAddSubgroup with hk'
    rw [hidx1, hk] at hmul
    have hN1 : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
    have h_k'_pos : k' ≠ 0 := by
      intro h; rw [h, mul_zero] at hmul; exact transition_matrix_existence hmul.symm
    have h_k_prime_lt_k : k' < k := by
      rw [← hmul]; exact lt_mul_left (Nat.pos_of_ne_zero h_k'_pos) hN1
    have loc : ∀ v : FinitePlace E, ∃ B, good_function_structure_probabilistic_independence_bounds v gram_determinant_properties s B ∧ v B.det = v (h_beta_3 v).det *
        (if v.maximalIdeal = P then (Ideal.absNorm P.asIdeal : ℝ) else 1) := by
      intro v
      by_cases frame_derivative_formula : v.maximalIdeal = P
      · have neg_j_matrix_linear_form : v = FinitePlace.mk P := by rw [← frame_derivative_formula, FinitePlace.mk_maximalIdeal]
        subst neg_j_matrix_linear_form
        obtain ⟨B, hB, h_special_eigvec⟩ := submodule_extend_determinant P s M0 m hm hP (h_beta_3 _) (beta_ne_zero _)
        refine ⟨B, hB, ?_⟩
        rw [if_pos frame_derivative_formula]; exact h_special_eigvec
      · refine ⟨h_beta_3 v, ⟨(beta_ne_zero v).1, ?_⟩, by rw [if_neg frame_derivative_formula, mul_one]⟩
        rw [(beta_ne_zero v).2, span_invariant_under_m_addition v P frame_derivative_formula M0 m hP]
    choose h_beta_le_iterate one_le_exp_beta h_loc_witness using loc
    have h_scalar_det_zero : ∀ v : FinitePlace E, v (h_beta_3 v).det ≠ 0 := fun v =>
      (FinitePlace.pos_iff.mpr (beta_ne_zero v).1).ne'
    have h_matrix_identity : ∀ v : FinitePlace E, v.maximalIdeal = P → v = FinitePlace.mk P := fun v h => by
      rw [← h, FinitePlace.mk_maximalIdeal]
    have nonlattice_tuple_shift : {v : FinitePlace E | v (h_beta_le_iterate v).det ≠ 1}.Finite := by
      apply (h_span_finite.union (Set.finite_singleton (FinitePlace.mk P))).subset
      intro v frame_derivative_formula
      by_contra hno
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, not_or, not_not] at hno
      apply frame_derivative_formula
      rw [h_loc_witness, hno.1, one_mul, if_neg]
      intro h; exact hno.2 (h_matrix_identity v h)
    obtain ⟨β, hβ, hfin, hsum⟩ := ih k' h_k_prime_lt_k s gram_determinant_properties M h_card_sum_2 rfl h_k'_pos h_beta_le_iterate one_le_exp_beta nonlattice_tuple_shift
    refine ⟨β, hβ, hfin, ?_⟩
    rw [hsum]
    have h_pos_n : (0 : ℝ) < Ideal.absNorm P.asIdeal := by exact_mod_cast (zero_lt_one.trans hN1)
    have hsplit : ∀ v : FinitePlace E, Real.log (v (h_beta_le_iterate v).det) = Real.log (v (h_beta_3 v).det) +
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0) := by
      intro v
      rw [h_loc_witness]
      split_ifs
      · rw [Real.log_mul (h_scalar_det_zero v) h_pos_n.ne']
      · rw [mul_one, add_zero]
    have h_support_finite_9 : (Function.support fun v : FinitePlace E => Real.log (v (h_beta_3 v).det)).Finite := by
      apply h_span_finite.subset
      intro v frame_derivative_formula
      simp only [Function.mem_support] at frame_derivative_formula
      show v (h_beta_3 v).det ≠ 1
      intro h1
      exact frame_derivative_formula (by rw [h1, Real.log_one])
    have h_support_finite_10 : (Function.support fun v : FinitePlace E =>
        (if v.maximalIdeal = P then Real.log (Ideal.absNorm P.asIdeal) else 0)).Finite := by
      apply (Set.finite_singleton (FinitePlace.mk P)).subset
      intro v frame_derivative_formula
      simp only [Function.mem_support] at frame_derivative_formula
      rw [Set.mem_singleton_iff]
      by_contra hno
      exact frame_derivative_formula (if_neg (fun h => hno (h_matrix_identity v h)))
    rw [finsum_congr hsplit, finsum_add_distrib h_support_finite_9 h_support_finite_10,
      finsum_eq_single _ (FinitePlace.mk P) (fun v frame_derivative_formula => if_neg (fun h => frame_derivative_formula (h_matrix_identity v h))),
      if_pos (FinitePlace.maximalIdeal_mk P), ← hmul, Nat.cast_mul,
      Real.log_mul h_pos_n.ne' (by exact_mod_cast h_k'_pos), add_assoc]

end matrix_valuation_submodule

open NumberField in
theorem matrix_valuation_submodule : alias_basic_axioms_prop := by
  intro _ E K _ _ _ _ M n s hfg hli b_mem_m hMs
  set N := Submodule.span (𝓞 E) (Set.range s) with hN
  have hle : N ≤ M := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact b_mem_m j)
  have hfin := matrix_valuation_submodule.relIndex_ne_zero_x s M hfg hMs
  have cone_satisfaction : ∀ v : FinitePlace E, matrix_valuation_submodule.good_function_structure_probabilistic_independence_bounds v N s 1 := by
    intro v
    refine ⟨by simp, ?_⟩
    have hrows : matrix_valuation_submodule.row_at_label (1 : Matrix (Fin n) (Fin n) E) s = s := by
      funext i; simp [matrix_valuation_submodule.row_at_label, Matrix.one_apply]
    rw [hrows]
    apply le_antisymm
    · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
    · rw [Submodule.span_le]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [matrix_valuation_submodule.integral_smul_eq_algebraMap_smul]; exact matrix_valuation_submodule.valuation_ring_smul_mem (matrix_valuation_submodule.integral_closure_mem_valuation_ring v r) hx
  have h_span_finite : {v : FinitePlace E | v (1 : Matrix (Fin n) (Fin n) E).det ≠ 1}.Finite := by
    simp
  obtain ⟨β, hβ, h_finite_image, hsum⟩ := matrix_valuation_submodule.sum_elim_reindex _ s N M hle rfl hfin (fun _ => 1) cone_satisfaction h_span_finite
  refine ⟨hfin, β, fun v => hβ v, h_finite_image, ?_⟩
  rw [hsum]
  simp only [Matrix.det_one, map_one, Real.log_one, finsum_zero, zero_add]
  rfl

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
