module
public import Proofs.elimination_option_reduction
public import Proofs.height_extension_invariance
public import Proofs.iterated_exponential_tower_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_elimination_reduction
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework_2.V.primcodable_structure
open Fintype (card)

namespace height_inequality_lemmas

theorem cubic_polynomial_inequality_height_inequality_lemmas {e M S L : ℝ} (omega1_relation : 0 ≤ M) (hM : M + 2 ≤ e) (l_pos : 0 ≤ L) (hL : L ≤ e - 1)
    (hS : 0 ≤ S) : (e + 1) * (1 + S + M * L) ≤ e ^ 3 * (1 + S) := by
  have hML : M * L ≤ (e - 2) * (e - 1) := mul_le_mul (by linarith) hL l_pos (by linarith)
  have h_poly_ineq_2 : (e + 1) * (1 + M * L) ≤ e ^ 3 := by nlinarith
  have H_product_rule : 0 ≤ (e + 1) * (M * L) * S := mul_nonneg (mul_nonneg (by linarith) (mul_nonneg omega1_relation l_pos)) hS
  calc (e + 1) * (1 + S + M * L) ≤ (e + 1) * (1 + M * L) * (1 + S) := by nlinarith
    _ ≤ e ^ 3 * (1 + S) := mul_le_mul_of_nonneg_right h_poly_ineq_2 (by linarith)

theorem ht_nonneg_height_degree_bounds_3 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_nat_le_log_height_inequality_lemmas {E : Type} [Field E] [NumberField E] {n e : ℕ} (hn : n ≤ e) : ht (n : E) ≤ Real.log e := by
  rw [← map_natCast (algebraMap ℚ E), valuation_height_bounds_3.height_invariant_under_extension]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa [ht] using Real.log_natCast_nonneg e
  · have : NeZero n := ⟨hpos.ne'⟩
    rw [ht, Rat.logHeight₁_natCast, Module.finrank_self, Nat.cast_one, div_one]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

theorem bound_lower_m_plus_two (M g : ℕ) : M + 2 ≤ bounded_height_framework_2.option_elimination_reduction.aux_bound_exp M g :=
  (by omega : M + 2 ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

end height_inequality_lemmas

open height_inequality_lemmas in
theorem elimination_height_implies_main : height_inequality_lemmas := by
  classical
  intro construction_bound bounded_integral_power_and_root γ ι κ F _ _ _ _ _ M g Y c hM hY h_solution_exists
  obtain ⟨y, n, P, hy, hl⟩ := construction_bound γ ι κ F M g Y c hM hY h_solution_exists
  have e2_intertwining := bound_lower_m_plus_two M g
  set e := bounded_height_framework_2.option_elimination_reduction.aux_bound_exp M g
  have total_coeff_degree : ∀ l, IsIntegral F (y l) ∧ (minpoly F (y l)).natDegree ≤ e := by
    intro l
    refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
    obtain ⟨-, h | ⟨hPdeg, -, kernel_nonzero, aeval_homogeneous_scaling_independence_valuation⟩⟩ := hl l
    · rw [h, ← map_natCast (algebraMap F (AlgebraicClosure F)), minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
      omega
    · exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F (y l) kernel_nonzero aeval_homogeneous_scaling_independence_valuation)).trans
        ((Polynomial.natDegree_map_le).trans hPdeg)
  set K := IntermediateField.adjoin F (Set.range y) with hK
  have hint : ∀ x ∈ Set.range y, IsIntegral F x := by
    rintro _ ⟨l, rfl⟩
    exact (total_coeff_degree l).1
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin hint
  have : NumberField K := NumberField.of_module_finite F K
  have hrank : Module.finrank F K ≤ e ^ M := by
    have hs : Set.range y = ((Finset.univ.image y : Finset _) : Set (AlgebraicClosure F)) := by simp
    rw [hK, hs]
    refine (bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.tower_bounds_and_valuations.adjoin_finrank_bound_tower_bounds_and_valuations _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ e fun x hx => ?_).trans
        (Nat.pow_le_pow_right (by omega) (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hM))))
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (total_coeff_degree l).1
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (total_coeff_degree l).2
  let z : ι → K := fun l => ⟨y l, IntermediateField.subset_adjoin F _ ⟨l, rfl⟩⟩
  have hz : ∀ l, algebraMap K (AlgebraicClosure F) (z l) = y l := fun l => rfl
  have complex_sign_to_zmod2 : ∀ p : MvPolynomial (γ ⊕ ι) ℤ, algebraMap K (AlgebraicClosure F)
      (aeval (Sum.elim (algebraMap F K ∘ c) z) p) = aeval (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y) p := by
    intro p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 2
    funext j
    rcases j with j | l <;> rfl
  set S := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ht_nonneg_height_degree_bounds_3 _
  have h_log_nonneg_19 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  have h_log_le_sub_one_2 : Real.log e ≤ e - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < e))
  have hM2 : (M : ℝ) + 2 ≤ e := by exact_mod_cast e2_intertwining
  have h_aux_9 := cubic_polynomial_inequality_height_inequality_lemmas (Nat.cast_nonneg M) hM2 h_log_nonneg_19 h_log_le_sub_one_2 hS0
  refine ⟨K, inferInstance, inferInstance, inferInstance, z, hrank, fun l => ?_, fun i => ?_⟩
  · obtain ⟨hnl, h | ⟨-, hPb, kernel_nonzero, aeval_homogeneous_scaling_independence_valuation⟩⟩ := hl l
    · have h_eval_vanishes : z l = (n l : K) := Subtype.ext (by simpa using h)
      rw [h_eval_vanishes]
      have he1 : (1 : ℝ) ≤ e := by linarith
      calc ht (n l : K) ≤ Real.log e := height_nat_le_log_height_inequality_lemmas hnl
        _ ≤ e := by linarith
        _ ≤ e ^ 3 := le_self_pow₀ he1 (by norm_num)
        _ ≤ e ^ 3 * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
    · set c' : γ ⊕ ι → K := Sum.elim (algebraMap F K ∘ c) fun i => (n i : K) with hc'
      have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (P l).map (aeval c').toRingHom =
          ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K) := by
        rw [Polynomial.map_map]
        congr 1
        apply RingHom.ext
        intro p
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
        rw [← MvPolynomial.aeval_algebraMap_apply]
        congr 2
        funext j
        rcases j with j | i <;> simp [hc']
      have hne' := Polynomial.map_ne_zero (f := algebraMap F K) kernel_nonzero
      rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] at hne'
      have eval_diophantine_fn : Polynomial.eval (z l)
          (((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K)) = 0 := by
        rw [Polynomial.eval_map_algebraMap]
        apply (algebraMap K (AlgebraicClosure F)).injective
        rw [← Polynomial.aeval_algebraMap_apply, hz, map_zero]
        exact aeval_homogeneous_scaling_independence_valuation
      rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] at eval_diophantine_fn
      have hb := bounded_integral_power_and_root (γ ⊕ ι) K e (P l) c' (z l) hPb hne' eval_diophantine_fn
      have hsum : ∑ j, ht (c' j) ≤ S + M * Real.log e := by
        rw [Fintype.sum_sum_type]
        simp only [hc', Sum.elim_inl, Sum.elim_inr, Function.comp_apply, valuation_height_bounds_3.height_invariant_under_extension]
        have hn : ∑ i, ht (n i : K) ≤ ∑ _i : ι, Real.log e :=
          Finset.sum_le_sum fun i _ => height_nat_le_log_height_inequality_lemmas (hl i).1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
        have hcard : (card ι : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
      calc ht (z l) ≤ (e + 1) * (1 + ∑ j, ht (c' j)) := hb
        _ ≤ (e + 1) * (1 + S + M * Real.log e) := by
          have : (0 : ℝ) ≤ e + 1 := by positivity
          nlinarith
        _ ≤ e ^ 3 * (1 + S) := h_aux_9
  · apply (algebraMap K (AlgebraicClosure F)).injective
    exact ((complex_sign_to_zmod2 (Y i)).trans (hy i)).trans (map_zero _).symm

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_elimination_reduction
