module
public import Proofs.polynomial_order_bound_closure

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation.Order
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

section Ring
variable {K ι : Type} [Field K] [CharZero K] {y : ι → K}

theorem aeval_in_adjoined_image (a : MvPolynomial ι ℚ) : aeval y a ∈ adjoin_range_bounded_integral_presentation y := by
  rw [adjoin_range_bounded_integral_presentation, Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩

theorem ring_element_is_polynomial_eval {r : K} (hr : r ∈ adjoin_range_bounded_integral_presentation y) : ∃ a : MvPolynomial ι ℚ, aeval y a = r := by
  rw [adjoin_range_bounded_integral_presentation, Algebra.adjoin_range_eq_range_aeval] at hr; exact hr

theorem aeval_int_polynomial_in_ring (a : MvPolynomial ι ℤ) : aeval y a ∈ adjoin_range_bounded_integral_presentation y := by
  have h := aeval_map_algebraMap (R := ℤ) (A := ℚ) y a
  rw [← h]; exact aeval_in_adjoined_image _

theorem ring_element_in_generated_set {r : K} (hr : r ∈ adjoin_range_bounded_integral_presentation y) : r ∈ gen y :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ hr

variable {g : ℕ} {z : Fin g → K} {O : Subring K}

theorem ring_element_in_span_order_integral_closure (hO : (O : Set K) = Submodule.span (adjoin_range_bounded_integral_presentation y) (Set.range z)) {r : K}
    (hr : r ∈ adjoin_range_bounded_integral_presentation y) : r ∈ O := by
  have h1 : (1 : K) ∈ Submodule.span (adjoin_range_bounded_integral_presentation y) (Set.range z) := by
    rw [← SetLike.mem_coe, ← hO]; exact O.one_mem
  have h2 := Submodule.smul_mem _ (⟨r, hr⟩ : adjoin_range_bounded_integral_presentation y) h1
  rw [← SetLike.mem_coe, hO]
  simpa [Subalgebra.smul_def] using h2

theorem span_membership_characterization_order_integral_closure (hO : (O : Set K) = Submodule.span (adjoin_range_bounded_integral_presentation y) (Set.range z)) {x : K} :
    x ∈ O ↔ ∃ a : Fin g → K, (∀ k, a k ∈ adjoin_range_bounded_integral_presentation y) ∧ x = ∑ k, a k * z k := by
  rw [← SetLike.mem_coe, hO, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

end Ring

section Trace
variable (E : alg_indep_data_algebraic_independence_bounding) (θ : E.K)

open Classical in
def trace_map_x (x : E.K) : E.K :=
  if h : x ∈ IntermediateField.adjoin (gen E.y) {θ} then
    ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) ⟨x, h⟩ : gen E.y) : E.K)
  else 0

theorem trace_eq (v : IntermediateField.adjoin (gen E.y) {θ}) :
    trace_map_x E θ v = ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) v : gen E.y) : E.K) := by
  simp [trace_map_x, v.2]

theorem linear_order_integral_closure {g : ℕ} (a w : Fin g → E.K) (ha : ∀ k, a k ∈ gen E.y)
    (hw : ∀ k, w k ∈ IntermediateField.adjoin (gen E.y) {θ}) :
    trace_map_x E θ (∑ k, a k * w k) = ∑ k, a k * trace_map_x E θ (w k) := by
  have hmem : ∑ k, a k * w k = ((∑ k, (⟨a k, ha k⟩ : gen E.y) •
      (⟨w k, hw k⟩ : IntermediateField.adjoin (gen E.y) {θ}) : IntermediateField.adjoin (gen E.y) {θ}) : E.K) := by
    push_cast; rfl
  rw [hmem, trace_eq, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  push_cast
  exact congrArg _ (trace_eq E θ ⟨w k, hw k⟩).symm

end Trace


section section_start_22
variable (E : alg_indep_data_algebraic_independence_bounding) {G : ℕ → ℕ}

theorem power_basis_expansion_order_integral_closure {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    trace_map_x E θ v = ∑ j, (((IntermediateField.adjoin.powerBasis hθ).basis.repr
      (v * (IntermediateField.adjoin.powerBasis hθ).basis j) j : gen E.y) : E.K) := by
  classical
  rw [trace_eq, Algebra.trace_eq_matrix_trace (IntermediateField.adjoin.powerBasis hθ).basis, Matrix.trace]
  push_cast
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]

theorem power_basis_coeq_powers {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (i : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis i : IntermediateField.adjoin (gen E.y) {θ}) : E.K) =
      θ ^ (i : ℕ) := by
  rw [(IntermediateField.adjoin.powerBasis hθ).basis_eq_pow]
  push_cast
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]

theorem adjoin_element_in_span_powers_order_integral_closure {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    (v : E.K) ∈ Submodule.span (gen E.y)
      (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
  rw [← (IntermediateField.adjoin.powerBasis hθ).basis.sum_repr v]
  push_cast
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [power_basis_coeq_powers]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem power_basis_repr_coefficients {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ})
    (a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K) (ha : ∀ i, a i ∈ gen E.y)
    (boolean_component_weight : (v : E.K) = ∑ i, a i * θ ^ (i : ℕ)) (j : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis.repr v j : gen E.y) : E.K) = a j := by
  have hv' : v = (IntermediateField.adjoin.powerBasis hθ).basis.equivFun.symm fun i => ⟨a i, ha i⟩ := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply, boolean_component_weight]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [power_basis_coeq_powers, Algebra.smul_def]
    rfl
  rw [← Module.Basis.equivFun_apply, hv', LinearEquiv.apply_symm_apply]

theorem height_bound_iteration_order_integral_closure (hG : good_function_structure_probabilistic_independence_bounds G) (hS : approximation_condition_weighted_triple_approximation G) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {s : ℕ}
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hθs : bounded_dependence_with_constant s E.y θ)
    (total_coeff_degree : (minpoly (gen E.y) θ).natDegree ≤ s) {x : E.K} (hx : x ∈ IntermediateField.adjoin (gen E.y) {θ})
    (hxs : bounded_dependence_with_constant s E.y x) : bounded_dependence_with_constant (G^[5] s) E.y (trace_map_x E θ x) := by
  classical
  obtain ⟨⟨h_extra_28, hR, -, -, -, hSp, -⟩, -⟩ := hS
  have hn : (IntermediateField.adjoin.powerBasis hθ).dim ≤ s := by
    rw [IntermediateField.adjoin.powerBasis_dim]; exact total_coeff_degree
  have hsG : ∀ i j, i ≤ j → G^[i] s ≤ G^[j] s := fun i j hij => hG.lift_iterate_monotone hij le_rfl
  have house_pow_le_pow_house : ∀ j : ℕ, j ≤ s → bounded_dependence_with_constant (G s) E.y (θ ^ j) := fun j hj => by
    have h := degree_bound_aeval_2 hR E (w := fun _ : Unit => θ) (fun _ => hθs)
      (poly_degree_monotone_algebraic_independence_bounding (divisibility_X_pow () j) hj)
    simpa using h
  have h_y_property_3 : ∀ i, bounded_dependence_with_constant (G s) E.y (E.y i) := (h_extra_28 E s θ θ hθs hθs).2.2.2.2.1
  have wronskian_valuation_bounds_2 : s ≤ G s := (hG.lower_tail_sup s).le
  have h_deg : ∀ j : Fin (IntermediateField.adjoin.powerBasis hθ).dim, ∃ a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K, (∀ i, a i ∈ gen E.y ∧ bounded_dependence_with_constant (G^[3] s) E.y (a i)) ∧
      x * θ ^ (j : ℕ) = ∑ i, a i * θ ^ (i : ℕ) := fun j => by
    have hxj : bounded_dependence_with_constant (G^[2] s) E.y (x * θ ^ (j : ℕ)) :=
      (h_extra_28 E (G s) x _ (approx_bound_monotone_degree hxs wronskian_valuation_bounds_2) (house_pow_le_pow_house j (j.2.le.trans hn))).2.1
    have hfy : E.good_tuple_structure_truncated_gauge_approximation (G^[2] s) E.y := ⟨hτ.trans (hsG 0 2 (by norm_num)), hτ.trans (hsG 0 2 (by norm_num)),
      fun i => approx_bound_monotone_degree (h_y_property_3 i) (hsG 1 2 (by norm_num))⟩
    have hfp : E.good_tuple_structure_truncated_gauge_approximation (G^[2] s) (fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) :=
      ⟨hτ.trans (hsG 0 2 (by norm_num)), by simpa using hn.trans (hsG 0 2 (by norm_num)),
        fun i => approx_bound_monotone_degree (house_pow_le_pow_house i (i.2.le.trans hn)) (hsG 1 2 (by norm_num))⟩
    have hmem : x * θ ^ (j : ℕ) ∈ Submodule.span (gen E.y) (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
      have := adjoin_element_in_span_powers_order_integral_closure E hθ (⟨x, hx⟩ * (IntermediateField.adjoin.powerBasis hθ).basis j)
      rwa [MulMemClass.coe_mul, power_basis_coeq_powers] at this
    obtain ⟨a, ha, hxa⟩ := hSp E (G^[2] s) E.τ (Fin (IntermediateField.adjoin.powerBasis hθ).dim) E.y _ _ hfy hfp hxj hmem
    exact ⟨a, fun i => ⟨(ha i).1, by simpa [Function.iterate_succ_apply'] using (ha i).2⟩, hxa⟩
  choose a ha hxa using h_deg
  have pred_trace : trace_map_x E θ x = ∑ j, a j j := by
    have h := power_basis_expansion_order_integral_closure E hθ ⟨x, hx⟩
    simp only at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine power_basis_repr_coefficients E hθ _ (a j) (fun i => (ha j i).1) ?_ j
    push_cast
    rw [power_basis_coeq_powers]
    exact hxa j
  rw [pred_trace]
  have h := approximation_finite_sum hR E (fun j : Fin (IntermediateField.adjoin.powerBasis hθ).dim => (ha j j).2) (hs1.trans (hG.le_iterate_self 3 s))
  refine approx_bound_monotone_degree h ?_
  rw [show G^[5] s = G (G^[4] s) from Function.iterate_succ_apply' G 4 s]
  refine hG.1 ?_
  rw [Fintype.card_fin]
  exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl (hn.trans (hG.le_iterate_self 3 s))

end section_start_22

end bounded_height_framework.bounded_integral_presentation.Order
