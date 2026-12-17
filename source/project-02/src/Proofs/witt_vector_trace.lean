module
public import Proofs.witt_ring_truncation
public import Proofs.trace_residue_decomp
public import Proofs.valuation_interp_bound

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {b : coefficient_data s A} {x : witt_vector_ring_hom p A}

omit [Fact p.Prime] in
private theorem witt_polynomial_degree_bound_linear_recurrence_and_polynomial_bounds {R : Type} [CommRing R] (w : WittVector p R) :
    (tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p w).natDegree ≤ p := by
  unfold tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients tree_data_witt_verschiebung_filtration_2.fermat_quotient_sum
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  rw [natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' := (Finset.mem_Ioo.1 hm).2
  refine natDegree_mul_le.trans ?_
  have h1 : (((p.choose m / p : ℕ) : (R)[X]) * (X - C (w.coeff 0)) ^ m).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_natCast, zero_add]
    refine natDegree_pow_le.trans ?_
    have := natDegree_X_sub_C_le (w.coeff 0)
    nlinarith
  have h2 : (C (w.coeff 0) ^ (p - m)).natDegree = 0 := by rw [← C_pow, natDegree_C]
  omega

private theorem witt_trunc_eval_as_aeval {k K : Type} [Field k] [Field K] [Algebra k K] (w : WittVector p k) (t : K) :
    lifted_element_def (trunc w) t = aeval t (tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p w) := by
  simp only [lifted_element_def, tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients, tree_data_witt_verschiebung_filtration_2.fermat_quotient_sum, bounded_height_framework.linear_recurrence_and_polynomial_bounds.fermat_quotient_sum, ghostComponent0_trunc, ghostComponent1_trunc, map_add,
    map_neg, map_sum, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_natCast]
  congr 2
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem trace_invariant_under_field_eq_linear_recurrence_and_polynomial_bounds {k K : Type} [Field k] [Field K] [Algebra k K] {M M' : IntermediateField k K}
    (e : M = M') (y : K) : algebraMap M K (Algebra.trace M K y) = algebraMap M' K (Algebra.trace M' K y) := by
  subst e
  rfl

namespace core_data_structure

variable (C : core_data_structure b x)

abbrev adjoin_simple_generator : C.def_X.K := (b.pair_data_map x.reduce_element).branch_aeval_value C.def_X

def trace_coefficient_map (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (i j : fiber_index_type s.σ.g) (m : ℕ) : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ :=
  Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K
    (u • (C.core_K_indexed i ^ m * C.core_K_indexed j) / dual_derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.ξ C.adjoin_simple_generator ^ (p + 1))

variable (hb : b.validity_conditions_ring_homomorphism_compatibility)
include hb

theorem witt_extension_transcendental_separable : transcendental_separable_field_extension_valuation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.adjoin_simple_generator :=
  ((hb.map x.reduce_element).core_branch_property C.def_X).separating_polynomial_def

theorem product_expansion_via_trace (hp : s.σ.degree_param_map_ring_hom_group * s.β.d < p)
    {res : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ →ₗ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p}
    (hres : ∀ a g, eval_finite_support_sum (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.adjoin_simple_generator (valuation_indicator_function_linear_recurrence_and_polynomial_bounds C.adjoin_simple_generator a g) =
      res a (Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K g))
    (u : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {i j : fiber_index_type s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) (l₀ : Fin s.β.r) :
    u * C.core_family_coeff i j m = ∑ l, res ((x (b.gen_element_of_index_schanuel_main_existence l)).coeff 0) (C.trace_coefficient_map u i j m *
      aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.adjoin_simple_generator)
        (tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p (x (b.gen_element_of_index_schanuel_main_existence l)) - tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p (x (b.gen_element_of_index_schanuel_main_existence l₀)))) := by
  classical
  have hk : char_not_divides_up_to_c (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (s.σ.degree_param_map_ring_hom_group * s.β.d) := char_p_implies _ hp
  have factorial_smul_divided_power : s.β.d < p := by
    have z_sub_x_ne_zero : 8 ≤ s.σ.degree_param_map_ring_hom_group := by
      have := s.σ.two_le
      unfold hyperbolic_graph_data.degree_param_map_ring_hom_group
      omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hp
  have hd : ((s.β.d : ℕ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := char_p_implies _ factorial_smul_divided_power _ s.β.d_pos le_rfl
  have hf := C.core_power_in_ideal hm
  have hW := C.good_triple.frobenius_trace_expansion (hb.map x.wit_ring_trunc_comp).branch hk C.family (C.shift_base_is_origin ▸ hf)
  rw [branch_of_trunc_eq_branch_of_full, C.shift_base_is_origin] at hW
  have complex_sign_to_zmod2 : ∀ l, tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map (b.pair_data_map x.wit_ring_trunc_comp).branch l = trunc (x (b.gen_element_of_index_schanuel_main_existence l)) :=
    fun _ => rfl
  simp only [complex_sign_to_zmod2, ghostComponent0_trunc, witt_trunc_eval_as_aeval] at hW
  have h0 := ((hb.map x.reduce_element).core_branch_property C.def_X).lagrange_interpolation_sum_vanishes
    ((b.pair_data_map x.reduce_element).implies_integrality C.def_X) hd hf (witt_polynomial_degree_bound_linear_recurrence_and_polynomial_bounds (x (b.gen_element_of_index_schanuel_main_existence l₀)))
  have h_residue_eq : ∀ l, (b.pair_data_map x.reduce_element).gen_element_of_index_schanuel_main_existence l = (x (b.gen_element_of_index_schanuel_main_existence l)).coeff 0 := fun _ => rfl
  simp only [h_residue_eq] at h0
  have pred_trace : ∀ (g : C.def_X.K) (E : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)[X]),
      Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K (g * aeval C.adjoin_simple_generator E) =
        Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K g *
          aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.adjoin_simple_generator) E := by
    intro g E
    have hE : aeval C.adjoin_simple_generator E = algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K
        (aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.adjoin_simple_generator) E) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [hE, mul_comm g, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hmt : C.trace_coefficient_map u i j m = u • Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K
      (C.core_K_indexed i ^ m * C.core_K_indexed j / dual_derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.ξ C.adjoin_simple_generator ^ (p + 1)) := by
    rw [trace_coefficient_map, smul_div_assoc, LinearMap.map_smul_of_tower]
  simp only [hres, pred_trace] at h0
  rw [core_family_coeff, hW, hmt]
  simp only [hres, pred_trace]
  have key : ∀ l, res ((x (b.gen_element_of_index_schanuel_main_existence l)).coeff 0) (u • Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K
      (C.core_K_indexed i ^ m * C.core_K_indexed j / dual_derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.ξ C.adjoin_simple_generator ^ (p + 1)) *
        aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.adjoin_simple_generator)
          (tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p (x (b.gen_element_of_index_schanuel_main_existence l)) - tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p (x (b.gen_element_of_index_schanuel_main_existence l₀)))) =
      u * res ((x (b.gen_element_of_index_schanuel_main_existence l)).coeff 0) (Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K
        (C.core_K_indexed i ^ m * C.core_K_indexed j / dual_derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.ξ C.adjoin_simple_generator ^ (p + 1)) *
          aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.adjoin_simple_generator) (tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p (x (b.gen_element_of_index_schanuel_main_existence l)))) -
      u * res ((x (b.gen_element_of_index_schanuel_main_existence l)).coeff 0) (Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K
        (C.core_K_indexed i ^ m * C.core_K_indexed j / dual_derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.ξ C.adjoin_simple_generator ^ (p + 1)) *
          aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.adjoin_simple_generator) (tree_data_witt_verschiebung_filtration_2.witt_polynomial_from_coefficients p (x (b.gen_element_of_index_schanuel_main_existence l₀)))) := by
    intro l
    simp only [map_sub, mul_sub, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0,
    mul_zero, sub_zero]

theorem trace_aeval_identity (sc : extended_fiber_index s.σ.g → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {i j : fiber_index_type s.σ.g} {m : ℕ}
    (hm : i.1.1 * m + j.1.1 = p + 1) (v : derivative_condition (Fin s.β.r)) {Q : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)[X]}
    (hQ : Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(b.pair_data_map x.reduce_element).eta_map C.def_X (.inr v)⟯ C.def_X.K
        ((b.pair_data_map x.reduce_element).scalar_family_evaluation C.def_X sc (.inr v) (.inl i) ^ m *
          (b.pair_data_map x.reduce_element).scalar_family_evaluation C.def_X sc (.inr v) (.inl j)) =
      aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((b.pair_data_map x.reduce_element).eta_map C.def_X (.inr v))) Q)
    {a : Fin s.β.r → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p} (ha : a = fun l => (x (b.gen_element_of_index_schanuel_main_existence l)).coeff 0) {T : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯}
    (hT : T = (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.adjoin_simple_generator - algebraMap _ _ (a v.1.2.1)) /
      algebraMap _ _ (a v.1.2.2 - a v.1.2.1)) :
    C.trace_coefficient_map (sc (.inl i) ^ m * sc (.inl j)) i j m * algebraMap _ _ (a v.1.2.2 - a v.1.2.1) ^ (p + 1) *
      aeval T (pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple a) v) ^ (p + 1) = aeval T Q := by
  subst ha
  beta_reduce at hT ⊢
  have hb' := hb.map x.reduce_element
  have hinj := (hb'.core_branch_property C.def_X).injective
  have hρ : (x (b.gen_element_of_index_schanuel_main_existence v.1.2.2)).coeff 0 - (x (b.gen_element_of_index_schanuel_main_existence v.1.2.1)).coeff 0 ≠ 0 :=
    sub_ne_zero.2 fun e => v.2.1 (hinj e).symm
  have h_power_eq : algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.K
      ((x (b.gen_element_of_index_schanuel_main_existence v.1.2.2)).coeff 0 - (x (b.gen_element_of_index_schanuel_main_existence v.1.2.1)).coeff 0) ≠ 0 :=
    (_root_.map_ne_zero _).2 hρ
  have h_pair_data_map_eq : (b.pair_data_map x.reduce_element).eta_map C.def_X (.inr v) =
      (C.adjoin_simple_generator - algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.K ((x (b.gen_element_of_index_schanuel_main_existence v.1.2.1)).coeff 0)) /
        algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.K ((x (b.gen_element_of_index_schanuel_main_existence v.1.2.2)).coeff 0 - (x (b.gen_element_of_index_schanuel_main_existence v.1.2.1)).coeff 0) :=
    hb'.inr_case_closed_form C.def_X v
  have htT : C.adjoin_simple_generator = (b.pair_data_map x.reduce_element).eta_map C.def_X (.inr v) *
      algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.K ((x (b.gen_element_of_index_schanuel_main_existence v.1.2.2)).coeff 0 - (x (b.gen_element_of_index_schanuel_main_existence v.1.2.1)).coeff 0) +
        algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.K ((x (b.gen_element_of_index_schanuel_main_existence v.1.2.1)).coeff 0) := by
    rw [h_pair_data_map_eq, div_mul_cancel₀ _ h_power_eq, sub_add_cancel]
  have hadj : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(b.pair_data_map x.reduce_element).eta_map C.def_X (.inr v)⟯ =
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ := by
    refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
    · rw [h_pair_data_map_eq]
      exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
    · rw [htT]
      exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
  have h_indep_family : algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K T =
      (b.pair_data_map x.reduce_element).eta_map C.def_X (.inr v) := by
    rw [hT, map_div₀, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, h_pair_data_map_eq]
  have dual_orthogonality : dual_derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.ξ ((b.pair_data_map x.reduce_element).eta_map C.def_X (.inr v)) ≠ 0 :=
    (tangent_vector_iff_differential_nonzero ((b.pair_data_map x.reduce_element).implies_integrality C.def_X)).1 (hb'.constructed_element_is_integral C.def_X _)
  have h_diff_det : dual_derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.ξ C.adjoin_simple_generator =
      algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.K ((x (b.gen_element_of_index_schanuel_main_existence v.1.2.2)).coeff 0 - (x (b.gen_element_of_index_schanuel_main_existence v.1.2.1)).coeff 0) *
        dual_derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.ξ ((b.pair_data_map x.reduce_element).eta_map C.def_X (.inr v)) := by
    conv_lhs => rw [htT]
    rw [map_add, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
  have hμ : (b.pair_data_map x.reduce_element).zeta_map C.def_X (.inr v) = algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K
      (aeval T (pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple fun l => (x (b.gen_element_of_index_schanuel_main_existence l)).coeff 0) v)) := by
    rw [hb'.zeta_map_inr_component_equals_aeval, ← aeval_algebraMap_apply, h_indep_family]
    rfl
  have membership_implies_cauchy := eq_div_of_mul_eq (pow_ne_zero _ dual_orthogonality) (hb'.inl_case_evaluation_identity C.def_X sc (.inr v) i)
  have decomposition_preserved_under_polynomial_op := eq_div_of_mul_eq (pow_ne_zero _ dual_orthogonality) (hb'.inl_case_evaluation_identity C.def_X sc (.inr v) j)
  have hK : (b.pair_data_map x.reduce_element).scalar_family_evaluation C.def_X sc (.inr v) (.inl i) ^ m *
      (b.pair_data_map x.reduce_element).scalar_family_evaluation C.def_X sc (.inr v) (.inl j) =
      ((sc (.inl i) ^ m * sc (.inl j)) • (C.core_K_indexed i ^ m * C.core_K_indexed j) /
        dual_derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.def_X.ξ C.adjoin_simple_generator ^ (p + 1)) *
      algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K
        (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯
          ((x (b.gen_element_of_index_schanuel_main_existence v.1.2.2)).coeff 0 - (x (b.gen_element_of_index_schanuel_main_existence v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple fun l => (x (b.gen_element_of_index_schanuel_main_existence l)).coeff 0) v) ^ (p + 1)) := by
    rw [map_mul, map_pow, map_pow, ← hμ, ← IsScalarTower.algebraMap_apply, h_diff_det, membership_implies_cauchy, decomposition_preserved_under_polynomial_op, Algebra.smul_def, ← hm]
    simp only [div_pow, mul_pow, ← pow_mul, pow_add, map_mul, map_pow, core_K_indexed]
    field_simp
  have pred_trace : Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K
      ((b.pair_data_map x.reduce_element).scalar_family_evaluation C.def_X sc (.inr v) (.inl i) ^ m *
        (b.pair_data_map x.reduce_element).scalar_family_evaluation C.def_X sc (.inr v) (.inl j)) =
      C.trace_coefficient_map (sc (.inl i) ^ m * sc (.inl j)) i j m *
        (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯
          ((x (b.gen_element_of_index_schanuel_main_existence v.1.2.2)).coeff 0 - (x (b.gen_element_of_index_schanuel_main_existence v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple fun l => (x (b.gen_element_of_index_schanuel_main_existence l)).coeff 0) v) ^ (p + 1)) := by
    rw [hK, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rfl
  apply (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮C.adjoin_simple_generator⟯ C.def_X.K).injective
  rw [mul_assoc, ← pred_trace, trace_invariant_under_field_eq_linear_recurrence_and_polynomial_bounds hadj.symm, hQ, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen, ← aeval_algebraMap_apply, h_indep_family]

end core_data_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
