import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace basis_data_field_extension

def cone_mk {d : ℕ} (X : transcendence_basis_structure d) : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (bounded_poly_closure_properties_holds _ Unit g g' H H).1 h hb, he⟩

theorem n_le_g {d : ℕ} (X : transcendence_basis_structure d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := (X.basis.1.injective).of_comp
  simpa using Fintype.card_le_of_injective X.T hT

theorem cone_rank_monotone {d N : ℕ} (X : transcendence_basis_structure d) {e : Fin N → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.good_tuple_structure_truncated_gauge_approximation s e) :
    X.good_tuple_structure_truncated_gauge_approximation s' e :=
  ⟨he.1.trans h, fun i => evaluation_divisibility_monotone h (he.2 i)⟩

theorem aeval_fin_bot_in_adjoin {d : ℕ} (X : transcendence_basis_structure d) (p : MvPolynomial (Fin (d + 2)) ℤ) :
    aeval X.y p ∈ Algebra.adjoin ℚ (Set.range X.y) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem power_basis_setup_finite_dim {d : ℕ} (X : transcendence_basis_structure d) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range X.y)) X.K := by
  have h1 : Module.finrank (IntermediateField.adjoin ℚ (Set.range X.y)) X.K = 1 :=
    by rw [show IntermediateField.adjoin ℚ (Set.range X.y) = ⊤ from X.top]
       exact IntermediateField.finrank_top
  exact Module.finite_of_finrank_pos (by rw [h1]; norm_num)

end basis_data_field_extension

theorem basis_data_field_extension : lift_preserves_property_j_lift_preservation_main_theorems := by
  intro u_ne_zero_2 hPow G G' hGG' intro_hypothesis_2 formally_smooth_4 h_destructure_2 g d X hX
  have hG : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  obtain ⟨-, h_intro_var_49, -, -, h_extra_param_2, -⟩ := intro_hypothesis_2
  have hn : X.n ≤ d + 2 := basis_data_field_extension.n_le_g X
  have main_theorem_assembly_3 : d + 2 ≤ g := hX.1
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ ring_int_embedding, ring_int_embedding = g * (X.n + 4) := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = ring_int_embedding + X.n + 4 := ⟨_, rfl⟩
  have h_g_le_m0 : g ≤ m0 := by
    have : g ≤ g * (X.n + 4) := Nat.le_mul_of_pos_right g (by omega)
    omega
  obtain ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero, h_zmultiples_zero⟩ := u_ne_zero_2 ℚ X.K X.n d X.D X.y X.injective X.zero X.one
    (basis_data_field_extension.power_basis_setup_finite_dim X) (ring_int_embedding + 1)
  have group_convolution_form : ∀ a, X.period_matrix_structure m0 (X.y a ^ (ring_int_embedding + 1) * pair_zero_eq_encode_decode_state) := by
    intro a O hO
    obtain ⟨u, hu1, hu2⟩ := h_zmultiples_zero O hO.1
    refine ⟨u, fun hg => hu1 hg.2, ?_⟩
    have e : ring_int_embedding + 1 + X.n + 3 = m0 := by omega
    have := hu2 a
    rw [e] at this
    exact this
  have encode_decode_state : X.period_matrix_structure m0 pair_zero_eq_encode_decode_state := by simpa [X.one] using group_convolution_form 1
  obtain ⟨N, e, factorization_eq_2, h_deformation⟩ := formally_smooth_4 m0 d m0 X (basis_data_field_extension.cone_rank_monotone X h_g_le_m0 hX) le_rfl
  have h_in_matrix_image : pair_zero_eq_encode_decode_state ∈ span_closed e := h_deformation _ encode_decode_state
  obtain ⟨t, ht⟩ : ∃ t, t = G m0 := ⟨_, rfl⟩
  have tensor_map_formula : m0 ≤ t := ht ▸ (hG.lower_tail_sup m0).le
  have aeval_cone_gen_resultant : N ≤ t := ht ▸ factorization_eq_2.1
  have gauge_approximation : (basis_data_field_extension.cone_mk X).good_tuple_structure_truncated_gauge_approximation t X.y :=
    ⟨by show Fintype.card (Fin X.n) ≤ t; simp; omega, by simp; omega,
      fun l => basis_data_field_extension.evaluation_divisibility_monotone (by omega) (hX.2 l)⟩
  have hq : ∀ i, bounded_rational_expression (G t) X.y (e i) := fun i =>
    h_extra_param_2 (basis_data_field_extension.cone_mk X) t (Fin (d + 2)) X.y (e i) gauge_approximation (ht ▸ factorization_eq_2.2 i)
      (by show e i ∈ (gen X.y : IntermediateField ℚ X.K); rw [X.top]; trivial)
  choose a b ha hb corollary_Q hab using hq
  obtain ⟨P, hP⟩ : ∃ P, P = N * G t := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = P + 1 := ⟨_, rfl⟩
  obtain ⟨Δ, delta_def⟩ : ∃ Δ : MvPolynomial (Fin (d + 2)) ℤ, Δ = ∏ i, b i := ⟨_, rfl⟩
  obtain ⟨hmono, -, h_witness_114, hC, -, -, hmul, house_pow_le_pow_house, -, h_aeval_eq_20, -, -, homogeneous_submodule_as_span, -⟩ :=
    bounded_poly_closure_properties_holds (Fin (d + 2)) (Fin N) 0 0 0 0
  have hΔ : bounded_height_number_field_structure P Δ := by
    have := ((bounded_poly_closure_properties_holds (Fin (d + 2)) (Fin N) (G t) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ b (fun i _ => hb i)).2
    simpa [delta_def, hP] using this
  have h_degree_bound_49 : Δ.totalDegree ≤ L := hΔ.1.trans (by omega)
  have h_aeval_ne_zero_21 : aeval X.y Δ ≠ 0 := by
    rw [delta_def, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => corollary_Q i
  have h_delta_mem : ∀ x ∈ span_closed e, aeval X.y Δ * x ∈ Algebra.adjoin ℚ (Set.range X.y) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [delta_def, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, hab i]
      exact Subalgebra.mul_mem _
        (Subalgebra.prod_mem _ fun k _ => basis_data_field_extension.aeval_fin_bot_in_adjoin X _)
        (basis_data_field_extension.aeval_fin_bot_in_adjoin X _)
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul q x _ hx => rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hx q
  obtain ⟨s2, pfaffian_as_determinant_of_submatrix⟩ : ∃ s2, s2 = L + m0 + (ring_int_embedding + 1) + t := ⟨_, rfl⟩
  obtain ⟨tower_function_growth_tower_construction, tower_growth_bound, h_tower_growth_2, h_growth_3, h_growth_tower⟩ :=
    h_destructure_2 s2 d L m0 (ring_int_embedding + 1) N X e (basis_data_field_extension.cone_rank_monotone X (by omega) hX)
      (basis_data_field_extension.cone_rank_monotone X (by omega) (ht ▸ factorization_eq_2)) (by omega) (by omega) pair_zero_eq_encode_decode_state h_in_matrix_image rational_in_zmultiples_implies_zero group_convolution_form
  have hres := hPow d L m0 ring_int_embedding X tower_function_growth_tower_construction Δ h_growth_tower h_degree_bound_49 (h_delta_mem tower_function_growth_tower_construction tower_growth_bound)
  obtain ⟨main_theorem_chain_2_main_implication_chains, h_unit_valuation_2⟩ : ∃ main_theorem_chain_2_main_implication_chains, main_theorem_chain_2_main_implication_chains = G s2 + 2 * L := ⟨_, rfl⟩
  have h_lower_tail_sup : s2 < G s2 := hG.lower_tail_sup s2
  have hsize : bounded_dependence_with_constant (G main_theorem_chain_2_main_implication_chains) X.τ (tower_function_growth_tower_construction ^ L * aeval X.y Δ) := by
    let w : Option (Fin (d + 2)) → X.K := fun o => o.elim tower_function_growth_tower_construction X.y
    have hw : ∀ l, bounded_dependence_with_constant main_theorem_chain_2_main_implication_chains (basis_data_field_extension.cone_mk X).y (w l) := by
      intro l
      cases l with
      | none => exact basis_data_field_extension.evaluation_divisibility_monotone (by omega) h_growth_3
      | some i => exact basis_data_field_extension.evaluation_divisibility_monotone (by omega) (hX.2 i)
    have hquot : bounded_rational_expression main_theorem_chain_2_main_implication_chains w (tower_function_growth_tower_construction ^ L * aeval X.y Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some Δ, 1, ?_, ?_, by simp, ?_⟩
      · have deriv_integrable := bounded_poly_closure_properties_holds (Option (Fin (d + 2))) (Fin (d + 2)) 1 0 (MvPolynomial.X none) 0
        have h1 := deriv_integrable.2.2.2.2.2.2.2.1 (deriv_integrable.2.2.1 none) L
        have h2 := (bounded_poly_closure_properties_holds (Fin (d + 2)) (Option (Fin (d + 2))) P 0 Δ 0).2.2.2.2.2.2.2.2.2.1
          hΔ some
        have h3 := (bounded_poly_closure_properties_holds (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1) P
          (MvPolynomial.X none ^ L) (rename some Δ)).2.2.2.2.2.2.1 h1 h2
        exact (bounded_poly_closure_properties_holds (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1 + P) main_theorem_chain_2_main_implication_chains _ 0).1
          (by omega) h3
      · have := (bounded_poly_closure_properties_holds (Option (Fin (d + 2))) (Fin (d + 2)) main_theorem_chain_2_main_implication_chains 0 0 0).2.2.2.1 1
          (by simp; exact Nat.one_le_two_pow)
        simpa using this
      · simp [w, aeval_rename, Function.comp_def]
    exact (h_intro_var_49 (basis_data_field_extension.cone_mk X) main_theorem_chain_2_main_implication_chains (Option (Fin (d + 2)))).1 w _ hw hquot
  have h2g : g ≤ G^[2] g := hG.le_iterate_self 2 g
  have hn2 : X.n ≤ G^[2] g := by omega
  have norm_inv_two_complex_le_one : 4 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have hn3 : X.n + 4 ≤ G^[3] g := hG.c_plus_8_le_C hn2 norm_inv_two_complex_le_one
  have mul_le_mul_right_bound : ring_int_embedding ≤ G^[4] g := hj0 ▸ hG.entropy_subadditive (hG.up h2g (by norm_num)) hn3
  have h_max_lt_chain : m0 ≤ G^[5] g := by
    have : ring_int_embedding + (X.n + 4) ≤ G^[5] g := hG.c_plus_8_le_C mul_le_mul_right_bound (hG.up hn3 (by norm_num))
    rw [hm0]; omega
  have h_pow_bound_2 : t ≤ G^[6] g := ht ▸ hG.iterate_bound_apply_g h_max_lt_chain
  have h_g_iter7_bound : G t ≤ G^[7] g := hG.iterate_bound_apply_g h_pow_bound_2
  have entropy_lower_bound : P ≤ G^[8] g := hP ▸ hG.entropy_subadditive (hG.up (aeval_cone_gen_resultant.trans h_pow_bound_2) (by norm_num)) h_g_iter7_bound
  have h_iterate_ge_two : 2 ≤ G^[8] g := le_trans (by norm_num) (hG.up (hG.thousand_le_double_iterate g) (by norm_num))
  have galois_gl_finite_fiber_3 : L ≤ G^[9] g := by
    have : P + 2 ≤ G^[9] g := hG.c_plus_8_le_C entropy_lower_bound h_iterate_ge_two
    omega
  have h_respects_complexes : s2 ≤ G^[12] g := by
    have eval_sum_result_2 := hG.c_plus_8_le_C galois_gl_finite_fiber_3 (hG.up h_max_lt_chain (by norm_num))
    have hd_one_one := hG.c_plus_8_le_C eval_sum_result_2 (hG.up (show ring_int_embedding + 1 ≤ G^[10] g by
      have : ring_int_embedding + 2 ≤ G^[10] g :=
        hG.c_plus_8_le_C (hG.up mul_le_mul_right_bound (show 4 ≤ 9 by norm_num)) (hG.up h_iterate_ge_two (by norm_num))
      omega)
      (by norm_num))
    have h12 := hG.c_plus_8_le_C hd_one_one (hG.up h_pow_bound_2 (by norm_num))
    rw [pfaffian_as_determinant_of_submatrix]; exact h12
  have h_chain_le_iterate : main_theorem_chain_2_main_implication_chains ≤ G^[14] g := by
    have h13 := hG.iterate_bound_apply_g h_respects_complexes
    have eval_sum_result_2 := hG.entropy_subadditive (hG.up h_iterate_ge_two (by norm_num)) galois_gl_finite_fiber_3
    have := hG.c_plus_8_le_C h13 (hG.up eval_sum_result_2 (by norm_num))
    rw [h_unit_valuation_2]; exact this
  have h_growth_bound_14 : G main_theorem_chain_2_main_implication_chains ≤ G' g := hGG'.le (hG.iterate_bound_apply_g h_chain_le_iterate) (by norm_num)
  have h_m_le_j : m0 * L + ring_int_embedding * L ≤ G' g := by
    have h1 := hG.entropy_subadditive (hG.up h_max_lt_chain (by norm_num)) galois_gl_finite_fiber_3
    have h2 := hG.entropy_subadditive (hG.up mul_le_mul_right_bound (by norm_num)) galois_gl_finite_fiber_3
    exact hGG'.le (hG.c_plus_8_le_C h1 h2) (by norm_num)
  refine ⟨m0 * L, ring_int_embedding * L, tower_function_growth_tower_construction ^ L * aeval X.y Δ, Nat.mul_pos (by omega) (by omega), h_m_le_j, ?_,
    mul_ne_zero (pow_ne_zero _ h_tower_growth_2) h_aeval_ne_zero_21, basis_data_field_extension.evaluation_divisibility_monotone h_growth_bound_14 hsize, hres⟩
  apply le_of_eq
  rw [hm0, hj0]; ring

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
