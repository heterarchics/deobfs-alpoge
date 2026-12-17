module

public import Proofs.wronskian_degree_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial NumberField Module bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds degree_bound_rational_evaluation

private theorem height_bound_via_iterated_growth {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] (h_eval_eq_8 : property_v_evaluation_determinant) (hS : kaehler_differential_generation_kahler_differential_scheme_theory_2)
    (hR : differential_form_valuation_to_prime_transfer) (formally_smooth_4 : differential_form_spanning_localization_kahler_differential_scheme_theory_2) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (h_intro_67 : size_bound_class.entropy_admissibility G) (h_prop_3 : bounded_integral_covering G) (h_lv_zero : height_bound_counting_lift.counting_bound_product_form G) {ι : Type}
    [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, bounded_dependence_with_constant g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, bounded_rational_expression g w (f i)) (h_det_norm_lower_bound : tensor_valuation_condition k m (fun l => w (T l)) f)
    (h_finite_type_8 : has_transcendence_basis k K n) (product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis ℚ fun l => w (T l))
    (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)) (hι : Fintype.card ι ≤ g + 2) (filter_eval_clear_denominator : m ≤ g)
    (hm_root : n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : structure_equivalence_under_substitution w w') :
    bounded_algebraic_dependence (G (G (G (G (G (G (G (G g)))))))) (fun l => w' (T l)) ∨
      Height.logHeight (pad_with_one w w') / finrank ℚ F ≤
        G (G (G (G (G (G (G (G g)))))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l) with h_t_def
  have j_plus_one_le_t : derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ≠ 0 := wronskian_nonzero_for_transcendence_basis_degree_bound_rational_evaluation shift_deriv t product_valuation_bound_relation_valuation_construction
  set P := pair_instance_from_basis w hgen shift_deriv with hP
  set f' : Fin (P.n + 1) → P.K := fun i => f i * derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ^ m with hf'
  have h2 : ∀ b', b' ≤ G b' := fun b' => (by omega : b' ≤ b' + 2).trans (g_lower_bound_plus_two hG b')
  have h_thousand_le : g + 2 ≤ G g := g_lower_bound_plus_two hG g
  have h_iterate_monotone : G g ≤ G (G g) := h2 _
  set s := G (G (G g)) with hs
  have pfaffian_as_determinant_of_submatrix : G (G g) ≤ s := h2 _
  have hgs : g ≤ s := by omega
  have hcard : 0 + n + Fintype.card ι ≤ s := by
    have := sum_le_lift hG (a := n) (b := Fintype.card ι) (c := G g) (by omega) (by omega)
    omega
  have hmn : g + m * n ≤ s := by
    have h1 := product_le_growth_function hG (a := m) (b := n) (c := G g) (by omega) (by omega)
    exact sum_le_lift hG (a := g) (b := m * n) (c := G (G g)) (by omega) h1
  set e0 := Equiv.emptySum (Fin 0) (Fin n) with he0
  set Y : Fin 0 ⊕ Fin n → K := t ∘ e0 with hY
  have h_stabilizes_eventually : Y ∘ e0.symm = t := by funext l; simp [hY]
  have y_is_independent : AlgebraicIndependent ℚ Y := ht.comp _ e0.injective
  have h_chain_a_bound : ∀ o, bounded_dependence_with_constant s Y (w o) := fun o =>
    evaluation_divisibility_monotone (invariant_under_equiv_aeval_homogeneous_invariance e0 (hw o)) hgs
  have span_property : gen (Sum.elim Y w) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨o, rfl⟩; exact ⟨.inr o, rfl⟩)
  obtain ⟨J, left_kernel_of_one_minus_eps, A, hcomp, hA⟩ := h_prop_3 s K (ι) 0 n Y w hcard
    y_is_independent h_chain_a_bound span_property
  obtain ⟨h_extra_34, h_intro_var_38, -, -, h_extra_param, -⟩ := h_intro_67
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with h_respects_complexes
  set main_theorem_chain_2_main_implication_chains := G s2 with h_unit_valuation
  set main_theorem_chain_3_main_implication_chains := G main_theorem_chain_2_main_implication_chains with h_matroid_closure
  have h_s_le_s1 : s ≤ s1 := h2 s
  have height_lower_bound_3 : s + 2 ≤ s1 := g_lower_bound_plus_two hG s
  have h_growth_bound_12 : s1 + 2 ≤ s2 := g_lower_bound_plus_two hG s1
  have h_growth_bound_4 : s2 + 2 ≤ main_theorem_chain_2_main_implication_chains := g_lower_bound_plus_two hG s2
  have chain_growth_bound : main_theorem_chain_2_main_implication_chains + 2 ≤ main_theorem_chain_3_main_implication_chains := g_lower_bound_plus_two hG main_theorem_chain_2_main_implication_chains
  have h_mem_divisor_ideal_prod : s1 ≤ s2 := h2 s1
  have h_s2_le : s2 ≤ main_theorem_chain_2_main_implication_chains := h2 s2
  have chain_two_le_chain_three : main_theorem_chain_2_main_implication_chains ≤ main_theorem_chain_3_main_implication_chains := h2 main_theorem_chain_2_main_implication_chains
  have h_g_le_s1 : G g ≤ s1 := hG.1 hgs
  have h_eq_apply := h_extra_34 E g (w i0) (w i0) (hw i0) (hw i0)
  have house_one_le_one_house_function_and_theta_polynomials : bounded_dependence_with_constant s1 t (1 : K) := by
    have h := h_eq_apply.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact evaluation_divisibility_monotone (by simpa using h) h_g_le_s1
  have main_result_with_hypotheses_padic_matrix_lie_algebra : ∀ l, bounded_dependence_with_constant s1 t (t l) := fun l => evaluation_divisibility_monotone (h_eq_apply.2.2.2.2.1 l) h_g_le_s1
  have eventually_near_zero : ∀ j i, bounded_dependence_with_constant s1 t ((A j).x (.inl i)) := by
    intro j i
    have h := invariant_under_equiv_aeval_homogeneous_invariance e0.symm ((hA j).2.1 (.inl i))
    rwa [h_stabilizes_eventually] at h
  have hfr : ∀ p, bounded_dependence_with_constant main_theorem_chain_2_main_implication_chains t (param_matrix A t p) := by
    rintro (⟨j, i, c⟩ | ⟨l, c⟩)
    · cases c
      · exact evaluation_divisibility_monotone (eventually_near_zero j i) (by omega)
      · exact evaluation_divisibility_monotone (h_extra_34 E s1 1 _ house_one_le_one_house_function_and_theta_polynomials (eventually_near_zero j i)).1 h_s2_le
    · fin_cases c
      · exact evaluation_divisibility_monotone (main_result_with_hypotheses_padic_matrix_lie_algebra l) (by omega)
      · exact evaluation_divisibility_monotone (h_extra_34 E s1 1 _ house_one_le_one_house_function_and_theta_polynomials (main_result_with_hypotheses_padic_matrix_lie_algebra l)).1 h_s2_le
      · have hinv := (h_extra_34 E s1 (t l) (t l) (main_result_with_hypotheses_padic_matrix_lie_algebra l) (main_result_with_hypotheses_padic_matrix_lie_algebra l)).2.2.2.1
        exact (h_extra_34 E s2 1 _ (evaluation_divisibility_monotone house_one_le_one_house_function_and_theta_polynomials h_mem_divisor_ideal_prod) hinv).1
  have eq_inv_right : P.M ≤ Fintype.card ι := by
    exact pair_M_bounded_by_card w hgen shift_deriv
  have hPx : ∀ l, bounded_dependence_with_constant s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact house_one_le_one_house_function_and_theta_polynomials
    · exact evaluation_divisibility_monotone (hw _) (by omega)
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation main_theorem_chain_2_main_implication_chains P.x := by
    refine ⟨?_, ?_, fun l => evaluation_divisibility_monotone (hPx l) (by omega)⟩
    · change Fintype.card (Fin n) ≤ main_theorem_chain_2_main_implication_chains
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have aeval_in_k0 : ∀ z : K, z ∈ gen (pad_with_one w w) := fun z => by
    rw [gen_pad_with_one_eq_gen, hgen]; trivial
  have bounded_rat_expr : ∀ p, bounded_rational_expression main_theorem_chain_3_main_implication_chains (pad_with_one w w) (param_matrix A t p) := fun p =>
    h_extra_param E main_theorem_chain_2_main_implication_chains (Fin (P.M + 1)) P.x _ bounded_submodule_family (hfr p) (aeval_in_k0 _)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', h_aux_surj, h_injective_11⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, pad_with_one w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), pad_with_one w w' (T' l) = w' (T l) :=
    ⟨fun l => support_index_succ w (T l) (htne l), fun l => pad_with_one_at_support w w _ (htne l),
      fun _ _ w' l => pad_with_one_at_support w w' _ (htne l)⟩
  have wronskian_vanishing_membership : (P.x ∘ T' : Fin P.n → P.K) = t := funext h_aux_surj
  have w_prod_nonzero : ∏ l, t l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => htne l
  have group_convolution_form : ∀ i, f' i / P.determinant_ratio (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [pair_product_inverse, show derivation_wronskian_determinant_degree_bound_rational_evaluation P.shift_deriv (P.x ∘ T') = derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t from congrArg (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv) wronskian_vanishing_membership]
    change f i * derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ^ m / (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t / ∏ l, pad_with_one w w (T' l)) ^ m = _
    simp only [h_aux_surj]
    exact field_power_division_simplify j_plus_one_le_t
  have bounded_expr : ∀ i, bounded_rational_expression main_theorem_chain_3_main_implication_chains P.x (f' i / P.determinant_ratio (P.x ∘ T') ^ m) := by
    intro i
    rw [group_convolution_form i]
    obtain ⟨a, b', ha, hb', corollary_Q, hab⟩ := hf i
    have hq : bounded_rational_expression s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', poly_degree_monotone_algebraic_independence_bounding (degree_bound_after_monomial_multiplication ha _ m) hmn,
        poly_degree_monotone_algebraic_independence_bounding hb' (by omega), corollary_Q, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, bounded_dependence_with_constant s t (w l) := fun l => evaluation_divisibility_monotone (hw l) hgs
    have h1 := (h_intro_var_38 E s (ι)).1 w _ hwt hq
    exact h_extra_param E main_theorem_chain_2_main_implication_chains (Fin (P.M + 1)) P.x _ bounded_submodule_family (evaluation_divisibility_monotone h1 (by omega)) (aeval_in_k0 _)
  have h_witness_68 : height_bound_counting_lift.good_index_and_degree_bound main_theorem_chain_3_main_implication_chains P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => one_is_approximable_at_every_degree _⟩, ?_, bounded_expr⟩
    · change P.M + 1 ≤ main_theorem_chain_3_main_implication_chains; omega
    · rw [wronskian_vanishing_membership]; exact ht
    · intro l; rw [wronskian_vanishing_membership]; exact evaluation_divisibility_monotone (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ main_theorem_chain_3_main_implication_chains
      have h_growth_lower_bound_2 : m + (n + 1) ≤ G (G g) := sum_le_lift hG (by omega) (by omega)
      omega
  have h_card_le_bound_2 : Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ main_theorem_chain_3_main_implication_chains :=
    (fintype_card_bound_by_iterated_growth hG left_kernel_of_one_minus_eps (by
      have h_growth_lower_bound : G g + 2 ≤ G (G g) := g_lower_bound_plus_two hG _
      have := sum_le_lift hG (a := n + 1) (b := n + 2) (c := G (G g)) (by omega) (by omega)
      omega)).trans chain_two_le_chain_three
  have hfb := transcendence_basis_derivative_identity h_eval_eq_8 hS hR formally_smooth_4 w hgen h_finite_type_8 shift_deriv t product_valuation_bound_relation_valuation_construction f h_det_norm_lower_bound (Y ∘ Sum.inl) A hcomp
  have h_gaussian_structure : height_bound_counting_lift.gaussian_space_structure main_theorem_chain_3_main_implication_chains P m 0 f' :=
    ⟨Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)), h_card_le_bound_2,
      (combined_family_as_fin_function A t : _ → K), fun l => bounded_rat_expr _,
      hfb⟩
  have h_ratio_in_oval : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraic_independence_of_scaled_ratios h_det_norm_lower_bound (pow_ne_zero m j_plus_one_le_t)
  rcases h_lv_zero main_theorem_chain_3_main_implication_chains P T' m f' h_witness_68 h_gaussian_structure h_ratio_in_oval F (pad_with_one w w') (preserved_under_padding hspec) with
    hE | hH
  · left
    exact property_preserved_under_pointwise_equality (fun l => h_injective_11 F w' l) hE
  · right
    have h0 : P.defect_sum (pad_with_one w w') = 0 := pair_vanishes w hgen shift_deriv _
    have h1 : (G main_theorem_chain_3_main_implication_chains : ℝ) * P.defect_sum (pad_with_one w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

theorem height_bound_main_result_instance : height_bound_from_all_hypotheses := by
  intro h_symplectic_invariance h_theta_transform h_eval_eq_8 hS hR formally_smooth_4 G G' hL h_intro_67 h_prop_3 h_lv_zero g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_det_norm_lower_bound F
    _ _ _ x hx hxb
  have hG := hL.1
  have hgen : gen w = ⊤ := adjoin_element_generates V θ hb hθ
  have h_finite_type_8 : has_transcendence_basis k V.adjoin_y_gamma n := generation_bound_from_relations t w ht hw hgen
  have product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis ℚ t := transcendence_basis_from_generating_algebraic_independent t w ht hw hgen
  obtain ⟨shift_deriv⟩ := h_theta_transform _ n (h_symplectic_invariance k _ n h_finite_type_8)
  have h_injective_15 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have hm_root : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T h_injective_15
  obtain ⟨project_shifted_filter, h_aeval_eq_map⟩ : ∃ project_shifted_filter : Option (Fin (V.M + 1)) → F,
      project_shifted_filter = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : structure_equivalence_under_substitution w project_shifted_filter := h_aeval_eq_map ▸ divided_difference_is_regular_at_point V θ hb x hx hxb
  rcases height_bound_via_iterated_growth h_eval_eq_8 hS hR formally_smooth_4 hG h_intro_67 h_prop_3 h_lv_zero w hgen (fun l => some (T l)) ht hw none f
    hf h_det_norm_lower_bound h_finite_type_8 product_valuation_bound_relation_valuation_construction shift_deriv (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega)
    (by omega) F project_shifted_filter hspec with hE | hH
  · left
    have hyT : (fun l => project_shifted_filter (some (T l))) = fun l => x (T l) / x b := by subst h_aeval_eq_map; rfl
    rw [hyT] at hE
    refine eval_vanishes_monotone hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact iterate_monotone_teichmuller_lift_construction_3 hG (i := 8) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F with hd
    have finrank_pos_3 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
    have l_pos : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have hxy : Height.logHeight x ≤ Height.logHeight (pad_with_one w project_shifted_filter) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine log_height_bound_by_padded w project_shifted_filter _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, quotient_var_vanishes_iff_in_ideal]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [h_aeval_eq_map, div_eq_inv_mul]
    have hG' : G (G^[7] g + d) ≤ G' (g + d) := by
      have ha : G^[7] g ≤ G^[7] (g + d) := iterate_monotone_teichmuller_lift_construction_3 hG (i := 7) (j := 7) le_rfl (Nat.le_add_right g d)
      have growth_bound : d ≤ G^[7] (g + d) :=
        iterate_monotone_teichmuller_lift_construction_3 hG (i := 0) (j := 7) (by norm_num) (Nat.le_add_left d g)
      have hsum := sum_le_lift hG ha growth_bound
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[7] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact iterate_monotone_teichmuller_lift_construction_3 hG (i := 9) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (pad_with_one w project_shifted_filter) / d :=
          div_le_div_of_nonneg_right hxy finrank_pos_3.le
      _ ≤ G (G^[7] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') l_pos

end bounded_height_framework.V.extended_scheme_height_properties
