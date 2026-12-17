module
public import Proofs.valuation_height_framework
public import Proofs.wronskian_degree_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.V.extended_scheme_height_properties.degree_bound_rational_evaluation diophantine_approximation_height_bounds

namespace derivation_wronskian_height

theorem derivation_vandemonde_divisibility {K : Type} [Field K] [CharZero K] {n m r : ℕ}
    (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) (τ : Fin n → K)
    (hτ : ∀ l, O.valuation (τ l) = 1) (h_analytic_transcendence : derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv τ ≠ 0) (c : Fin r → K)
    (z : Fin r → Fin m → Fin n → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a e l, z a e l ∈ O) (a : K)
    (ha : a = ∑ i, c i * ∏ e, derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv (z i e)) :
    ∃ u : Fin n → K, (∀ l, O.valuation (u l) = 1) ∧ derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv u ≠ 0 ∧
      a / (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv u / ∏ l, u l) ^ m ∈ O := by
  classical
  let cand : Option (Fin r × Fin m) → Fin n → K := fun p => p.elim τ fun q => z q.1 q.2
  have h_valid_cover : ∀ p l, cand p l ∈ O := by
    rintro (_ | ⟨i, e⟩) l
    · exact (O.valuation_le_one_iff _).1 (hτ l).le
    · exact hz i e l
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => O.valuation (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv (cand p))) ⟨none, Finset.mem_univ _⟩
  set y := cand p
  have h_eval_norm_lower : derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv y ≠ 0 := by
    intro h0
    have h1 := hp none (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact h_analytic_transcendence ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le'))
  have frame_derivative_formula : O.valuation (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv y) ≠ 0 := (Valuation.ne_zero_iff _).2 h_eval_norm_lower
  let u : Fin n → K := fun l => if O.valuation (y l) = 1 then y l else 1 + y l
  have hu : ∀ l, O.valuation (u l) = 1 := by
    intro l
    by_cases h : O.valuation (y l) = 1
    · simp only [u, if_pos h]; exact h
    · simp only [u, if_neg h]; exact (valuation_unit_or_one_plus_unit O (h_valid_cover p l)).resolve_left h
  have h_support_ne_univ : derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv u = derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv y := by
    refine (congrArg (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv) (funext fun l => ?_)).trans
      (wronskian_invariant_under_unit_shift shift_deriv y fun l => !decide (O.valuation (y l) = 1))
    by_cases h : O.valuation (y l) = 1 <;> simp [u, h]
  have H_product_rule : ∏ l, u l ∈ O := prod_mem fun l _ => (O.valuation_le_one_iff _).1 (hu l).le
  refine ⟨u, hu, h_support_ne_univ ▸ h_eval_norm_lower, ?_⟩
  rw [h_support_ne_univ, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  refine O.mul_mem _ _ ?_ (pow_mem H_product_rule _)
  rw [ha, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_assoc, ← Fin.prod_const m (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv y), ← Finset.prod_div_distrib]
  refine O.mul_mem _ _ (hc i) (prod_mem fun e _ => ?_)
  rw [← O.valuation_le_one_iff, map_div₀]
  have h1 : O.valuation (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv (z i e)) ≤ O.valuation (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv y) :=
    hp (some (i, e)) (Finset.mem_univ _)
  exact (div_le_one₀ (zero_lt_iff.2 frame_derivative_formula)).2 h1

theorem derivation_wronskian_vanishing {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (h_eval_eq_15 : property_v_evaluation_determinant) (h_intro_var2 : distance_completeness.geometric_height_bound_statements.number_field_valuation_subring_maps) {ι : Type}
    [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m : ℕ} (shift_deriv : Basis (Fin n) K (Derivation ℚ K K))
    (t : Fin n → K) (ht : ∀ l, t l ≠ 0) (hJt : derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ≠ 0) (f : Fin (n + 1) → K)
    (hf : tensor_valuation_condition k m t f) (i : Fin (n + 1)) :
    valuation_ring_condition_height_bound_valuation_framework (pair_instance_from_basis w hw shift_deriv) m 0 (f i * derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ^ m) := by
  intro O b hO _
  have intro_hypothesis : n_residue_valuation_subring k n (show ValuationSubring K from O) := h_intro_var2 k K n _ hO
  obtain ⟨r, c, z, hc, hz, he⟩ := hf.2 i O intro_hypothesis
  obtain ⟨ev, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_eval_eq_15 k K n m shift_deriv
  have ha : f i * derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ^ m = ∑ a, c a * ∏ e, derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv (z a e) := by
    have h1 := congrArg ev he
    simp only [map_sum, map_smul, smul_eq_mul] at h1
    rw [homogeneous_form_eval_diophantine_approximation_main_2 fun _ => t] at h1
    simp only [homogeneous_form_eval_diophantine_approximation_main_2] at h1
    simpa [derivation_wronskian_determinant_degree_bound_rational_evaluation, Finset.prod_const] using h1
  choose d hd using fun l => exists_triple_entry_with_unit_valuation O (t l)
  obtain ⟨u, hu, h_support_ne_univ, hmem⟩ := derivation_vandemonde_divisibility shift_deriv O (fun l => triple_from_element (t l) (d l)) hd
    (wronskian_nonzero_after_triple_substitution shift_deriv t ht d hJt) c z hc hz _ ha
  refine ⟨u, ?_, ?_, fun _ l => hu l⟩
  · rw [eq_D (pair_instance_from_basis w hw shift_deriv) u]
    exact div_ne_zero h_support_ne_univ (Finset.prod_ne_zero_iff.2 fun l _ => unit_valuation_implies_nonzero_degree_bound_rational_evaluation O (hu l))
  · rw [eq_D (pair_instance_from_basis w hw shift_deriv) u, pow_zero, one_mul]
    exact hmem

theorem iterated_grow_function_height_bound {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (h_eval_eq_15 : property_v_evaluation_determinant) (h_intro_var2 : distance_completeness.geometric_height_bound_statements.number_field_valuation_subring_maps) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (h_intro_107 : has_nat_size.entropy_admissibility G) (h_lv_zero : height_bound_valuation_framework.counting_bound_product_form G) {ι : Type} [Fintype ι] (w : ι → K)
    (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι) (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, bounded_dependence_with_constant g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, bounded_rational_expression g w (f i)) (h_det_norm_lower_bound : tensor_valuation_condition k m (fun l => w (T l)) f)
    (product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis ℚ fun l => w (T l)) (shift_deriv : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (filter_eval_clear_denominator : m ≤ g) (hm_root : n ≤ g + 1) (F : Type) [Field F]
    [NumberField F] (w' : ι → F) (hspec : zero_preserving_map w w') :
    bounded_algebraic_dependence (G (G (G (G (G (G g)))))) (fun l => w' (T l)) ∨
      Height.logHeight (pad_with_one w w') / finrank ℚ F ≤
        G (G (G (G (G (G g)))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have j_plus_one_le_t : derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ≠ 0 := wronskian_nonzero_for_transcendence_basis_degree_bound_rational_evaluation shift_deriv t product_valuation_bound_relation_valuation_construction
  set P := pair_instance_from_basis w hgen shift_deriv
  set f' : Fin (P.n + 1) → P.K := fun i => f i * derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ^ m
  have h2 : ∀ b', b' ≤ G b' := fun b' => (by omega : b' ≤ b' + 2).trans (lift_growth_lower_bound_height_bound_implication_chain hG b')
  have h_thousand_le : g + 2 ≤ G g := lift_growth_lower_bound_height_bound_implication_chain hG g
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
  obtain ⟨h_extra_48, h_intro_var_49, -, -, h_extra_param_2, -⟩ := h_intro_107
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with h_respects_complexes
  have h_s_le_s1 : s + 2 ≤ s1 := lift_growth_lower_bound_height_bound_implication_chain hG s
  have h_mem_divisor_ideal_prod : s1 + 2 ≤ s2 := lift_growth_lower_bound_height_bound_implication_chain hG s1
  have h_g_le_s1 : G g ≤ s1 := hG.1 hgs
  have h_eq_apply := h_extra_48 E g (w i0) (w i0) (hw i0) (hw i0)
  have house_one_le_one_house_function_and_theta_polynomials : bounded_dependence_with_constant s1 t (1 : K) := by
    have h := h_eq_apply.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact evaluation_divisibility_monotone (by simpa using h) h_g_le_s1
  have eq_inv_right : P.M ≤ Fintype.card ι := pair_M_bounded_by_card w hgen shift_deriv
  have hPx : ∀ l, bounded_dependence_with_constant s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact house_one_le_one_house_function_and_theta_polynomials
    · exact evaluation_divisibility_monotone (hw _) (by omega)
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation s1 P.x := by
    refine ⟨?_, ?_, fun l => hPx l⟩
    · change Fintype.card (Fin n) ≤ s1
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have aeval_in_k0 : ∀ z : K, z ∈ gen (pad_with_one w w) := fun z => by
    rw [gen_pad_with_one_eq_gen, hgen]; trivial
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', h_aux_surj, h_injective_15⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, pad_with_one w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), pad_with_one w w' (T' l) = w' (T l) :=
    ⟨fun l => support_index_succ w (T l) (htne l), fun l => pad_with_one_at_support w w _ (htne l),
      fun _ _ w' l => pad_with_one_at_support w w' _ (htne l)⟩
  have wronskian_vanishing_membership : (P.x ∘ T' : Fin P.n → P.K) = t := funext h_aux_surj
  have group_convolution_form : ∀ i, f' i / P.determinant_ratio (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [eq_D, show derivation_wronskian_determinant_degree_bound_rational_evaluation P.shift_deriv (P.x ∘ T') = derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t from
      congrArg (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv) wronskian_vanishing_membership]
    change f i * derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t ^ m / (derivation_wronskian_determinant_degree_bound_rational_evaluation shift_deriv t / ∏ l, pad_with_one w w (T' l)) ^ m = _
    simp only [h_aux_surj]
    exact field_power_division_simplify j_plus_one_le_t
  have bounded_expr : ∀ i, bounded_rational_expression s2 P.x (f' i / P.determinant_ratio (P.x ∘ T') ^ m) := by
    intro i
    rw [group_convolution_form i]
    obtain ⟨a, b', ha, hb', corollary_Q, hab⟩ := hf i
    have hq : bounded_rational_expression s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', poly_degree_monotone_algebraic_independence_bounding (degree_bound_after_monomial_multiplication ha _ m) hmn,
        poly_degree_monotone_algebraic_independence_bounding hb' (by omega), corollary_Q, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, bounded_dependence_with_constant s t (w l) := fun l => evaluation_divisibility_monotone (hw l) hgs
    have h1 := (h_intro_var_49 E s ι).1 w _ hwt hq
    exact h_extra_param_2 E s1 (Fin (P.M + 1)) P.x _ bounded_submodule_family (evaluation_divisibility_monotone h1 (by omega)) (aeval_in_k0 _)
  have h_witness_117 : height_bound_counting_lift.good_index_and_degree_bound s2 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => constant_one_genericity _⟩, ?_, bounded_expr⟩
    · change P.M + 1 ≤ s2; omega
    · rw [wronskian_vanishing_membership]; exact ht
    · intro l; rw [wronskian_vanishing_membership]; exact evaluation_divisibility_monotone (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ s2
      have h_growth_lower_bound : m + (n + 1) ≤ G (G g) := sum_le_lift hG (by omega) (by omega)
      omega
  have gauss_valuation_on_polynomials : ∀ i, height_bound_valuation_framework.valuation_ring_condition_height_bound_valuation_framework P m 0 (f' i) :=
    derivation_wronskian_vanishing h_eval_eq_15 h_intro_var2 w hgen shift_deriv t htne j_plus_one_le_t f h_det_norm_lower_bound
  have h_ratio_in_oval : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraic_independence_of_scaled_ratios h_det_norm_lower_bound (pow_ne_zero m j_plus_one_le_t)
  rcases h_lv_zero s2 P T' m f' h_witness_117 gauss_valuation_on_polynomials h_ratio_in_oval F (pad_with_one w w') (preserved_under_padding hspec) with hE | hH
  · left
    exact property_preserved_under_pointwise_equality (fun l => h_injective_15 F w' l) hE
  · right
    have h0 : P.height_from_valuations (pad_with_one w w') = 0 := pair_vanishes w hgen shift_deriv _
    have h1 : (G s2 : ℝ) * P.height_from_valuations (pad_with_one w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

end derivation_wronskian_height

open derivation_wronskian_height in
theorem lift_product_to_zero_form_result : derivation_wronskian_height := by
  intro h_symplectic_invariance h_theta_transform h_eval_eq_15 h_intro_var2 G G' hL h_intro_107 h_lv_zero g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_det_norm_lower_bound F
    _ _ _ x hx hxb
  have hG := hL.1
  have hgen : gen w = ⊤ := adjoin_element_generates V θ hb hθ
  have h_finite_type_8 : has_transcendence_basis k V.adjoin_y_gamma n := generation_bound_from_relations t w ht hw hgen
  have product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis ℚ t := transcendence_basis_from_generating_algebraic_independent t w ht hw hgen
  obtain ⟨shift_deriv⟩ := h_theta_transform _ n (h_symplectic_invariance k _ n h_finite_type_8)
  have h_injective_21 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have hm_root : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T h_injective_21
  obtain ⟨project_shifted_filter, h_aeval_eq_map⟩ : ∃ project_shifted_filter : Option (Fin (V.M + 1)) → F,
      project_shifted_filter = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : zero_preserving_map w project_shifted_filter := h_aeval_eq_map ▸ divided_difference_is_regular_at_point V θ hb x hx hxb
  rcases iterated_grow_function_height_bound h_eval_eq_15 h_intro_var2 hG h_intro_107 h_lv_zero w hgen (fun l => some (T l)) ht hw none f hf h_det_norm_lower_bound product_valuation_bound_relation_valuation_construction shift_deriv
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) (by omega) F project_shifted_filter hspec
    with hE | hH
  · left
    have hyT : (fun l => project_shifted_filter (some (T l))) = fun l => x (T l) / x b := by subst h_aeval_eq_map; rfl
    rw [hyT] at hE
    refine eval_vanishes_monotone hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact iterate_monotone_teichmuller_lift_construction_3 hG (i := 6) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F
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
    have hG' : G (G^[5] g + d) ≤ G' (g + d) := by
      have ha : G^[5] g ≤ G^[5] (g + d) :=
        iterate_monotone_teichmuller_lift_construction_3 hG (i := 5) (j := 5) le_rfl (Nat.le_add_right g d)
      have w_lower_bound : d ≤ G^[5] (g + d) :=
        iterate_monotone_teichmuller_lift_construction_3 hG (i := 0) (j := 5) (by norm_num) (Nat.le_add_left d g)
      have hsum := sum_le_lift hG ha w_lower_bound
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[5] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact iterate_monotone_teichmuller_lift_construction_3 hG (i := 7) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (pad_with_one w project_shifted_filter) / d :=
          div_le_div_of_nonneg_right hxy finrank_pos_3.le
      _ ≤ G (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') l_pos

end bounded_height_framework.height_bound_valuation_framework
