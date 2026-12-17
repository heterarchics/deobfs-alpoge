module
public import Proofs.commuting_derivations_height
public import Proofs.wronskian_derivation_matrix
public import Proofs.fast_growing_iterate_bounds
public import Proofs.valuation_ring_hom_properties_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open diophantine_approximation_height_bounds Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (choose_witness product_formula_axiom)
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance (product_eval)
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.valuation_height_bounds_2 (derivation_ratio_matrix global_map derivation_from_inverse_matrix_expanded wronskian_det_update_relation iterated_derivation_bound_wronskian_derivation_construction nonarchimedean_one_plus_s)

variable {G : ℕ → ℕ}

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨H, hH, ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩, h3⟩

private theorem ht_nonneg_heights_valuations_kahler_3 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem structure_degree_bound_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g n : ℕ} (hgn : g ≤ n) (hX : X.size_bound_class g) : X.size_bound_class n :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans hgn,
    ⟨fun j => approximation_monotone_in_degree_approximation_ring_operations hgn (hX.size.1 j), fun l => approximation_monotone_in_degree_approximation_ring_operations hgn (hX.size.2.1 l),
      fun i => approximation_monotone_in_degree_approximation_ring_operations hgn (hX.size.2.2 i)⟩⟩

private theorem has_derivatives_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g n r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hgn : g ≤ n)
    (boolean_component_weight : X.vertical_independent g v) : X.vertical_independent n v :=
  ⟨boolean_component_weight.1, boolean_component_weight.2.1, fun a i => approximation_monotone_in_degree_approximation_ring_operations hgn (boolean_component_weight.2.2 a i)⟩

private theorem mono_exponent_x {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g n e e' : ℕ} {J : ℝ} (hgn : g ≤ n) (he : e' ≤ e)
    (hX : X.valuation_compatibility_state_machine_expansion g e J) : X.valuation_compatibility_state_machine_expansion n e' J := by
  obtain ⟨hS, hT, h_smooth_number_bound, symplectic_faithful⟩ := hX
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_smooth_number_bound.1
  have h_result_5 : (g : ℝ) ≤ n := Nat.cast_le.2 hgn
  have coroot_commutes_with_other_e : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  refine ⟨structure_degree_bound_monotone hgn hS, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_result_5 left_kernel_of_one_minus_eps),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_result_5 left_kernel_of_one_minus_eps)⟩,
    ⟨coroot_commutes_with_other_e.trans h_smooth_number_bound.1, fun k => le_trans (mul_le_mul_of_nonneg_right coroot_commutes_with_other_e (ht_nonneg_heights_valuations_kahler_3 _)) (h_smooth_number_bound.2 k)⟩,
    fun f hf => symplectic_faithful f (approximation_monotone_in_degree_approximation_ring_operations he hf)⟩

private def mk_indep_data (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hX : X.size_bound_class g) : alg_indep_data_algebraic_independence_bounding :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.indep }

private theorem height_log_derivative (hS : size_bound_class.entropy_admissibility G) (hD : derivation_extension_and_span_characterization G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.size_bound_class g) (boolean_component_weight : X.vertical_independent g v) (hgn : g ≤ n) {h : X.K}
    (hh : bounded_dependence_with_constant n X.y h) (a : Fin r) : bounded_dependence_with_constant (G^[2] n) X.y (v a h / h) := by
  have h_n_plus_one_x_lt_one := structure_degree_bound_monotone hgn hX
  have h1 : bounded_dependence_with_constant (G n) X.y (v a h) := (hD X n (Fin r) v h_n_plus_one_x_lt_one (has_derivatives_monotone hgn boolean_component_weight)).2.1 a h hh
  have h2 : bounded_dependence_with_constant (G n) X.y h⁻¹ := (hS.1 (mk_indep_data X h_n_plus_one_x_lt_one) n h h hh hh).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 (mk_indep_data X h_n_plus_one_x_lt_one) (G n) _ _ h1 h2).2.1

private theorem derivation_linear_combination_height_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) (hD : derivation_extension_and_span_characterization G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.size_bound_class g) (boolean_component_weight : X.vertical_independent g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, bounded_dependence_with_constant n X.y (f k)) : bounded_dependence_with_constant (G^[3] n) X.y (wronskian_determinant_diophantine_approximation_framework_2_2 v f) := by
  have h_n_plus_one_x_lt_one := structure_degree_bound_monotone hgn hX
  have hr : r ≤ X.s := by simpa using (hD X g (Fin r) v hX boolean_component_weight).1
  have hs : X.s ≤ g := by have := hX.card_le; omega
  have norm_inv_two_real_le_one : Fintype.card (Fin r) ≤ G^[2] n := by
    rw [Fintype.card_fin]; exact (hr.trans hs).trans (hgn.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 n))
  exact (hS.2.1 (mk_indep_data X h_n_plus_one_x_lt_one) (G^[2] n) (Fin r)).2 _ norm_inv_two_real_le_one fun a k => height_log_derivative hS hD hX boolean_component_weight hgn (hf k) a

private theorem vanishing_on_kappa {X : filtration_data_structure_submodule_filtration_floor_decomposition} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (boolean_component_weight : ∀ a, ∀ x ∈ X.κ, v a x = 0) (f : Fin r → X.K) (b : Fin r) : ∀ x ∈ X.κ, global_map v f b x = 0 := by
  intro x hx
  rw [derivation_from_inverse_matrix_expanded]
  simp [boolean_component_weight _ x hx]

private theorem quotient_of_derivation_combination_height_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) (hD : derivation_extension_and_span_characterization G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.size_bound_class g) (boolean_component_weight : X.vertical_independent g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, bounded_dependence_with_constant n X.y (f k)) (rational_in_zmultiples_implies_zero : wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0) (b : Fin r) {h : X.K} (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0)
    (hh : bounded_dependence_with_constant n X.y h) : bounded_dependence_with_constant (G^[5] n) X.y (global_map v f b h) := by
  have h_n_plus_one_x_lt_one := structure_degree_bound_monotone hgn hX
  have fiber_product_construction : global_map v f b h * wronskian_determinant_diophantine_approximation_framework_2_2 v f = h * wronskian_determinant_diophantine_approximation_framework_2_2 v (Function.update f b h) := wronskian_det_update_relation v f rational_in_zmultiples_implies_zero b height_bound_with_discriminant_height_and_lattice_definitions
  have heq : global_map v f b h = h * wronskian_determinant_diophantine_approximation_framework_2_2 v (Function.update f b h) * (wronskian_determinant_diophantine_approximation_framework_2_2 v f)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ rational_in_zmultiples_implies_zero]; exact fiber_product_construction
  have h1 := derivation_linear_combination_height_bound hG hS hD hX boolean_component_weight hgn (f := Function.update f b h) (fun k => by
    by_cases hk : k = b
    · subst hk; simpa using hh
    · simpa [Function.update_apply, hk] using hf k)
  have h2 := derivation_linear_combination_height_bound hG hS hD hX boolean_component_weight hgn hf
  have h3 : bounded_dependence_with_constant (G^[3] n) X.y h := approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 n) hh
  have h4 : bounded_dependence_with_constant (G^[4] n) X.y (h * wronskian_determinant_diophantine_approximation_framework_2_2 v (Function.update f b h)) :=
    (hS.1 (mk_indep_data X h_n_plus_one_x_lt_one) _ _ _ h3 h1).2.1
  have h5 : bounded_dependence_with_constant (G^[4] n) X.y (wronskian_determinant_diophantine_approximation_framework_2_2 v f)⁻¹ := (hS.1 (mk_indep_data X h_n_plus_one_x_lt_one) _ _ _ h2 h2).2.2.2.1
  rw [heq]
  exact (hS.1 (mk_indep_data X h_n_plus_one_x_lt_one) _ _ _ h4 h5).2.1

private theorem polynomial_inequality_final (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) (hD : derivation_extension_and_span_characterization G) (hW : derivation_valuation_bound_derivation_lift_properties G)
    {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.size_bound_class g) (boolean_component_weight : X.vertical_independent g v)
    (hT : ∀ i, X.T i ≠ 0) {f : Fin r → X.K} (hf : ∀ k, bounded_dependence_with_constant g X.y (f k)) (rational_in_zmultiples_implies_zero : wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0) {j : ℕ}
    (hj : j ≤ g) (a : Fin j → Fin r) {x : X.K} (hx : bounded_dependence_with_constant g X.y x) :
    bounded_dependence_with_constant (G^[6] g) X.y (product_eval (global_map v f ∘ a) x) := by
  have h5 : g ≤ G^[5] g := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 5 g
  exact hW X (G^[5] g) j (global_map v f ∘ a) x (structure_degree_bound_monotone h5 hX) (hj.trans h5)
    (fun l => ⟨vanishing_on_kappa boolean_component_weight.1 f (a l),
      fun i => quotient_of_derivation_combination_height_bound hG hS hD hX boolean_component_weight le_rfl hf rational_in_zmultiples_implies_zero (a l) (hT i) (hX.size.2.2 i)⟩)
    (approximation_monotone_in_degree_approximation_ring_operations h5 hx)

private theorem valuation_multiplicative_derivation_lift_properties (option_eval_helper : product_formula_axiom) (w : Option Nat.Primes) (x y : ℚ) :
    weighted_norm_adelic_transcendence_setup w (x * y) = weighted_norm_adelic_transcendence_setup w x * weighted_norm_adelic_transcendence_setup w y := by
  rw [← option_eval_helper.1, map_mul, option_eval_helper.1, option_eval_helper.1]

private theorem valuation_nonneg_derivation_lift_properties (option_eval_helper : product_formula_axiom) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ weighted_norm_adelic_transcendence_setup w x := by
  rw [← option_eval_helper.1]; exact (choose_witness w).nonneg x

private theorem derivation_height_inequality (X : filtration_data_structure_submodule_filtration_floor_decomposition) (option_eval_helper : product_formula_axiom) (E : Finset Nat.Primes) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (v_le_bound_expr : ∀ h ∈ Φ', X.valid_row_add_condition E w h → weighted_norm_adelic_transcendence_setup w (X.z.val (D h)) * V ≤ weighted_norm_adelic_transcendence_setup w (X.z.val h) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (hyA : y ∈ X.z.A) (hDA : y ≠ 0 → D (1 + y⁻¹) ∈ X.z.A) :
    weighted_norm_adelic_transcendence_setup w (X.z.val (D y)) * V ≤ max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val y)) ^ 2 * V' := by
  have hab : ∀ x, weighted_norm_adelic_transcendence_setup w x = choose_witness w x := fun x => (option_eval_helper.1 w x).symm
  simp only [hab] at v_le_bound_expr ⊢
  obtain ⟨t, htv⟩ : ∃ t, X.z.val y = t := ⟨_, rfl⟩
  rw [htv]
  have hM : 1 ≤ max 1 (choose_witness w t) := le_max_left _ _
  have m_eq_n_mul_two_t : choose_witness w t ≤ max 1 (choose_witness w t) := le_max_right _ _
  have hM2 : max 1 (choose_witness w t) ≤ max 1 (choose_witness w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · rw [hy, map_zero, valuation_algebraic_properties_and_monotonicity.valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, h_middle_component, h2Φ⟩ := hmem hy
  have h_det_bound_3 : X.z.val (1 + y) = 1 + t := by
    rw [valuation_algebraic_properties_and_monotonicity.add_preserves_val X.z X.z.A.one_mem hyA, valuation_algebraic_properties_and_monotonicity.valuation_maps_one_to_one_valuation_ring_hom_and_derivations, htv]
  have h_y_neg_one : y = -1 → t = -1 := fun h => by
    rw [← htv, h, valuation_algebraic_properties_and_monotonicity.val_neg_on_sub X.z X.z.A.one_mem, valuation_algebraic_properties_and_monotonicity.valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  by_cases hw : ∃ q, w = some q ∧ q ∉ E
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := option_eval_helper.2.1 q
    have h_valid_row_add : ∀ h, choose_witness (some q) (X.z.val h) = 1 → X.valid_row_add_condition E (some q) h := by
      intro h h1 q' hq' _
      cases hq'
      rw [← option_eval_helper.1]; exact h1
    rcases lt_trichotomy (choose_witness (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := h_y_neg_one (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : choose_witness (some q) (X.z.val (1 + y)) = 1 := by
        rw [h_det_bound_3]; exact nonarchimedean_one_plus_s hna hlt
      have hk := v_le_bound_expr (1 + y) (h_middle_component hne1) (h_valid_row_add _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := v_le_bound_expr y hyΦ (h_valid_row_add _ (by rw [htv]; exact heq))
      rw [htv, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have height_of_finite_family_nonneg : X.z.val y ≠ 0 := by
        intro h; rw [htv] at h; rw [h, map_zero] at hgt; linarith
      obtain ⟨h_compat, hiv⟩ := valuation_algebraic_properties_and_monotonicity.rel_inv_eq_inv_val X.z X.isLocal hyA height_of_finite_family_nonneg
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [h_y_neg_one hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : choose_witness (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have h_filtration_preserved : X.z.val (1 + y⁻¹) = 1 + t⁻¹ := by
        rw [valuation_algebraic_properties_and_monotonicity.add_preserves_val X.z X.z.A.one_mem h_compat, valuation_algebraic_properties_and_monotonicity.valuation_maps_one_to_one_valuation_ring_hom_and_derivations, hiv, htv]
      have hg : choose_witness (some q) (X.z.val (1 + y⁻¹)) = 1 := by
        rw [h_filtration_preserved]; exact nonarchimedean_one_plus_s hna hinv
      have hk := v_le_bound_expr (1 + y⁻¹) (h2Φ hne1) (h_valid_row_add _ hg)
      rw [hg, one_mul] at hk
      have hK : D y = -y ^ 2 * D (1 + y⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      have hy2 : y ^ 2 ∈ X.z.A := X.z.A.pow_mem hyA 2
      have nat_abs_bound : X.z.val (D y) = -t ^ 2 * X.z.val (D (1 + y⁻¹)) := by
        rw [hK, valuation_algebraic_properties_and_monotonicity.valuation_preserves_multiplication_valuation_ring_hom_and_derivations X.z (X.z.A.neg_mem hy2) (hDA hy), valuation_algebraic_properties_and_monotonicity.val_neg_on_sub X.z hy2,
          valuation_algebraic_properties_and_monotonicity.val_preserves_nat_pow X.z hyA, htv]
      rw [nat_abs_bound, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := v_le_bound_expr y hyΦ (fun q hq h_q_exists_5 => absurd ⟨q, hq, h_q_exists_5⟩ hw)
    rw [htv] at hk
    calc _ ≤ choose_witness w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (m_eq_n_mul_two_t.trans hM2) hV'

theorem main_result_49 : auxiliary_condition_implication := by
  intro option_eval_helper _ G G' hL hS _ hD h_degree_bound_28 hW X E Φ S r m g v J hR hΦ boolean_component_weight h_finite hm
  classical
  have hG := hL.1
  have hX := hR.1
  have valuation_subring_integral_2 : ∀ i, X.T i ≠ 0 := fun i => hΦ.2.1 _ (hΦ.2.2 i).1
  have hΦs : ∀ h ∈ Φ, bounded_dependence_with_constant g X.y h := hΦ.1.2
  have is_match_at : ∀ i j, G^[i] (G^[j] g) = G^[i + j] g := fun i j => (Function.iterate_add_apply G i j g).symm
  have hAn : ∀ (k : ℕ) (x : X.K), bounded_dependence_with_constant (G^[k] g) X.y x → k ≤ 99 → x ∈ X.z.A :=
    fun k x hx hk => hR.2.2.2 x (approximation_monotone_in_degree_approximation_ring_operations (hL.le le_rfl hk) hx)
  have hr : r ≤ g := by
    have h1 : r ≤ X.s := by simpa using (hD X g (Fin r) v hX boolean_component_weight).1
    have := hX.card_le; omega
  let P : Finset (Fin r → X.K) := (Fintype.piFinset fun _ => Φ).filter fun f => wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => product_eval (global_map v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have hP : ∀ f ∈ P, (∀ k, f k ∈ Φ) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0 := fun f hf => by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf; exact hf
  have phi_nonzero : ∀ h ∈ Φ', h ≠ 0 := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact hΦ.2.1 h h1
    · exact (Finset.mem_filter.1 h1).2
  have h_pair_in_s : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have h_product_eval : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, product_eval (global_map v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  have bounded_dependence_iterated : ∀ y ∈ Y, bounded_dependence_with_constant (G^[6] g) X.y y := by
    intro y hy
    simp only [Y, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and] at hy
    obtain ⟨f, hf, j, hj, a, x, hx, rfl⟩ := hy
    exact polynomial_inequality_final hG hS hD hW hX boolean_component_weight valuation_subring_integral_2 (fun k => hΦs _ ((hP f hf).1 k)) (hP f hf).2 (by omega) a
      (h_finite.2 x hx)
  have bounded_dependence_9 : ∀ h ∈ Φ', bounded_dependence_with_constant (G^[8] g) X.y h := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g) (hΦs h h1)
    · obtain ⟨h2, -⟩ := Finset.mem_filter.1 h1
      obtain ⟨y, hy, h3⟩ := Finset.mem_biUnion.1 h2
      have e6_weight_finset := bounded_dependence_iterated y hy
      have block_matrix_decomposition_2 := hS.1 (mk_indep_data X hX) (G^[6] g) y y e6_weight_finset e6_weight_finset
      have s1 : bounded_dependence_with_constant (G^[7] g) X.y 1 := by
        have h1 : ((1 : ℤ) : X.K) = 1 := Int.cast_one
        rw [← h1]
        exact block_matrix_decomposition_2.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
      have h_bounded_dependence_14 : bounded_dependence_with_constant (G^[7] g) X.y y⁻¹ := block_matrix_decomposition_2.2.2.2.1
      have e7_weight_finset : bounded_dependence_with_constant (G^[7] g) X.y y := approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) e6_weight_finset
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl | rfl
      · exact approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) e6_weight_finset
      · exact (hS.1 (mk_indep_data X hX) _ _ _ s1 e7_weight_finset).1
      · exact approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) h_bounded_dependence_14
      · exact (hS.1 (mk_indep_data X hX) _ _ _ s1 h_bounded_dependence_14).1
  have hinner : ∀ f : Fin r → X.K, ((Finset.range m).biUnion fun j =>
      (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => product_eval (global_map v f ∘ a) x).card ≤
      m * ((r + 1) ^ m * S.card) := by
    intro f
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ j ∈ Finset.range m, (r + 1) ^ m * S.card := Finset.sum_le_sum fun j hj => by
          refine Finset.card_biUnion_le.trans ?_
          calc _ ≤ ∑ a : Fin j → Fin r, S.card := Finset.sum_le_sum fun a _ => Finset.card_image_le
            _ = r ^ j * S.card := by simp
            _ ≤ (r + 1) ^ m * S.card := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ r) j).trans
                (Nat.pow_le_pow_right (Nat.succ_pos r) (Finset.mem_range.1 hj).le))
      _ = m * ((r + 1) ^ m * S.card) := by simp
  have h_second_6 : P.card ≤ Φ.card ^ r := (Finset.card_filter_le _ _).trans (by simp [Fintype.card_piFinset])
  have card_bound_9 : Y.card ≤ Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun f _ => hinner f).trans ?_)
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ h_second_6
  have hcard : Φ'.card ≤ G^[8] g := by
    have h1 : Φ'.card ≤ Φ.card + 4 * Y.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
      calc _ ≤ ∑ y ∈ Y, 4 := Finset.sum_le_sum fun y _ => Finset.card_le_four
        _ = 4 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hN : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    have forall_degree_cond : Φ.card ≤ g := hΦ.1.1
    have hSc : S.card ≤ g := h_finite.1
    have a1 : Φ.card ^ r ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) r)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a2 : (r + 1) ^ m ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) m)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a3 : S.card ≤ G^[1] g := hSc.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g)
    have a_le_t_minus_invR_times_J_with_Q : (r + 1) ^ m * S.card ≤ G^[2] g := hG.entropy_subadditive a2 a3
    have ackermann_bound_by_A : m * ((r + 1) ^ m * S.card) ≤ G^[3] g := hG.entropy_subadditive (hm.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g)) a_le_t_minus_invR_times_J_with_Q
    have iterate_ack_four_le_ack_six : Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) ≤ G^[4] g := hG.entropy_subadditive (hG.up a1 (by norm_num)) ackermann_bound_by_A
    have a7 : 4 * Y.card ≤ G^[5] g :=
      hG.entropy_subadditive ((Nat.le_add_left 4 g).trans (hG.sum_le_iterate_bound 4 g)) (card_bound_9.trans iterate_ack_four_le_ack_six)
    have iterated_ackermann_bound_galois_descent_iterated_bounds : Φ.card + 4 * Y.card ≤ G^[6] g := hG.c_plus_8_le_C (forall_degree_cond.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 5 g)) a7
    exact h1.trans (hG.up iterated_ackermann_bound_galois_descent_iterated_bounds (by norm_num))
  have h_pos_zero_two : ∀ n, G^[8] g ≤ n → X.fiber_data_structure n Φ' := fun n hn =>
    ⟨⟨hcard.trans hn, fun h hh => approximation_monotone_in_degree_approximation_ring_operations hn (bounded_dependence_9 h hh)⟩, phi_nonzero,
      fun i => ⟨hsub (hΦ.2.2 i).1, hsub (hΦ.2.2 i).2.1, hsub (hΦ.2.2 i).2.2⟩⟩
  have h_witness_4 : X.valuation_compatibility_state_machine_expansion g (G g) J := mono_exponent_x le_rfl (hL.le (i := 1) le_rfl (by norm_num)) hR
  have h_r_le_8d : X.valuation_compatibility_state_machine_expansion (G^[8] g) (G (G^[8] g)) J := by
    refine mono_exponent_x (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g) ?_ hR
    have : G (G^[8] g) = G^[9] g := by rw [← Function.iterate_succ_apply' G 8 g]
    rw [this]; exact hL.le le_rfl (by norm_num)
  have trivial_implication_homogeneous_dimension_and_transcendence := (h_degree_bound_28 X E Φ g (Fin r) v J h_witness_4 hΦ boolean_component_weight).1
  have h_deriv_bound_5 := (h_degree_bound_28 X E Φ' (G^[8] g) (Fin r) v J h_r_le_8d (h_pos_zero_two _ le_rfl) (has_derivatives_monotone (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g) boolean_component_weight)).1
  refine ⟨Φ', h_pos_zero_two _ (hL.le le_rfl (by norm_num)), hsub, ?_⟩
  intro w
  obtain ⟨norm_sum_positive, ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero, h_scalar_det_zero, hV0⟩, -⟩ := trivial_implication_homogeneous_dimension_and_transcendence w
  obtain ⟨-, -, hle'⟩ := h_deriv_bound_5 w
  have h_ackermann_mem : pair_zero_eq_encode_decode_state ∈ P := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => (rational_in_zmultiples_implies_zero k).1, h_scalar_det_zero⟩
  have bounded_dependence_iterate : ∀ k, bounded_dependence_with_constant (G^[8] g) X.y (pair_zero_eq_encode_decode_state k) :=
    fun k => approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g) (hΦs _ (rational_in_zmultiples_implies_zero k).1)
  have det_diag_product : (derivation_ratio_matrix v pair_zero_eq_encode_decode_state).det ≠ 0 := h_scalar_det_zero
  refine ⟨pair_zero_eq_encode_decode_state, (derivation_ratio_matrix v pair_zero_eq_encode_decode_state)⁻¹, rational_in_zmultiples_implies_zero, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 det_diag_product), ?_⟩
  intro x hx hx1 a
  change weighted_norm_adelic_transcendence_setup w (X.z.val (product_eval (global_map v pair_zero_eq_encode_decode_state ∘ a) x)) * X.max_det_norm E Φ v w ^ 2 ^ m ≤
    X.max_det_norm E Φ' v w ^ 2 ^ m
  obtain ⟨V, deriv_norm_bound⟩ : ∃ V, X.max_det_norm E Φ v w = V := ⟨_, rfl⟩
  obtain ⟨V', h_param_bound_2⟩ : ∃ V', X.max_det_norm E Φ' v w = V' := ⟨_, rfl⟩
  rw [deriv_norm_bound] at norm_sum_positive hV0
  rw [deriv_norm_bound, h_param_bound_2]
  simp only [h_param_bound_2] at hle'
  have h_exp_v_ge_one : V ≤ V' := by
    rw [hV0]; exact hle' pair_zero_eq_encode_decode_state fun k => ⟨hsub (rational_in_zmultiples_implies_zero k).1, (rational_in_zmultiples_implies_zero k).2⟩
  have h_eval_in_a : ∀ b, ∀ h ∈ Φ', global_map v pair_zero_eq_encode_decode_state b h ∈ X.z.A := by
    intro b h hh
    have hs := quotient_of_derivation_combination_height_bound hG hS hD hX boolean_component_weight (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g) bounded_dependence_iterate h_scalar_det_zero b (phi_nonzero h hh) (bounded_dependence_9 h hh)
    rw [is_match_at] at hs
    exact hAn (5 + 8) _ hs (by norm_num)
  have v_le_bound_expr : ∀ b : Fin r, ∀ h ∈ Φ', X.valid_row_add_condition E w h →
      weighted_norm_adelic_transcendence_setup w (X.z.val (global_map v pair_zero_eq_encode_decode_state b h)) * V ≤ weighted_norm_adelic_transcendence_setup w (X.z.val h) * V' := by
    intro b h hh h_factor_nonzero
    have height_bound_with_discriminant_height_and_lattice_definitions := phi_nonzero h hh
    have h_update_col : ∀ k, bounded_dependence_with_constant (G^[8] g) X.y (Function.update pair_zero_eq_encode_decode_state b h k) := fun k => by
      by_cases hk : k = b
      · subst hk; simpa using bounded_dependence_9 h hh
      · simpa [Function.update_apply, hk] using bounded_dependence_iterate k
    have double_poly_map : wronskian_determinant_diophantine_approximation_framework_2_2 v pair_zero_eq_encode_decode_state ∈ X.z.A :=
      hAn 3 _ (derivation_linear_combination_height_bound hG hS hD hX boolean_component_weight le_rfl fun k => hΦs _ (rational_in_zmultiples_implies_zero k).1) (by norm_num)
    have implication_chain_3 : h ∈ X.z.A := hAn 8 _ (bounded_dependence_9 h hh) (by norm_num)
    have galois_division_valuation : wronskian_determinant_diophantine_approximation_framework_2_2 v (Function.update pair_zero_eq_encode_decode_state b h) ∈ X.z.A := by
      have hs := derivation_linear_combination_height_bound hG hS hD hX boolean_component_weight (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g) h_update_col
      rw [is_match_at] at hs
      exact hAn (3 + 8) _ hs (by norm_num)
    have fiber_product_construction : global_map v pair_zero_eq_encode_decode_state b h * wronskian_determinant_diophantine_approximation_framework_2_2 v pair_zero_eq_encode_decode_state = h * wronskian_determinant_diophantine_approximation_framework_2_2 v (Function.update pair_zero_eq_encode_decode_state b h) :=
      wronskian_det_update_relation v pair_zero_eq_encode_decode_state h_scalar_det_zero b height_bound_with_discriminant_height_and_lattice_definitions
    have hv' := congrArg (fun z => weighted_norm_adelic_transcendence_setup w (X.z.val z)) fiber_product_construction
    simp only [valuation_algebraic_properties_and_monotonicity.valuation_preserves_multiplication_valuation_ring_hom_and_derivations X.z (h_eval_in_a b h hh) double_poly_map, valuation_algebraic_properties_and_monotonicity.valuation_preserves_multiplication_valuation_ring_hom_and_derivations X.z implication_chain_3 galois_division_valuation, valuation_multiplicative_derivation_lift_properties option_eval_helper] at hv'
    have bound_monotone_exponent : weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v (Function.update pair_zero_eq_encode_decode_state b h))) ≤ V' := by
      refine hle' _ fun k => ?_
      by_cases hk : k = b
      · subst hk; simpa using ⟨hh, h_factor_nonzero⟩
      · simpa [Function.update_apply, hk] using (⟨hsub (rational_in_zmultiples_implies_zero k).1, (rational_in_zmultiples_implies_zero k).2⟩ : pair_zero_eq_encode_decode_state k ∈ Φ' ∧ X.valid_row_add_condition E w (pair_zero_eq_encode_decode_state k))
    rw [hV0, hv']
    exact mul_le_mul_of_nonneg_left bound_monotone_exponent (valuation_nonneg_derivation_lift_properties option_eval_helper _ _)
  have reduce_polynomial_identity_to_S : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      weighted_norm_adelic_transcendence_setup w (X.z.val (global_map v pair_zero_eq_encode_decode_state b (product_eval (global_map v pair_zero_eq_encode_decode_state ∘ a) x))) ≤
        V' / V * max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val (product_eval (global_map v pair_zero_eq_encode_decode_state ∘ a) x))) ^ 2 := by
    intro j hj a b
    have term_ewocce := h_product_eval pair_zero_eq_encode_decode_state h_ackermann_mem j hj a x hx
    have hyA : product_eval (global_map v pair_zero_eq_encode_decode_state ∘ a) x ∈ X.z.A := hAn 6 _ (bounded_dependence_iterated _ term_ewocce) (by norm_num)
    have hDA : product_eval (global_map v pair_zero_eq_encode_decode_state ∘ a) x ≠ 0 → global_map v pair_zero_eq_encode_decode_state b (1 + (product_eval (global_map v pair_zero_eq_encode_decode_state ∘ a) x)⁻¹) ∈ X.z.A := by
      intro hy0
      by_cases h1 : 1 + (product_eval (global_map v pair_zero_eq_encode_decode_state ∘ a) x)⁻¹ = 0
      · rw [h1, map_zero]; exact X.z.A.zero_mem
      · exact h_eval_in_a b _ ((h_pair_in_s _ term_ewocce hy0).2.2 h1)
    have h := derivation_height_inequality X option_eval_helper E w Φ' (global_map v pair_zero_eq_encode_decode_state b) V V' (norm_sum_positive.le.trans h_exp_v_ge_one) (v_le_bound_expr b) _ (h_pair_in_s _ term_ewocce) hyA hDA
    rw [div_mul_eq_mul_div, le_div_iff₀ norm_sum_positive]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ norm_sum_positive, one_mul]; exact h_exp_v_ge_one
  have hch := iterated_derivation_bound_wronskian_derivation_construction (global_map v pair_zero_eq_encode_decode_state) (fun z => weighted_norm_adelic_transcendence_setup w (X.z.val z)) (fun z => valuation_nonneg_derivation_lift_properties option_eval_helper _ _) he
    hx1 reduce_polynomial_identity_to_S m le_rfl a
  have h_poly_coeff_nonneg := valuation_nonneg_derivation_lift_properties option_eval_helper w (X.z.val (product_eval (global_map v pair_zero_eq_encode_decode_state ∘ a) x))
  have h1 : weighted_norm_adelic_transcendence_setup w (X.z.val (product_eval (global_map v pair_zero_eq_encode_decode_state ∘ a) x)) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right h_poly_coeff_nonneg he) hch
  calc weighted_norm_adelic_transcendence_setup w (X.z.val (product_eval (global_map v pair_zero_eq_encode_decode_state ∘ a) x)) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (pow_pos norm_sum_positive _).le
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (pow_pos norm_sum_positive _).ne']

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
