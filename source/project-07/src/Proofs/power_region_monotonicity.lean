module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial
open scoped Polynomial

namespace power_region_monotonicity_swap

lemma set_monotone_in_kappa_c {lam : ℚ} {κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    single_map_equivalence_data lam κ c ⊆ single_map_equivalence_data lam κ₁ c₁ := by
  rintro z ⟨h1, h2, h3⟩
  have boolean_component_weight : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg boolean_component_weight.le _)), by linarith⟩

lemma set_monotone_in_kappa_c_with_a {lam : ℚ} {a κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    approximate_power_region lam a κ c ⊆ approximate_power_region lam a κ₁ c₁ := by
  rintro z ⟨h1, h2⟩
  have boolean_component_weight : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg boolean_component_weight.le _)), by linarith⟩

lemma set_monotone_in_lambda {lam h_poly_witness : ℚ} {κ c : ℝ} (hl : h_poly_witness ≤ lam) (hκ : 0 ≤ κ) (hc : 1 ≤ c) :
    single_map_equivalence_data h_poly_witness κ c ⊆ single_map_equivalence_data lam κ c := by
  rintro z ⟨h1, h2, h3⟩
  have boolean_component_weight : 1 ≤ (z.2 : ℝ) := by linarith
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hκ), h3⟩
  exact Real.rpow_le_rpow_of_exponent_le boolean_component_weight (by exact_mod_cast hl)

lemma subset_monotone_in_lambda {lam h_poly_witness : ℚ} {S : Set (ℚ × ℚ)} (hl : h_poly_witness ≤ lam) (h : support_function_maximizer_membership (single_map_equivalence_data lam) (· ⊆ S)) :
    support_function_maximizer_membership (single_map_equivalence_data h_poly_witness) (· ⊆ S) := by
  obtain ⟨κ, c, hκ, hc, hS⟩ := h
  refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
  exact (set_monotone_in_lambda hl hκ.le (le_max_right _ _)).trans
    ((set_monotone_in_kappa_c le_rfl (le_max_left _ _) hc.le).trans hS)

lemma exists_power_dominates_linear {d : ℝ} (hd : 0 < d) (X : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ v : ℝ, c ≤ v → X ≤ v ^ d := by
  refine ⟨max 1 (max X 0 ^ d⁻¹), le_max_left _ _, fun v boolean_component_weight => ?_⟩
  have h0 : 0 ≤ max X 0 ^ d⁻¹ := Real.rpow_nonneg (le_max_right _ _) _
  calc X ≤ max X 0 := le_max_left _ _
    _ = (max X 0 ^ d⁻¹) ^ d := (Real.rpow_inv_rpow (le_max_right _ _) hd.ne').symm
    _ ≤ v ^ d := Real.rpow_le_rpow h0 ((le_max_right _ _).trans boolean_component_weight) hd.le

lemma subset_monotone_strict_with_shift {lam h_poly_witness : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)} (hl : h_poly_witness < lam) (ha : 0 < a)
    (h : support_function_maximizer_membership (single_map_equivalence_data lam) (· ⊆ S)) : support_function_maximizer_membership (approximate_power_region h_poly_witness a) (· ⊆ S) := by
  obtain ⟨infinite_place_coefficient_data, c₀, h_second_component_4, hc₀, hS⟩ := h
  obtain ⟨c₁, hc₁, boolean_component_weight⟩ := exists_power_dominates_linear (d := (lam : ℝ) - h_poly_witness) (by
    have : (h_poly_witness : ℝ) < lam := by exact_mod_cast hl
    linarith) (3 * a / (2 * infinite_place_coefficient_data))
  refine ⟨a / 2, max c₀ c₁, by positivity, lt_max_of_lt_left hc₀, ?_⟩
  refine Set.Subset.trans ?_ hS
  rintro z ⟨h1, h2⟩
  have h_deriv_bound_7 := le_max_left c₀ c₁
  have tag_minus_scaled_lt_c := le_max_right c₀ c₁
  have h_v_pos : 0 < (z.2 : ℝ) := by linarith
  have hp : 0 < (z.2 : ℝ) ^ (h_poly_witness : ℝ) := Real.rpow_pos_of_pos h_v_pos _
  have hsplit :
      (z.2 : ℝ) ^ (lam : ℝ) = (z.2 : ℝ) ^ (h_poly_witness : ℝ) * (z.2 : ℝ) ^ ((lam : ℝ) - h_poly_witness) := by
    rw [← Real.rpow_add h_v_pos]
    congr 1
    ring
  have hX := boolean_component_weight (z.2 : ℝ) (by linarith)
  have hX' : 3 * a / 2 ≤ infinite_place_coefficient_data * (z.2 : ℝ) ^ ((lam : ℝ) - h_poly_witness) := by
    have e : 3 * a / 2 = infinite_place_coefficient_data * (3 * a / (2 * infinite_place_coefficient_data)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hX h_second_component_4.le
  obtain ⟨h_abs_bound_3, h2b⟩ := abs_le.mp h1
  refine ⟨?_, ?_, by linarith⟩
  · have : (0 : ℝ) < z.1 := by nlinarith
    exact_mod_cast this
  · rw [hsplit]
    nlinarith

abbrev swap_algebra_equiv : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

lemma rename_swap_eq_snd (z : ℚ × ℚ) : half_module swap_algebra_equiv z = (z.2, z.1) := by
  simp [half_module, ev, swap_algebra_equiv, Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma degree_le_one_implies_predicate {f : lie_adjoint_and_bilinear_forms} {lam : ℚ} {S : Set (ℚ × ℚ)} (is_homogeneous_2 : 0 < lam)
    (hS : support_function_maximizer_membership (single_map_equivalence_data lam) (· ⊆ S)) (hd : f.degreeOf 1 ≤ 1) : asymptotic_ray_in_set f S := by
  obtain ⟨κ, c₀, hκ, hc₀, hsub⟩ := hS
  refine ⟨swap_algebra_equiv, 0, ?_, ?_, ?_⟩
  · rw [rename_swap_eq_snd]
    rfl
  · have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    simpa [swap_algebra_equiv, h] using hd
  · intro c hc
    obtain ⟨c₁, hc₁, boolean_component_weight⟩ := exists_power_dominates_linear (d := (lam : ℝ)) (by exact_mod_cast is_homogeneous_2) (c / κ)
    refine ⟨(⌈max c₀ c₁⌉₊ : ℚ), fun t ht => hsub ?_⟩
    rw [rename_swap_eq_snd]
    have ht' : max c₀ c₁ < (t : ℝ) := by
      have h1 : max c₀ c₁ ≤ (⌈max c₀ c₁⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈max c₀ c₁⌉₊ : ℚ) : ℝ) < (t : ℝ) := by exact_mod_cast ht
      push_cast at h2
      linarith
    have hX := boolean_component_weight (t : ℝ) (by linarith [le_max_right c₀ c₁])
    refine ⟨hc, ?_, by linarith [le_max_left c₀ c₁]⟩
    rw [div_le_iff₀ hκ] at hX
    linarith

lemma union_of_covering_sets (hL : filter_properties_axiom) {f : lie_adjoint_and_bilinear_forms} (R : Finset ℝ) (T : ℝ → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, bounded_value_set_cardinality f (T a)) : bounded_value_set_cardinality f {z | ∃ a ∈ R, z ∈ T a} := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    refine (hL f).1 _ _ ?_ ((hL f).2.2 0).1
    rintro z ⟨a, ha, -⟩
    simp at ha
  | insert a R ha ih =>
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
    rintro z ⟨b, hb, hz⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl hz
    · exact Or.inr ⟨b, hb, hz⟩

lemma exists_uniform_cone_parameters (hL : filter_properties_axiom) {f : lie_adjoint_and_bilinear_forms} {lam : ℚ} (R : Finset ℝ)
    (h : ∀ a ∈ R, support_function_maximizer_membership (approximate_power_region lam a) (bounded_value_set_cardinality f)) : ∃ infinite_place_coefficient_data c₀ : ℝ, 0 < infinite_place_coefficient_data ∧ 1 ≤ c₀ ∧
      ∀ κ c : ℝ, κ ≤ infinite_place_coefficient_data → c₀ ≤ c → ∀ a ∈ R, bounded_value_set_cardinality f (approximate_power_region lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, le_rfl, fun _ _ _ _ a ha => by simp at ha⟩
  | insert a R ha ih =>
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min κ₁ κ₂, max c₁ c₂, lt_min hκ₁ hκ₂, le_max_of_le_right hc₂, fun κ c hκ hc b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hL f).1 _ _ (set_monotone_in_kappa_c_with_a (hκ.trans (min_le_left _ _))
        ((le_max_left _ _).trans hc) hc₁.le) h₁
    · exact h₂ κ c (hκ.trans (min_le_right _ _)) ((le_max_right _ _).trans hc) b hb

lemma bounded_subset_monotone {f : lie_adjoint_and_bilinear_forms} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hd : is_bounded_below f S') :
    is_bounded_below f S := by
  obtain ⟨c, hc, hd⟩ := hd
  exact ⟨c, hc, fun z hz => hd z (h hz)⟩

lemma domain_implies_predicate_on_subset (hM : degree_bound_positive_set) {f : lie_adjoint_and_bilinear_forms} {lam : ℚ} {κ c : ℝ} {D : Set (ℚ × ℚ)}
    (h3 : 3 ≤ f.totalDegree) (h1 : 2 ≤ f.degreeOf 1) (h_x_eq_m : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (hc : 1 ≤ c) (hD : D ⊆ single_map_equivalence_data lam κ c) (hdom : is_bounded_below f D) : bounded_value_set_cardinality f D := by
  refine hM f D hdom (fun z hz => ⟨(hD hz).1, ?_⟩) h3 h1 ?_
  · have := (hD hz).2.2
    have : (0 : ℝ) < z.2 := by linarith
    exact_mod_cast this
  · rcases h_x_eq_m with hl | h0
    · refine Or.inr ⟨(⌈max κ 0⌉₊ : ℚ), fun z hz => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hD hz
      have boolean_component_weight : 1 ≤ (z.2 : ℝ) := by linarith
      have house_pow_le_pow_house : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le boolean_component_weight (show (lam : ℝ) ≤ 1 by exact_mod_cast hl)
      have hκ : max κ 0 ≤ (⌈max κ 0⌉₊ : ℝ) := Nat.le_ceil _
      have key : (z.1 : ℝ) ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := by
        calc (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) := h2
          _ ≤ max κ 0 * (z.2 : ℝ) ^ (lam : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ max κ 0 * z.2 := mul_le_mul_of_nonneg_left house_pow_le_pow_house (le_max_right _ _)
          _ ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := mul_le_mul_of_nonneg_right hκ (by linarith)
      exact_mod_cast key
    · exact Or.inl h0

def cons_zero_extend (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) : Finset ℝ :=
  ((of_option f lam μ).map (algebraMap ℚ ℝ)).roots.toFinset.filter (fun a => 0 < a)

lemma positive_root_in_finset {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} {a : ℝ} (ha : 0 < a) (hm : 0 < summand_weight f lam μ a) :
    a ∈ cons_zero_extend f lam μ := by
  rw [summand_weight, Polynomial.rootMultiplicity_pos'] at hm
  simp only [cons_zero_extend, Finset.mem_filter, Multiset.mem_toFinset]
  exact ⟨Polynomial.mem_roots'.mpr hm, ha⟩

lemma root_finset_properties {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} {a : ℝ} (ha : a ∈ cons_zero_extend f lam μ) :
    0 < a ∧ 1 ≤ summand_weight f lam μ a := by
  simp only [cons_zero_extend, Finset.mem_filter, Multiset.mem_toFinset] at ha
  refine ⟨ha.2, ?_⟩
  rw [summand_weight, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Polynomial.rootMultiplicity_pos']
  exact Polynomial.mem_roots'.mp ha.1

lemma root_multiplicity_degree_bound_power_region_monotonicity_swap (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a : ℝ) :
    summand_weight f lam μ a ≤ (of_option f lam μ).natDegree := by
  classical
  rw [summand_weight, ← Polynomial.count_roots, ← Polynomial.natDegree_map (algebraMap ℚ ℝ)]
  exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)

lemma main_disjunction_result (hL : filter_properties_axiom) (hN : lambda_mu_decomposition) (hM : degree_bound_positive_set) (hT : rational_degree_inductive_step)
    {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} (htop : good_configuration_coupling_entropy_bounds f lam μ) (is_homogeneous_2 : 0 < lam)
    (h_coupling_entropy_2 : ∀ (g : lie_adjoint_and_bilinear_forms) (l ν : ℚ), good_configuration_coupling_entropy_bounds g l ν → 0 < l →
      (of_option g l ν).natTrailingDegree < (of_option f lam μ).natTrailingDegree → base_case_inductive_step g l)
    (h_coupling_entropy : ∀ (g : lie_adjoint_and_bilinear_forms) (n : ℕ) (ν : ℚ), good_configuration_coupling_entropy_bounds g n ν → 1 ≤ n →
      (of_option g n ν).natTrailingDegree = (of_option f lam μ).natTrailingDegree → (n : ℚ) < lam →
        base_case_inductive_step g n)
    {S : Set (ℚ × ℚ)} (hS : support_function_maximizer_membership (single_map_equivalence_data lam) (· ⊆ S))
    (hsub : (3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ field_setup S)
    (h3 : 3 ≤ f.totalDegree) (moller_column_decomposition : 2 ≤ f.degreeOf 1) (h_x_eq_m : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) :
    support_function_maximizer_membership (single_map_equivalence_data lam) (bounded_value_set_cardinality f) ∨ schneider_transcendence_height f S := by
  by_cases homogeneous_submodule_as_span : schneider_transcendence_height f S
  · exact Or.inr homogeneous_submodule_as_span
  left
  rcases hN f lam μ htop is_homogeneous_2 with
    ⟨A, κ, c, hκ, hc, hdom⟩ | ⟨h_poly_witness, μ', generator_difference, hl'l, h_in_ideal_prod, h_deriv_degree_le, h_trace_eq_rank, κ, hκ, hκ'⟩
  · refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
    have hD : bounded_value_set_cardinality f (single_map_equivalence_data lam κ (max c 1) ∩ {z | A < z.1}) :=
      domain_implies_predicate_on_subset hM h3 moller_column_decomposition h_x_eq_m (le_max_right _ _) Set.inter_subset_left
        (bounded_subset_monotone
          (Set.inter_subset_inter_left _ (set_monotone_in_kappa_c le_rfl (le_max_left _ _) hc.le)) hdom)
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hD ((hL f).2.2 A).1)
    intro z hz
    by_cases hA : A < z.1
    · exact Or.inl ⟨hz, hA⟩
    · right
      change |z.1| ≤ A
      rw [abs_of_pos hz.1]
      exact le_of_not_gt hA
  ·
    have h_degree_or_bound : h_poly_witness ≤ 1 ∨ 2 ≤ f.degreeOf 0 := h_x_eq_m.imp_left fun h => hl'l.le.trans h
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h_maximizer⟩ : support_function_maximizer_membership (single_map_equivalence_data h_poly_witness) (bounded_value_set_cardinality f) := by
      have h_support_subset : (3 ≤ f.totalDegree ∧ h_poly_witness ≤ 1) ∨ field_setup S :=
        hsub.imp_left fun h => ⟨h.1, hl'l.le.trans h.2⟩
      rcases h_coupling_entropy_2 f h_poly_witness μ' h_in_ideal_prod generator_difference h_trace_eq_rank S (subset_monotone_in_lambda hl'l.le hS) h_support_subset with h | h | h
      · exact h
      · exact absurd h homogeneous_submodule_as_span
      · exfalso
        rcases h_x_eq_m with h' | h'
        · exact h.1 ⟨h3, hl'l.le.trans h'⟩
        · omega
    have hR : ∀ a ∈ cons_zero_extend f h_poly_witness μ', support_function_maximizer_membership (approximate_power_region h_poly_witness a) (bounded_value_set_cardinality f) := by
      intro a ha
      obtain ⟨ha0, hk⟩ := root_finset_properties ha
      have theorem_implies : summand_weight f h_poly_witness μ' a ≤ (of_option f lam μ).natTrailingDegree :=
        h_deriv_degree_le ▸ root_multiplicity_degree_bound_power_region_monotonicity_swap f h_poly_witness μ' a
      refine (hT f h_poly_witness μ' a S h_in_ideal_prod generator_difference ha0 hk (subset_monotone_strict_with_shift hl'l ha0 hS) h3 moller_column_decomposition h_degree_or_bound
        fun g n ν divisibility_property_for_object hn pred_trace neg_low_s => ?_).resolve_right homogeneous_submodule_as_span
      rcases lt_or_eq_of_le theorem_implies with hlt | heq
      · exact h_coupling_entropy_2 g n ν divisibility_property_for_object (by exact_mod_cast hn) (pred_trace ▸ hlt)
      · rcases neg_low_s with hn' | hlt'
        · exact h_coupling_entropy g n ν divisibility_property_for_object hn (pred_trace.trans heq) (hn' ▸ hl'l)
        · exfalso
          rw [h_deriv_degree_le] at hlt'
          omega
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h_cone_params⟩ := exists_uniform_cone_parameters hL (cons_zero_extend f h_poly_witness μ') hR
    obtain ⟨c, hc, hdom⟩ := hκ' (min κ₁ κ₂) (lt_min hκ₁ hκ₂)
    set κ' := min κ₁ κ₂ with kappa_min_proof
    set c' := max (max c c₁) c₂ with h_def_c
    have h_sum_bound_11 : c ≤ c' := (le_max_left _ _).trans (le_max_left _ _)
    have h_c_le_c_prime : c₁ ≤ c' := (le_max_right _ _).trans (le_max_left _ _)
    have c2_le_c_prime : c₂ ≤ c' := le_max_right _ _
    have b_comp_c_le_one : 1 ≤ c' := hc₂.trans c2_le_c_prime
    refine ⟨κ, c', hκ, by linarith, ?_⟩
    have hDs :
        bounded_value_set_cardinality f ((single_map_equivalence_data lam κ c \ (single_map_equivalence_data h_poly_witness κ' c ∪ critical_set_definition f h_poly_witness μ' κ' c)) ∩ single_map_equivalence_data lam κ c') :=
      domain_implies_predicate_on_subset hM h3 moller_column_decomposition h_x_eq_m b_comp_c_le_one Set.inter_subset_right
        (bounded_subset_monotone Set.inter_subset_left hdom)
    have hTs : bounded_value_set_cardinality f {z | ∃ a ∈ cons_zero_extend f h_poly_witness μ', z ∈ approximate_power_region h_poly_witness a κ' c'} :=
      union_of_covering_sets hL _ _ fun a ha => h_cone_params κ' c' (min_le_right _ _) c2_le_c_prime a ha
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hDs ((hL f).2.1 _ _ h_maximizer hTs))
    intro z hz
    by_cases hH : z ∈ single_map_equivalence_data h_poly_witness κ' c
    · right; left
      obtain ⟨h1, h2, -⟩ := hH
      have boolean_component_weight : 0 < (z.2 : ℝ) := by linarith [hz.2.2]
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg boolean_component_weight.le _)), by linarith [hz.2.2]⟩
    by_cases w_matrix_bound : z ∈ critical_set_definition f h_poly_witness μ' κ' c
    · right; right
      obtain ⟨a, ha, hm, ht⟩ := w_matrix_bound
      exact ⟨a, positive_root_in_finset ha hm, ht.1, hz.2.2⟩
    · left
      exact ⟨⟨set_monotone_in_kappa_c le_rfl h_sum_bound_11 hc.le hz, fun h => h.elim hH w_matrix_bound⟩, hz⟩

lemma succ_construction (hL : filter_properties_axiom) (hN : lambda_mu_decomposition) (hM : degree_bound_positive_set) (hD : low_degree_trichotomy) (hT : rational_degree_inductive_step)
    {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} (htop : good_configuration_coupling_entropy_bounds f lam μ) (is_homogeneous_2 : 0 < lam)
    (h_coupling_entropy_2 : ∀ (g : lie_adjoint_and_bilinear_forms) (l ν : ℚ), good_configuration_coupling_entropy_bounds g l ν → 0 < l →
      (of_option g l ν).natTrailingDegree < (of_option f lam μ).natTrailingDegree → base_case_inductive_step g l)
    (h_coupling_entropy : ∀ (g : lie_adjoint_and_bilinear_forms) (n : ℕ) (ν : ℚ), good_configuration_coupling_entropy_bounds g n ν → 1 ≤ n →
      (of_option g n ν).natTrailingDegree = (of_option f lam μ).natTrailingDegree → (n : ℚ) < lam →
        base_case_inductive_step g n) :
    base_case_inductive_step f lam := by
  intro S hS hsub
  by_cases moller_column_decomposition : f.degreeOf 1 ≤ 1
  · exact Or.inr (Or.inl (Or.inl (degree_le_one_implies_predicate is_homogeneous_2 hS moller_column_decomposition)))
  have h_mul_le_mul_13 : 2 ≤ f.degreeOf 1 := by omega
  by_cases hA : 3 ≤ f.totalDegree ∧ lam ≤ 1
  · rcases main_disjunction_result hL hN hM hT htop is_homogeneous_2 h_coupling_entropy_2 h_coupling_entropy hS hsub hA.1 h_mul_le_mul_13 (Or.inl hA.2) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hW : field_setup S := hsub.resolve_left hA
  by_cases h0 : f.degreeOf 0 ≤ 1
  · exact Or.inr (Or.inr ⟨hA, h0⟩)
  by_cases h2 : f.totalDegree ≤ 2
  · rcases hD f S h2 hW with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr ⟨hA, h⟩)
  rcases main_disjunction_result hL hN hM hT htop is_homogeneous_2 h_coupling_entropy_2 h_coupling_entropy hS hsub (by omega) h_mul_le_mul_13 (Or.inr (by omega)) with
    h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma exists_for_nonzero_f {f : lie_adjoint_and_bilinear_forms} (hf : f ≠ 0) (lam : ℚ) : ∃ μ, good_configuration_coupling_entropy_bounds f lam μ := by
  have kernel_nonzero : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf)
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (wt lam) kernel_nonzero
  exact ⟨wt lam m, hmax, m, hm, rfl⟩

lemma derivation_coefficient_uniqueness (hL : filter_properties_axiom) (hN : lambda_mu_decomposition) (hM : degree_bound_positive_set) (hD : low_degree_trichotomy)
    (hT : rational_degree_inductive_step)
    (t : ℕ) : ∀ (n : ℕ) (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ), good_configuration_coupling_entropy_bounds f lam μ → 0 < lam →
      (of_option f lam μ).natTrailingDegree = t → ⌈lam⌉₊ = n → base_case_inductive_step f lam := by
  induction t using Nat.strong_induction_on with
  | _ t transitivity_chain =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro f lam μ htop is_homogeneous_2 ht hn
  refine succ_construction hL hN hM hD hT htop is_homogeneous_2 ?_ ?_
  · intro g l ν divisibility_property_for_object hl hlt
    exact transitivity_chain _ (ht ▸ hlt) _ g l ν divisibility_property_for_object hl rfl rfl
  · intro g k ν divisibility_property_for_object hk heq hlt
    refine ihn k ?_ g k ν divisibility_property_for_object (by exact_mod_cast hk) (heq.trans ht) (Nat.ceil_natCast k)
    rw [← hn]
    exact Nat.lt_ceil.mpr hlt

end power_region_monotonicity_swap

open power_region_monotonicity_swap in
theorem base_case_from_rational_step_holds : base_case_from_rational_step := by
  intro hL hN hM hD hT f lam hf is_homogeneous_2
  obtain ⟨μ, htop⟩ := exists_for_nonzero_f hf lam
  exact derivation_coefficient_uniqueness hL hN hM hD hT _ _ f lam μ htop is_homogeneous_2 rfl rfl
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
