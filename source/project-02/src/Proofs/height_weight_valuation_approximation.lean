import Proofs.valuation_finitary_sum_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

section h_section_6

variable {L K : Type} [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K]

def height_weight_function_valuation_residue_field_approximation (n : ℕ) (y : K) : divisor_data L K :=
  divisor_data.witt_vector_curry fun P : valuation_subring_data_reduced_basis_valuation L K => -((n : ℤ) * min 0 (P.to_fin_conversion y))

theorem height_weight_unfold (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : y ≠ 0) (n : ℕ) (P : valuation_subring_data_reduced_basis_valuation L K) :
    height_weight_function_valuation_residue_field_approximation n y P = -((n : ℤ) * min 0 (P.to_fin_conversion y)) := by
  unfold height_weight_function_valuation_residue_field_approximation
  refine divisor_data.finite_support_sum_eval _ ((hC.valuation_finite_support_3 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem membership_in_height_space (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ bounded_element_submodule L (height_weight_function_valuation_residue_field_approximation n y) ↔ ∀ P : valuation_subring_data_reduced_basis_valuation L K, P.upper_tail_sup ((n : ℤ) * min 0 (P.to_fin_conversion y)) q := by
  rw [hC.valuation_ring_membership L K]
  simp only [height_weight_unfold hC hy, neg_neg]

theorem support_subset_finite_set_valuation_residue_field_approximation (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : y ≠ 0) :
    (property_closed_under_division L y).support ⊆ (hC.valuation_finite_support_3 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, valuation_agrees_with hC.valuation_finite_support_3 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem height_degree_scaling (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (height_weight_function_valuation_residue_field_approximation n y : divisor_data L K).degree_2 = n * (property_closed_under_division L y).derivation_negativity_degree := by
  have hE : (height_weight_function_valuation_residue_field_approximation n y : divisor_data L K).support ⊆ (hC.valuation_finite_support_3 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, height_weight_unfold hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold divisor_data.degree_2 divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (support_subset_finite_set_valuation_residue_field_approximation hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [height_weight_unfold hC hy, valuation_agrees_with hC.valuation_finite_support_3 hy]
  rcases le_total (P.to_fin_conversion y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem exists_place_with_negative_value_and_bounded_degree (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : valuation_subring_data_reduced_basis_valuation L K, Q.to_fin_conversion y < 0 ∧ 1 ≤ (property_closed_under_division L y).derivation_negativity_degree := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := torsion_point_exponential hC hy
  have hQ' : Q.to_fin_conversion y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_of_support_subset _ (support_subset_finite_set_valuation_residue_field_approximation hC hy0) _ (fun _ _ => by simp)]
  have h_weighted_eq : Q ∈ (hC.valuation_finite_support_3 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(property_closed_under_division L y Q)) := by
        rw [valuation_agrees_with hC.valuation_finite_support_3 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(property_closed_under_division L y P))) (fun P _ => le_max_left _ _) h_weighted_eq

theorem approximation_with_valuation_bound_valuation_residue_field_approximation (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (valuation_subring_data_reduced_basis_valuation L K)) (hT : ∀ P ∈ T, P.upper_tail_sup 0 y) (h : valuation_subring_data_reduced_basis_valuation L K → K) (hh : ∀ P : valuation_subring_data_reduced_basis_valuation L K, P.upper_tail_sup 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.upper_tail_sup 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : valuation_subring_data_reduced_basis_valuation L K, P.upper_tail_sup ((n : ℤ) * min 0 (P.to_fin_conversion y)) f := by
  obtain ⟨Q, hQ, -⟩ := exists_place_with_negative_value_and_bounded_degree hC hy
  have pair_second_component : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.approx_one_extra_reg L K T Q h (fun _ => 1) pair_second_component
  refine ⟨f, (-(Q.to_fin_conversion f)).toNat, hf1, fun n hn P => ?_⟩
  have exists_orthogonal_nilpotent_element : (n : ℤ) * min 0 (P.to_fin_conversion y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.to_fin_conversion y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.to_fin_conversion y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.to_fin_conversion f)).toNat ≤ n := hn
      omega
  · by_cases wronskian_vanishing_membership : P ∈ T
    · have h1 : P.upper_tail_sup 1 (f - h P) := hf1 P wronskian_vanishing_membership
      have h2 : P.upper_tail_sup 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.multiplicative_to_additive_valuation L K P 0 _ _ (P.val_mono_valuation_algebraic_properties_3 (by norm_num) h1) (hh P)
      exact P.val_mono_valuation_algebraic_properties_3 exists_orthogonal_nilpotent_element h2
    · exact P.val_mono_valuation_algebraic_properties_3 exists_orthogonal_nilpotent_element (hf2 P wronskian_vanishing_membership hPQ)

theorem val_additive_on_order_zero (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) {a a' : K} (ha : P.upper_tail_sup 0 a) (ha' : P.upper_tail_sup 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ha ha'

theorem val_smul_on_order_zero (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) {a : K} (ha : P.upper_tail_sup 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (P.zero_algebraMap hC.trivial_on_base c) ha,
    P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]

end h_section_6

theorem valuation_bound_surjectivity_conditional_valuation_residue_field_approximation_3 : valuation_bound_surjectivity_implication := by
  intro hC h_g_in_i h_val_bound_23 hRK orbit_separation hDE h_nm h_cast_nonneg_2
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f B π hf hB
  haveI := S.pos
  have hK : V.main_prop_structure b := hRK L Ω F b S V hb hV
  have hCK : V.good_element_axioms b f := orbit_separation L Ω F b S V hb hV f hf
  have hgf : ∀ i, valuation_subring_condition_Frame b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have hvf : ∀ i, V.v i f = 1 := fun i => ((h_g_in_i L Ω F b hb (V.v i) f).2 (hgf i)).1
  have hnc : ∀ i (l : L), V.red i f ≠ algebraMap L (S.K i) l := fun i => ((hK.val_ev_dominated_by_const i f).1 (hgf i)).2
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    intro h
    exact hCK.frame_element_membership 0 (by simp [h])
  have hfi : solution_completeness b V.v f⁻¹ := by
    intro w
    constructor
    · intro hw
      have h := ((h_g_in_i L Ω F b hb w f⁻¹).2 hw).2.1
      rw [inv_inv] at h
      exact (hf w).1 h
    · rintro ⟨i, rfl⟩
      exact ((h_g_in_i L Ω F b hb (V.v i) f).2 (hgf i)).2.1
  have h_good_axioms : V.good_element_axioms b f⁻¹ := orbit_separation L Ω F b S V hb hV f⁻¹ hfi
  have tendsto_v : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, hvf i, inv_one]
  have h_upper_tail_sup_6 : ∀ β ∈ B, β.2.upper_tail_sup 0 (V.red β.1 f) ∧ (π β).2.upper_tail_sup 0 (V.red (π β).1 f) ∧ π β ∉ B :=
    fun β hβ => ⟨(hB β hβ).1.1, (hB β hβ).1.2.1, (hB β hβ).2⟩
  obtain ⟨n₀, hn₀⟩ := h_cast_nonneg_2 L S (fun i => V.red i f) B π hnc h_upper_tail_sup_6
  have v_le_bound_expr : ∀ (n : ℕ) (a : F), a ∈ bounded_element_submodule Ω (height_weight_function_valuation_residue_field_approximation n f) → (∀ i, V.v i a ≤ 1) →
      a ∈ V.A Ω f ∧ ∀ β : S.dependent_pair_type, β.2.upper_tail_sup ((n : ℤ) * min 0 (β.2.to_fin_conversion (V.red β.1 f))) (V.red β.1 a) := by
    intro n a ha hva
    have ha' := (membership_in_height_space hC rational_in_zmultiples_implies_zero n a).1 ha
    have hA : a ∈ V.A Ω f := by
      refine ⟨fun x hx => ?_, hva⟩
      rcases hx with h | h
      · exact absurd h rational_in_zmultiples_implies_zero
      · have h' := ha' x
        rwa [min_eq_left h, mul_zero] at h'
    refine ⟨hA, fun β => ?_⟩
    have exists_orthogonal_nilpotent_element : (n : ℤ) * min 0 (β.2.to_fin_conversion (V.red β.1 f)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
    by_cases hr : V.is_wth_power_form f β
    · exact β.2.val_mono_valuation_algebraic_properties_3 exists_orthogonal_nilpotent_element (hCK.reg a hA β hr)
    · have hr' := not_or.1 hr
      have h_transfer_zero : V.red β.1 f ≠ 0 := hr'.1
      have hneg : β.2.to_fin_conversion (V.red β.1 f) < 0 := by
        have h := hr'.2
        omega
      have hmem : a * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
        refine ⟨fun x hx => ?_, fun i => ?_⟩
        · rcases eq_or_ne a 0 with h0 | h0
          · left
            simp [h0]
          · right
            have hxf : x.to_fin_conversion f ≤ 0 := by
              rcases hx with h | h
              · exact absurd (inv_eq_zero.1 h) rational_in_zmultiples_implies_zero
              · rw [x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio rational_in_zmultiples_implies_zero] at h
                omega
            have hxa := ha' x
            rw [min_eq_right hxf] at hxa
            rcases hxa with h | h
            · exact absurd h h0
            · rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x a _ h0 (pow_ne_zero _ (inv_ne_zero rational_in_zmultiples_implies_zero)),
                x.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (inv_ne_zero rational_in_zmultiples_implies_zero), x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio rational_in_zmultiples_implies_zero]
              linarith
        · rw [map_mul, map_pow, tendsto_v i, one_pow, mul_one]
          exact hva i
      have h_level_bounds : V.is_wth_power_form f⁻¹ β := by
        unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form
        rw [hK.inv β.1 f (hvf β.1)]
        right
        rw [β.2.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio h_transfer_zero]
        omega
      have h1 := h_good_axioms.reg _ hmem β h_level_bounds
      unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form at h1
      rw [hV.cast_zmod_mul β.1 a _ (hva β.1) (by rw [map_pow, tendsto_v, one_pow]),
        hK.pow β.1 _ n (le_of_eq (tendsto_v β.1)), hK.inv β.1 f (hvf β.1)] at h1
      rcases eq_or_ne (V.red β.1 a) 0 with h0 | h0
      · exact Or.inl h0
      · right
        rcases h1 with h | h
        · exact absurd h (mul_ne_zero h0 (pow_ne_zero _ (inv_ne_zero h_transfer_zero)))
        · rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio L (S.K β.1) β.2 _ _ h0 (pow_ne_zero _ (inv_ne_zero h_transfer_zero)),
            β.2.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (inv_ne_zero h_transfer_zero), β.2.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio h_transfer_zero] at h
          rw [min_eq_right hneg.le]
          linarith
  have hd := hDE L Ω F b S V hb hV f hf
  have h_intro_var_32 : ∀ n : ℕ, has_orthogonal_basis b (sup_valuation_family V.v) (bounded_element_submodule Ω (height_weight_function_valuation_residue_field_approximation n f)) := fun n =>
    h_val_bound_23 L Ω F b hb f S.ι V.v (hC.derivation_negativity_degree Ω F f hCK.frame_element_membership).1 hf _ (hC.h_finite_dim_7 Ω F _)
  obtain ⟨_, _, moller_column_decomposition⟩ := exists_place_with_negative_value_and_bounded_degree hC hCK.frame_element_membership
  have hW : ∀ n : ℕ, 2 * genus_2 Ω F ≤ n →
      (finrank Ω (bounded_element_submodule Ω (height_weight_function_valuation_residue_field_approximation n f)) : ℤ) = n * (property_closed_under_division Ω f).derivation_negativity_degree + 1 - genus_2 Ω F := by
    intro n hn
    have hg' : (2 * genus_2 Ω F : ℤ) ≤ n := by exact_mod_cast hn
    have quadratic_form_real_part_nonnegativity : (0 : ℤ) ≤ n := by positivity
    rw [hC.finrank_degree Ω F _ (by rw [height_degree_scaling hC rational_in_zmultiples_implies_zero]; nlinarith), height_degree_scaling hC rational_in_zmultiples_implies_zero]
  have log_bound_2 : ∀ n : ℕ, n₀ ≤ n → ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.dependent_pair_type, β.2.upper_tail_sup (n * min 0 (β.2.to_fin_conversion (V.red β.1 f))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, genus_2 L (S.K i) : ℤ) = n * ∑ i, (property_closed_under_division L (V.red i f)).derivation_negativity_degree + S.n ∧
      finrank Ω (bounded_element_submodule Ω (height_weight_function_valuation_residue_field_approximation n f)) ≤ finrank L U ∧
      (finrank L U ≤ finrank Ω (bounded_element_submodule Ω (height_weight_function_valuation_residue_field_approximation n f)) → ∀ y ∈ U, ∃ a ∈ bounded_element_submodule Ω (height_weight_function_valuation_residue_field_approximation n f),
        ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i) := by
    intro n hn
    obtain ⟨U, hUf, h_chi_mul, pairwise_disjoint_2⟩ := hn₀ n hn
    have is_unit_preserved_under_ring_map : ∀ a ∈ bounded_element_submodule Ω (height_weight_function_valuation_residue_field_approximation n f), (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U := by
      intro a ha hva
      obtain ⟨hA, every_mv_polynomial_is_bounded⟩ := v_le_bound_expr n a ha hva
      exact (h_chi_mul _).2 ⟨every_mv_polynomial_is_bounded, fun β hβ => (hB β hβ).1.2.2 a hA⟩
    exact ⟨U, hUf, h_chi_mul, pairwise_disjoint_2, h_nm L Ω F b S V hb hV _ U (h_intro_var_32 n) hUf is_unit_preserved_under_ring_map⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨U, -, -, pairwise_disjoint_2, hle, -⟩ := log_bound_2 (n₀ + 2 * genus_2 Ω F) (Nat.le_add_right _ _)
    have h1 := hW (n₀ + 2 * genus_2 Ω F) (Nat.le_add_left _ _)
    have h2 : (finrank Ω (bounded_element_submodule Ω (height_weight_function_valuation_residue_field_approximation (n₀ + 2 * genus_2 Ω F) f)) : ℤ) ≤ finrank L U := by
      exact_mod_cast hle
    rw [hd] at h1
    have h3 : ((∑ i, genus_2 L (S.K i) + B.card + 1 : ℕ) : ℤ) ≤ ((genus_2 Ω F + S.n : ℕ) : ℤ) := by
      push_cast at pairwise_disjoint_2 h1 ⊢
      linarith
    exact_mod_cast h3
  · intro independent_on_Z q integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
    have morphism_evaluation_at_points : ∀ i, {P : valuation_subring_data_reduced_basis_valuation L (S.K i) | P.to_fin_conversion (V.red i f) ≠ 0}.Finite := fun i =>
      hC.valuation_finite_support_3 L (S.K i) _ (fun h => hnc i 0 (by simp [h]))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ i, ∑ P ∈ (morphism_evaluation_at_points i).toFinset, (-(P.to_fin_conversion (q i))).toNat := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = n₀ + 2 * genus_2 Ω F + N := ⟨_, rfl⟩
    obtain ⟨U, -, h_chi_mul, pairwise_disjoint_2, -, h_normal_form⟩ := log_bound_2 n (by omega)
    have tail_in_u : q ∈ U := by
      refine (h_chi_mul q).2 ⟨fun β => ?_, norm_inv_two_rat_le_one⟩
      have exists_orthogonal_nilpotent_element : (n : ℤ) * min 0 (β.2.to_fin_conversion (V.red β.1 f)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
      by_cases hr : V.is_wth_power_form f β
      · exact β.2.val_mono_valuation_algebraic_properties_3 exists_orthogonal_nilpotent_element (integral_valued_implies_bounded_denominator β hr)
      · have hr' := not_or.1 hr
        have hneg : β.2.to_fin_conversion (V.red β.1 f) < 0 := by
          have h := hr'.2
          omega
        rcases eq_or_ne (q β.1) 0 with h0 | h0
        · exact Or.inl h0
        · right
          have h_poly_cond_2 : β.2 ∈ (morphism_evaluation_at_points β.1).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact ne_of_lt hneg
          have hle : (-(β.2.to_fin_conversion (q β.1))).toNat ≤ N := by
            rw [hN]
            exact le_trans (Finset.single_le_sum (f := fun P => (-(P.to_fin_conversion (q β.1))).toNat)
              (fun _ _ => Nat.zero_le _) h_poly_cond_2)
              (Finset.single_le_sum (f := fun i => ∑ P ∈ (morphism_evaluation_at_points i).toFinset, (-(P.to_fin_conversion (q i))).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ β.1))
          have h1 : min 0 (β.2.to_fin_conversion (V.red β.1 f)) ≤ -1 := min_le_of_right_le (by omega)
          have h2 : (n : ℤ) * min 0 (β.2.to_fin_conversion (V.red β.1 f)) ≤ (n : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : N ≤ n := by omega
          omega
    have hle : finrank L U ≤ finrank Ω (bounded_element_submodule Ω (height_weight_function_valuation_residue_field_approximation n f)) := by
      have h1 := hW n (by omega)
      rw [hd] at h1
      have upper_tail_sup_bound_2 : ((genus_2 Ω F + S.n : ℕ) : ℤ) ≤ ((∑ i, genus_2 L (S.K i) + B.card + 1 : ℕ) : ℤ) := by
        exact_mod_cast independent_on_Z
      have h4 : (finrank L U : ℤ) ≤ finrank Ω (bounded_element_submodule Ω (height_weight_function_valuation_residue_field_approximation n f)) := by
        push_cast at upper_tail_sup_bound_2 pairwise_disjoint_2 h1
        linarith
      exact_mod_cast h4
    obtain ⟨a, ha, h_main_bound_4⟩ := h_normal_form hle q tail_in_u
    exact ⟨a, (v_le_bound_expr n a ha fun i => (h_main_bound_4 i).1).1, fun i => (h_main_bound_4 i).2⟩

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
