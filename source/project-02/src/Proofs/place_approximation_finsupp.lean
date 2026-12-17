import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem valuation_of_element_satisfies_condition (P : valuation_subring_data_reduced_basis_valuation k F) (a : F) : P.upper_tail_sup (P.to_fin_conversion a) a := Or.inr le_rfl

private theorem witt_vector_single_valuation (P : valuation_subring_data_reduced_basis_valuation k F) (m : ℤ) :
    divisor_data.degree_2 (Finsupp.single P m : divisor_data k F) = m := by
  unfold divisor_data.degree_2
  exact Finsupp.sum_single_index rfl

private theorem finsupp_single_sum_degree [alg_closed_char_zero_with_transcendental_ext k F] (s : Finset (valuation_subring_data_reduced_basis_valuation k F)) (c : valuation_subring_data_reduced_basis_valuation k F → ℤ) :
    divisor_data.degree_2 (∑ P ∈ s, Finsupp.single P (c P) : divisor_data k F) = ∑ P ∈ s, c P := by
  induction s using Finset.induction_on with
  | empty => simp [divisor_data.degree_2]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, divisor_data.add_is_additive, witt_vector_single_valuation, ih]

private theorem evaluation_of_finite_sum_of_singles (s : Finset (valuation_subring_data_reduced_basis_valuation k F)) (c : valuation_subring_data_reduced_basis_valuation k F → ℤ) (R : valuation_subring_data_reduced_basis_valuation k F) :
    (∑ P ∈ s, Finsupp.single P (c P) : divisor_data k F) R = if R ∈ s then c R else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem approximation_theorem_reduced_basis_valuation [alg_closed_char_zero_with_transcendental_ext k F] (log_ratio_nonneg : finrank_degree_formula) (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k F) (S T : Finset (valuation_subring_data_reduced_basis_valuation k F)) (h_q_lt_two_pow : Q ∉ S) (pair_second_component : Q ∉ T)
    (hST : Disjoint S T) (N : ℕ) (c : valuation_subring_data_reduced_basis_valuation k F → ℕ) :
    ∃ u : F, (∀ P ∈ S, P.upper_tail_sup N (u - 1)) ∧ (∀ P ∈ T, P.upper_tail_sup (c P) u) ∧ ∀ P, P ≠ Q → P.upper_tail_sup 0 u := by
  set g : ℤ := (genus_2 k F : ℤ) with hg
  have hg0 : (0 : ℤ) ≤ g := Nat.cast_nonneg _
  set K : ℤ := (N : ℤ) * S.card with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set C : ℤ := ∑ P ∈ T, (c P : ℤ) with hC'
  have valuation_compat_4 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set m : ℤ := 2 * g + K + C with hm
  set galois_descent_criterion_number_theoretic_transfer : divisor_data k F := Finsupp.single Q m with galois_transfer
  set nonvanishing_product_condition_index_type : divisor_data k F := ∑ P ∈ S, Finsupp.single P (N : ℤ) with divisor_sum_def
  set filtration_dual : divisor_data k F := ∑ P ∈ T, Finsupp.single P (c P : ℤ) with dual_orthogonality
  have h_diff_on_aeval : ∀ R, galois_descent_criterion_number_theoretic_transfer R = if R = Q then m else 0 := by
    intro R
    simp [galois_descent_criterion_number_theoretic_transfer, Finsupp.single_apply, eq_comm]
  have h_last_hyp_4 : ∀ R, nonvanishing_product_condition_index_type R = if R ∈ S then (N : ℤ) else 0 := fun R =>
    evaluation_of_finite_sum_of_singles S (fun _ => (N : ℤ)) R
  have h_d_in_adjoin : ∀ R, filtration_dual R = if R ∈ T then (c R : ℤ) else 0 := fun R =>
    evaluation_of_finite_sum_of_singles T (fun P => (c P : ℤ)) R
  have filtration_dual_nonneg : ∀ R, 0 ≤ filtration_dual R := fun R => by rw [h_d_in_adjoin]; split_ifs <;> simp
  have h_nonvanishing_nonneg : ∀ R, 0 ≤ nonvanishing_product_condition_index_type R := fun R => by rw [h_last_hyp_4]; split_ifs <;> simp
  have weighted_sum_with_log_term : galois_descent_criterion_number_theoretic_transfer.degree_2 = m := witt_vector_single_valuation Q m
  have multi_convolution_from_vector : nonvanishing_product_condition_index_type.degree_2 = K := by
    rw [divisor_sum_def, finsupp_single_sum_degree, Finset.sum_const, nsmul_eq_mul, hK, mul_comm]
  have twisted_derivative : filtration_dual.degree_2 = C := finsupp_single_sum_degree T _
  have pair_zero_eq_encode_decode_state := log_ratio_nonneg k F galois_descent_criterion_number_theoretic_transfer (by rw [weighted_sum_with_log_term]; linarith)
  have f1 := log_ratio_nonneg k F (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type) (by rw [divisor_data.degree_sub, weighted_sum_with_log_term, multi_convolution_from_vector]; linarith)
  have f2 := log_ratio_nonneg k F (galois_descent_criterion_number_theoretic_transfer - filtration_dual) (by rw [divisor_data.degree_sub, weighted_sum_with_log_term, twisted_derivative]; linarith)
  have parametric_hypotheses_imply_cardinality_bound := log_ratio_nonneg k F (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type - filtration_dual) (by rw [divisor_data.degree_sub, divisor_data.degree_sub, weighted_sum_with_log_term, multi_convolution_from_vector, twisted_derivative]; linarith)
  rw [weighted_sum_with_log_term] at pair_zero_eq_encode_decode_state
  rw [divisor_data.degree_sub, weighted_sum_with_log_term, multi_convolution_from_vector] at f1
  rw [divisor_data.degree_sub, weighted_sum_with_log_term, twisted_derivative] at f2
  rw [divisor_data.degree_sub, divisor_data.degree_sub, weighted_sum_with_log_term, multi_convolution_from_vector, twisted_derivative] at parametric_hypotheses_imply_cardinality_bound
  have pointwise_family_evaluation : (0 : ℤ) < Module.finrank k (bounded_element_submodule k galois_descent_criterion_number_theoretic_transfer) := by rw [pair_zero_eq_encode_decode_state]; linarith
  have : FiniteDimensional k (bounded_element_submodule k galois_descent_criterion_number_theoretic_transfer) := Module.finite_of_finrank_pos (by exact_mod_cast pointwise_family_evaluation)
  have eval_composition_with_selector : (0 : ℤ) < Module.finrank k (bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type)) := by rw [f1]; linarith
  have : FiniteDimensional k (bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type)) := Module.finite_of_finrank_pos (by exact_mod_cast eval_composition_with_selector)
  have pf2 : (0 : ℤ) < Module.finrank k (bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - filtration_dual)) := by rw [f2]; linarith
  have : FiniteDimensional k (bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - filtration_dual)) := Module.finite_of_finrank_pos (by exact_mod_cast pf2)
  have hinf : bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type) ⊓ bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - filtration_dual) = bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type - filtration_dual) := by
    ext f
    rw [Submodule.mem_inf, hI k F, hI k F, hI k F]
    constructor
    · rintro ⟨h1, h2⟩ R
      by_cases hRS : R ∈ S
      · have hRT : R ∉ T := Finset.disjoint_left.mp hST hRS
        have e : (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type - filtration_dual) R = (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, h_d_in_adjoin R, hRT, ite_false, sub_zero]
        rw [e]
        exact h1 R
      · have e : (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type - filtration_dual) R = (galois_descent_criterion_number_theoretic_transfer - filtration_dual) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, h_last_hyp_4 R, hRS, ite_false, sub_zero]
        rw [e]
        exact h2 R
    · intro h3
      refine ⟨fun R => R.val_mono_valuation_algebraic_properties_3 ?_ (h3 R), fun R => R.val_mono_valuation_algebraic_properties_3 ?_ (h3 R)⟩
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [filtration_dual_nonneg R]
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [h_nonvanishing_nonneg R]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type)) (bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - filtration_dual))
  rw [hinf] at hsum
  have h_sum_eq_one := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast at h_sum_eq_one
  have hle : bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type) ⊔ bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - filtration_dual) ≤ bounded_element_submodule k galois_descent_criterion_number_theoretic_transfer :=
    sup_le (frame_rank_monotone hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [h_nonvanishing_nonneg R])
      (frame_rank_monotone hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [filtration_dual_nonneg R])
  have heq : bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type) ⊔ bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - filtration_dual) = bounded_element_submodule k galois_descent_criterion_number_theoretic_transfer := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have : (Module.finrank k (bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - nonvanishing_product_condition_index_type) ⊔ bounded_element_submodule k (galois_descent_criterion_number_theoretic_transfer - filtration_dual) : Submodule k F) : ℤ) =
        Module.finrank k (bounded_element_submodule k galois_descent_criterion_number_theoretic_transfer) := by linarith
    exact_mod_cast this
  have h1 : (1 : F) ∈ bounded_element_submodule k galois_descent_criterion_number_theoretic_transfer := by
    refine frame_rank_monotone hI (fun R => ?_) (by simpa using algebraMap_zero_in_valuation (F := F) hI hC (1 : k))
    rw [h_diff_on_aeval]
    split_ifs
    · simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    · simp
  rw [← heq] at h1
  obtain ⟨a, ha, u, hu, hau⟩ := Submodule.mem_sup.mp h1
  refine ⟨u, fun P hP => ?_, fun P hP => ?_, fun P hPQ => ?_⟩
  · have hPQ : P ≠ Q := fun h => h_q_lt_two_pow (h ▸ hP)
    have hP' := (hI k F _ a).mp ha P
    have hua : u - 1 = -a := by rw [← hau]; ring
    rw [hua]
    refine P.val_neg_valuation_algebraic_properties_3 hM (P.val_mono_valuation_algebraic_properties_3 (le_of_eq ?_) hP')
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_diff_on_aeval P, h_last_hyp_4 P, hP, hPQ, ite_true, ite_false]
    ring
  · have hPQ : P ≠ Q := fun h => pair_second_component (h ▸ hP)
    refine P.val_mono_valuation_algebraic_properties_3 (le_of_eq ?_) ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_diff_on_aeval P, h_d_in_adjoin P, hP, hPQ, ite_true, ite_false]
    ring
  · refine P.val_mono_valuation_algebraic_properties_3 ?_ ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_diff_on_aeval P, hPQ, ite_false]
    linarith [filtration_dual_nonneg P]

theorem valuation_finite_support_implies_conj_m : valuation_finite_support → conj_prop_m_implication_chain := by
  intro morphism_evaluation_at_points _ log_ratio_nonneg h_complexity_bound_2 hI _ hM hA hC _ _ k F _ _ _ _ S Q h n hQ
  obtain ⟨y, hy⟩ := h_complexity_bound_2 k F S h n
  have hfin : {P : valuation_subring_data_reduced_basis_valuation k F | P.to_fin_conversion y ≠ 0}.Finite := by
    by_cases hy0 : y = 0
    · simp [hy0, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero]
    · exact morphism_evaluation_at_points k F y hy0
  set T := hfin.toFinset.filter (fun P => P ∉ S ∧ P ≠ Q) with hT
  have h_algebra_map_in_e : ∀ P, P ∈ T ↔ P.to_fin_conversion y ≠ 0 ∧ P ∉ S ∧ P ≠ Q := by
    intro P
    simp [T]
  set N : ℕ := ∑ P ∈ S, (n P - P.to_fin_conversion y).toNat with hN
  obtain ⟨u, h_subset_11, hu_basis, u_q_eq_n_plus_one⟩ := approximation_theorem_reduced_basis_valuation log_ratio_nonneg hI hM hC Q S T hQ
    (fun pair_second_component => ((h_algebra_map_in_e Q).mp pair_second_component).2.2 rfl)
    (Finset.disjoint_right.mpr fun P hP => ((h_algebra_map_in_e P).mp hP).2.1) N
    (fun P => (-P.to_fin_conversion y).toNat)
  refine ⟨y * u, fun P hP => ?_, fun P h_weighted_homog_sum hPQ => ?_⟩
  · have scalar_point_eq_zero : n P - P.to_fin_conversion y ≤ N := by
      have h1 : (n P - P.to_fin_conversion y).toNat ≤ N :=
        Finset.single_le_sum (f := fun P => (n P - P.to_fin_conversion y).toNat) (fun _ _ => Nat.zero_le _) hP
      have h2 := Int.self_le_toNat (n P - P.to_fin_conversion y)
      omega
    have e : y * u - h P = (y - h P) + y * (u - 1) := by ring
    rw [e]
    exact hA k F P (n P) _ _ (hy P hP)
      (P.val_mono_valuation_algebraic_properties_3 (by omega) (P.field_valuation_mul hM (valuation_of_element_satisfies_condition P y) (h_subset_11 P hP)))
  · by_cases h_y_exists_8 : P.to_fin_conversion y < 0
    · have wronskian_vanishing_membership : P ∈ T := (h_algebra_map_in_e P).mpr ⟨h_y_exists_8.ne, h_weighted_homog_sum, hPQ⟩
      have hc : ((-P.to_fin_conversion y).toNat : ℤ) = -P.to_fin_conversion y := Int.toNat_of_nonneg (by omega)
      have := P.field_valuation_mul hM (valuation_of_element_satisfies_condition P y) (hu_basis P wronskian_vanishing_membership)
      exact P.val_mono_valuation_algebraic_properties_3 (by simp only [hc]; omega) this
    · have := P.field_valuation_mul hM (Or.inr (not_lt.mp h_y_exists_8) : P.upper_tail_sup 0 y) (u_q_eq_n_plus_one P hPQ)
      simpa using this

end bounded_height_framework.reduced_basis_valuation
