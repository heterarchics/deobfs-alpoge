import Proofs.submodule_weight_bounds
import Proofs.bounded_poly_evaluation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open submodule_weight_bounds

namespace theory_with_continuous_lub
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def witt_poly_var (l : L) (h : 0 < dep l) : tree_node_tree_pullback_submodule dep := ⟨(l, 0), h⟩

theorem witt_coeff_zero_evaluation (l : L) (h : 0 < dep l) : (teichm_ller_lift p dep K l).coeff 0 = X (witt_poly_var l h) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  exact dif_pos h

theorem evaluation_at_indexed_variable (y : L → ℤ) (l : L) (h : 0 < dep l) :
    transpose_2 dep K (int_to_witt_vector p K y) (X (witt_poly_var l h)) = (y l : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) + X (witt_poly_var l h) := by
  rw [transpose_2, triplet_structure.map_teichmuller_2, ev_coeff]
  show ((int_to_witt_vector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) y + teichm_ller_lift p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, has_deriv_at_coeff_zero_eq_z, witt_coeff_zero_evaluation l h]

theorem ring_hom_preserves_ideal_membership_polynomial_ideal_membership {ι : Type} (hω : ∀ l, 0 ≤ ω l) (ψ : MvPolynomial ι ℤ →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 1 := by
  have mul : ∀ {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep), Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 1 → Q * R ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 1 := fun R hQ => by
    simpa using mem_set3_mul_add_grade hQ (mem_closed_superlevel_iff.2 fun a _ => weighted_sum_nonneg_graded_ideal_witt_constructions hω a : R ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact Submodule.add_mem _ hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) =
        (ψ F - ((eval g F : ℤ) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) * ψ (X l) + (ψ (X l) - (g l : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) * ((eval g F : ℤ) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (mul _ hF) (mul _ (h l))

theorem power_of_variable_in_ideal {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (witt_poly_var l h) ^ p ^ m) ^ j : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_eq_submodule p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := witt_filtration_valuation_bound.power_of_variable_weighted_degree_witt_filtration_valuation_bound (p := p) (K := K) (ω := ω) (witt_poly_var l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * dvd_map p (witt_poly_var l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact mem_set5_mul_pow_grade (e ▸ h1) j

theorem product_with_power_in_weighted_set [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : triplet_structure p L K} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (h : transpose_2 dep K y Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : R * Q ^ a * R' ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine weighted_ideal_mul_right hω ?_ _
  rw [comap_submodule_graded_ideal_witt_constructions, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact witt_filtration_valuation_bound.mem_of_lt_implies_mem (mem_set3_mul_pow_grade h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

theorem evaluation_congruence_modulo_ideal {T : Finset (structure_equiv_lift ι κ φ s)} (hT : ∀ l, Sum.inl l ∈ T) (y : structure_equiv_lift ι κ φ s → ℤ)
    (F : MvPolynomial ι ℤ) :
    transpose_2 (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) _ (int_to_witt_vector p _ y) (pair_shift p (m + 1) (conjugate_tau p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p T) 1 := by
  refine ring_hom_preserves_ideal_membership_polynomial_ideal_membership (witt_filtration_valuation_bound.weight_nonneg_graded_ideal_witt_constructions T)
    ((((transpose_2 (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) _ (int_to_witt_vector p _ y)).comp ((pair_shift p (m + 1)).comp
      (conjugate_tau p (fun _ : ι => m + 1) (probabilistic_independence_bounds.positive_valuation_set p)))).toRingHom).comp (MvPolynomial.map (Int.castRingHom _))) _
    (fun l => ?_) F
  have h0 : 0 < node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) ((teichm_ller_lift p (fun _ : ι => m + 1) (probabilistic_independence_bounds.positive_valuation_set p) l).coeff 0) =
      X (witt_poly_var _ h0) := by
    rw [witt_coeff_zero_evaluation l (Nat.succ_pos m)]
    exact rename_X _ _
  have g_inverse_lipschitz : ((y (.inl l) : ℤ) : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) ^ p ^ m = y (.inl l) :=
    map_intCast (iterateFrobenius (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) p m) _
  show transpose_2 (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) _ (int_to_witt_vector p _ y) (pair_shift p (m + 1) (conjugate_tau p (fun _ : ι => m + 1) (probabilistic_independence_bounds.positive_valuation_set p)
    (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, conjugate_tau, aeval_X, map_pow, map_pow, e2, evaluation_at_indexed_variable, Nat.add_sub_cancel, add_pow_char_pow, g_inverse_lipschitz,
    add_sub_cancel_left]
  have := witt_filtration_valuation_bound.mem_filter_of_mem_larger (power_of_variable_in_ideal (p := p) (K := probabilistic_independence_bounds.positive_valuation_set p) (ω := coefficients_small_mod_p T) h0 rfl 1)
  rwa [pow_one, Nat.cast_one, one_mul, coefficients_small_mod_p, if_pos (hT l)] at this
end theory_with_continuous_lub
open theory_with_continuous_lub

theorem atom_power_case_bound_main : atom_power_case_bound := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ main_result_step_three linear_bound_coefficient _ z ρ u p _ N y' hu _ _ hy i f gg E A derivative_extension_analytic _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have gamma_component_divisibility : ∀ v l, x_var_high (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold node_weight_hilbert_nullstellensatz_core; split <;> omega))
  have entrywise_differentiability_quadratic_form_factorization := (evaluation_membership_bounds_hilbert_nullstellensatz_core_2 ι κ φ (m + 1) s k (fun _ => 0) u p main_result_step_three (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : structure_equiv_lift ι κ φ s → ℤ => evaluation_congruence_modulo_ideal (p := p) (m := m) (T := prefix_filter_set (ι := ι) (φ := φ) κ i)
    (fun l => by simp [prefix_filter_set]) y (u i f)
  generalize pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) (conjugate_tau p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at entrywise_differentiability_quadratic_form_factorization iU ⊢
  have h0 : 0 < node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have valuation_bound_fn := fun y => evaluation_at_indexed_variable (p := p) (K := probabilistic_independence_bounds.positive_valuation_set p) y _ h0
  have pow_var_in_ideal := fun ω j => power_of_variable_in_ideal (p := p) (K := probabilistic_independence_bounds.positive_valuation_set p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at pow_var_in_ideal
  generalize (X (witt_poly_var _ h0) : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) = π at valuation_bound_fn pow_var_in_ideal
  have in_weight_submodule : π ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k := by
    have := witt_filtration_valuation_bound.subset_inclusion (pow_var_in_ideal 1 1)
    rw [pow_one] at this
    exact monotone_submodule_weight_bounds (by simpa using hk) this
  refine mem_map_subtype_iff.1 ?_
  have S_maps_basis_into_U : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [map_subtype_sup, S_maps_basis_into_U, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_j_le_e : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have product_in_graded_ideal : π ^ j * (U - π) ^ (E - j) * A ∈ forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.positive_valuation_set p) N :=
    witt_filtration_valuation_bound.le_degree_increases (mem_set_mul_add_grade (mem_set_mul_add_grade (mem_set_mul_pow_grade in_weight_submodule j) (mem_set_mul_pow_grade (Submodule.sub_mem _ entrywise_differentiability_quadratic_form_factorization in_weight_submodule) _)) hA) (by
      rw [Nat.cast_sub h_j_le_e]
      linarith)
  by_cases hj' : (gg + base_scale_factor k s) * N < j
  · refine Submodule.mem_sup_right (mem_map_subtype_iff.2 ⟨product_in_graded_ideal, h1f p _ _ _ _ _ _ (fun l _ => gamma_component_divisibility (.inl ()) l) subset_rfl ?_⟩)
    have e : int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) (x_var_high (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, weighted_ideal_at_zero, mul_assoc]
    refine witt_filtration_valuation_bound.le_degree_mul_closed (witt_filtration_valuation_bound.weight_nonneg_graded_ideal_witt_constructions _)
      (witt_filtration_valuation_bound.mem_of_lt_implies_mem (witt_filtration_valuation_bound.mem_filter_of_mem_larger (pow_var_in_ideal _ j)) ?_) _
    rwa [coefficients_small_mod_p, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : structure_equiv_lift ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.positive_valuation_set p) (int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) y)
          (coefficients_small_mod_p (prefix_filter_set κ i)) (2 * base_scale_factor k s * N) := fun y e => by
      have h1 := witt_filtration_valuation_bound.mem_filter_of_mem_larger (pow_var_in_ideal (coefficients_small_mod_p (prefix_filter_set κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, coefficients_small_mod_p, if_pos (by simp [prefix_filter_set])] at h1
      refine product_with_power_in_weighted_set (witt_filtration_valuation_bound.weight_nonneg_graded_ideal_witt_constructions _) ?_ ?_ _ _
      · rw [map_sub, valuation_bound_fn, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub h_j_le_e]
        linarith
    have scaled_product_sum : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ localization_at_prime_derivation_existence_localization p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (prefix_filter_set κ i) (2 * base_scale_factor k s))) := fun g =>
      mem_map_subtype_iff.2 ⟨product_in_graded_ideal, h1f p _ _ _ _ _ _ (fun l _ => gamma_component_divisibility (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [x_var_high]))⟩
    refine Submodule.mem_sup_left (mem_map_subtype_of_list (scaled_product_sum _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact scaled_product_sum g

end bounded_height_framework.hilbert_nullstellensatz_core
