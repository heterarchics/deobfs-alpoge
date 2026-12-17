module
public import Proofs.frobenius_polynomial_evaluation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

omit [Fact p.Prime] in
private theorem monomial_in_finite_support_set {σ : Type} (u : σ → ℤ) (v : σ) {x : ℤ} (h : u v ≤ x) :
    (X v : MvPolynomial σ K) ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F x := by
  change ∀ a ∈ (X v : MvPolynomial σ K).support, Finsupp.weight u a ≤ x
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  simpa [ha, Finsupp.weight_apply, Finsupp.sum_single_index] using h

variable (p K m) in
def ghost_pair_2_3 : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) := ![teichm_ller_lift p (special_index_seq (m + 1)) K 2, teichm_ller_lift p (special_index_seq (m + 1)) K 3]

variable (p K m) in
def inv_sq : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) :=
  ![teichm_ller_lift p (special_index_seq (m + 1)) K 0 - teichm_ller_lift p (special_index_seq (m + 1)) K 2, teichm_ller_lift p (special_index_seq (m + 1)) K 1 - teichm_ller_lift p (special_index_seq (m + 1)) K 3]

theorem ghost_map_respects_subtraction {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {g : ℤ} {a b : WittVector p S} (ha : valuation_weight_filtration.coeff_in_filter_scaled Φ g m a)
    (hb : valuation_weight_filtration.coeff_in_filter_scaled Φ g m b) : valuation_weight_filtration.coeff_in_filter_scaled Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg_2

theorem ghost_1_on_selected_indices {T : Finset (Fin 7)} {l : Fin 7} (hl : l ≠ 6) (h : l ∈ T) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p _ K (m + 1) T) 1 m (teichm_ller_lift p (special_index_seq (m + 1)) K l) := by
  intro j hj
  have hd : special_index_seq (m + 1) l = m + 1 := ite_eq_right hl
  simp only [teichm_ller_lift, WittVector.coeff_mk, show j < special_index_seq (m + 1) l by omega, ↓reduceDIte]
  exact monomial_in_finite_support_set _ _ (by simp [indicator_nonneg_real, h, hd])

theorem ghost_0_on_complement_indices {T : Finset (Fin 7)} {l : Fin 7} (h : l ∉ T) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p _ K (m + 1) T) 0 m (teichm_ller_lift p (special_index_seq (m + 1)) K l) := by
  intro j _
  by_cases hj : j < special_index_seq (m + 1) l
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact monomial_in_finite_support_set _ _ (by simp [indicator_nonneg_real, h])
  · simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact zero_mem _

theorem eval_at_neg_one_vanishes_for_non_last_index {y : triplet_structure p (Fin 7) K} {l : Fin 7} (hl : l ≠ 6) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_ideal_valuation _ K (m + 1) Finset.univ y) (-1) m
      (teichm_ller_lift p (special_index_seq (m + 1)) K l - triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) y l) := by
  intro j hj
  have hd : special_index_seq (m + 1) l = m + 1 := ite_eq_right hl
  set τ := (transpose_2 (special_index_seq (m + 1)) K y).toRingHom
  have hC : WittVector.map τ (triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) y l) = triplet_structure.map C y l := by
    refine WittVector.ext fun n => ?_
    simp only [triplet_structure.map, WittVector.map_coeff]; exact (transpose_2 _ K y).commutes _
  have h1 : ∀ i ≤ m, (WittVector.map τ (teichm_ller_lift p _ K l)).coeff i =
      ((triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) y + teichm_ller_lift p (special_index_seq (m + 1)) K) l).coeff i := fun i hi => by
      rw [WittVector.map_coeff]
      simp only [teichm_ller_lift, WittVector.coeff_mk, show i < special_index_seq (m + 1) l by omega, ↓reduceDIte]
      exact ev_coeff _ _
  have hc : τ ((teichm_ller_lift p _ K l - triplet_structure.map C y l).coeff j) = (teichm_ller_lift p (special_index_seq (m + 1)) K l).coeff j := by
    rw [← WittVector.map_coeff, map_sub, hC]
    refine valuation_weight_filtration.witt_truncate_eq_iff.mp ?_ j hj
    rw [map_sub, valuation_weight_filtration.witt_truncate_eq_iff.mpr h1, ← map_sub, Pi.add_apply, add_sub_cancel_left]
  refine AddSubgroup.mem_comap.mpr ?_
  change τ _ ∈ _
  rw [hc]
  simp only [teichm_ller_lift, WittVector.coeff_mk, show j < special_index_seq (m + 1) l by omega, ↓reduceDIte]
  exact monomial_in_finite_support_set _ _ (by simp [indicator_nonneg_real, hd])

theorem eval_univ_at_one_weight_submodule_polynomial_decomposition_2 (l : Fin 2) : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p _ K (m + 1) Finset.univ) 1 m (ghost_pair_2_3 p K m l) := by
  fin_cases l
  exacts [ghost_1_on_selected_indices (l := 2) (by decide) (Finset.mem_univ _),
    ghost_1_on_selected_indices (l := 3) (by decide) (Finset.mem_univ _)]

theorem eval_subset_at_zero {T : Finset (Fin 7)} (h2 : 2 ∉ T) (h3 : 3 ∉ T) (l : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p _ K (m + 1) T) 0 m (ghost_pair_2_3 p K m l) := by
  fin_cases l
  exacts [ghost_0_on_complement_indices (l := 2) h2, ghost_0_on_complement_indices (l := 3) h3]

theorem eval_univ_at_one_weight_submodule_polynomial_decomposition_3 (l : Fin 2) : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p _ K (m + 1) Finset.univ) 1 m (inv_sq p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) :=
    ghost_map_respects_subtraction (ghost_1_on_selected_indices (p := p) (K := K) (m := m) ha (Finset.mem_univ a))
      (valuation_weight_filtration.coeff_in_filter_scaled.mono (valuation_weight_filtration.weighted_flag_monotone _) (ghost_1_on_selected_indices hb (Finset.mem_univ b)) le_rfl)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide), h 1 3 (by decide) (by decide)]

theorem eval_tail_at_zero (l : Fin 2) : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p _ K (m + 1) {4, 5, 6}) 0 m (inv_sq p K m l) := by
  fin_cases l
  exacts [ghost_map_respects_subtraction (ghost_0_on_complement_indices (l := 0) (by decide)) (ghost_0_on_complement_indices (l := 2) (by decide)),
    ghost_map_respects_subtraction (ghost_0_on_complement_indices (l := 1) (by decide)) (ghost_0_on_complement_indices (l := 3) (by decide))]

theorem eval_symmetric_y_at_neg_one {y : triplet_structure p (Fin 7) K} (h0 : y 2 = y 0) (h1 : y 3 = y 1) (l : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_ideal_valuation _ K (m + 1) Finset.univ y) (-1) m (inv_sq p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) (hab : y b = y a) :
      valuation_weight_filtration.coeff_in_filter_scaled (weighted_ideal_valuation _ K (m + 1) Finset.univ y) (-1) m (teichm_ller_lift p (special_index_seq (m + 1)) K a - teichm_ller_lift p _ K b) := by
    have e : teichm_ller_lift p (special_index_seq (m + 1)) K a - teichm_ller_lift p _ K b =
        (teichm_ller_lift p _ K a - triplet_structure.map C y a) - (teichm_ller_lift p _ K b - triplet_structure.map C y b) := by
      simp only [triplet_structure.map, hab]; ring
    rw [e]; exact ghost_map_respects_subtraction (eval_at_neg_one_vanishes_for_non_last_index ha) (eval_at_neg_one_vanishes_for_non_last_index hb)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide) h0, h 1 3 (by decide) (by decide) h1]

theorem monomial_in_ball (v : Fin 3) {θ : ℝ} {I : spanning_communicator_condition (const_fin_fun 2 (m + 1))} (hI : θ < degree_2 p 1 I) :
    ev K _ (inv_sq p K m) (monomial I 1) ∈ submodule_inf_two_index p K m v θ := by
  refine Submodule.mem_iInf _ |>.mpr fun z => ?_
  exact eval_monomial_in_valuation_ball bound_graded_ideal_witt_constructions (eval_symmetric_y_at_neg_one (y := int_to_witt_vector p K (element_construction_module_map_teichmuller v z)) rfl rfl) hI

theorem expansion_formula_weight_submodule_polynomial_decomposition (A : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :
    pair_shift p K m A = ∑ I ∈ (distance_bound_for_approximants_probabilistic_independence_bounds p _ K A).support,
      ev K _ (ghost_pair_2_3 p K m) (D p K I A) * ev K _ (inv_sq p K m) (monomial I 1) := by
  have e : (![teichm_ller_lift p (special_index_seq (m + 1)) K 0, teichm_ller_lift p (special_index_seq (m + 1)) K 1] : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1)))) =
      ghost_pair_2_3 p K m + inv_sq p K m := by
    funext l; fin_cases l <;> simp [ghost_pair_2_3, inv_sq]
  show ev K _ ![teichm_ller_lift p (special_index_seq (m + 1)) K 0, teichm_ller_lift p (special_index_seq (m + 1)) K 1] A = _
  rw [e]
  exact ev_add_eq_sum_D _ _ _ subset_rfl

theorem product_in_submodule_bound (v : Fin 3) {γ μ θ N : ℝ} {𝒦 : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1)))} {P A : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 μ) (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ)
    (hK : ∀ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (γ + θ) → R ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K (coefficients_small_mod_p {4, 5, 6}) θ →
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (coefficients_small_mod_p {0, 1}) (4 * θ) → pair_shift p K m P * R ∈ 𝒦)
    (hN : μ + γ + θ ≤ N) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))} (hQ : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K 1 θ) :
    pair_shift p K m (P * A) * Q ∈ 𝒦 ⊔ (submodule_inf_two_index p K m v (3 * θ) ⊓ forall_D_t_T_o_m_x_R p _ K N) := by
  rw [map_mul, mul_assoc, expansion_formula_weight_submodule_polynomial_decomposition A, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  set d := degree_2 p 1 I
  set E := ev K _ (ghost_pair_2_3 p K m) (D p K I A)
  set H := ev K _ (inv_sq p K m) (monomial I 1)
  have hD := mem_set_div_grade I hA
  have hE : E ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (γ - d) := by
    simpa only [univ_eq_one, Int.cast_one, one_mul] using ev_poly_mem bound_graded_ideal_witt_constructions zero_le_one eval_univ_at_one_weight_submodule_polynomial_decomposition_2 hD
  have hI1 : (monomial I 1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d := mem_closed_sublevel_iff.mpr fun a ha => by
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]
  have hH : H ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d := by
    simpa only [univ_eq_one, Int.cast_one, one_mul] using ev_poly_mem bound_graded_ideal_witt_constructions zero_le_one eval_univ_at_one_weight_submodule_polynomial_decomposition_3 hI1
  by_cases hI : 3 * θ < d
  ·
    refine Submodule.mem_sup_right ⟨?_, ?_⟩
    · rw [show pair_shift p K m P * (E * H * Q) = H * (pair_shift p K m P * E * Q) by ring]
      exact theta_set_closed_under_multiplication (monomial_in_ball v hI) _
    · exact weight_lt_submodule_monotone_params (fun _ => le_rfl) (by linarith)
        (mem_set2_mul_add_grade (eval_preserves_membership_gamma hP) (mem_set2_mul_add_grade (mem_set_mul_add_grade hE hH) hQ))
  ·
    refine Submodule.mem_sup_left (hK _ ?_ ?_ ?_)
    · exact norm_set_monotone_membership (fun _ => le_rfl) (by linarith) (weight_lt_subset_weight_le (mem_set2_mul_add_grade (mem_set_mul_add_grade hE hH) hQ))
    · have := mem_set2_mul_add_grade (mem_set_mul_add_grade (ev_poly_mem bound_graded_ideal_witt_constructions le_rfl (eval_subset_at_zero (by decide) (by decide)) hD)
        (ev_poly_mem bound_graded_ideal_witt_constructions le_rfl eval_tail_at_zero hI1)) (weight_lt_submodule_monotone_params (indicator_le_one_weight_submodule_polynomial_decomposition {4, 5, 6}) le_rfl hQ)
      exact weight_lt_submodule_monotone_params (fun _ => le_rfl) (by simp) this
    · have := mem_set_mul_add_grade (mem_set_mul_add_grade (ev_poly_mem (T := {0, 1}) bound_graded_ideal_witt_constructions le_rfl (eval_subset_at_zero (by decide) (by decide)) hD)
        (norm_set_monotone_membership (indicator_le_one_weight_submodule_polynomial_decomposition {0, 1}) le_rfl hH)) (weight_lt_subset_weight_le (weight_lt_submodule_monotone_params (indicator_le_one_weight_submodule_polynomial_decomposition {0, 1}) le_rfl hQ))
      exact norm_set_monotone_membership (fun _ => le_rfl) (by push_cast; linarith) this

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition
