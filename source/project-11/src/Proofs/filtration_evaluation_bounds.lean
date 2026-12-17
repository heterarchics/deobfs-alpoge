import Proofs.lattice_interpolation_height
import Proofs.witt_vector_evaluation_3
import Proofs.graded_ideal_witt_constructions
import Proofs.weight_submodule_monotone
import Proofs.recursive_bound_estimates

section

noncomputable section
namespace multivariate_polynomial_homogeneous.tower_double_exp_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (ball_monotone_membership mem_weighted_set_from_filtration eval_filtration_element_in_valuation_set strict_gamma_subset
  weight_univ_eq_one weight_nonneg_witt_filtration_valuation_bound)

section polynomial_filtration_2
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ}
  {L : Type} [DecidableEq L] {dep : L → ℕ} {K : Type} [CommRing K] {γ : ℝ}

private theorem filtration_sub_closed_under_subtraction {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {g : ℤ} {a b : WittVector p S}
    (ha : valuation_weight_filtration.coeff_in_filter_scaled Φ g m a) (hb : valuation_weight_filtration.coeff_in_filter_scaled Φ g m b) : valuation_weight_filtration.coeff_in_filter_scaled Φ g m (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.tag_negate

private theorem evaluation_bounded_by_filtration [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
    [Algebra K S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0)
    {z : witt_vector_family p σ S} {g : ℤ} (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled Φ g m (z l)) (I : grid_index_type (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (level_weight p I l : ℤ)) :=
  filtration_bound_from_coefficients Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem weighted_sum_real_identity [Fintype σ] [DecidableEq σ] (g : ℤ)
    (I : grid_index_type (fun _ : σ => m + 1)) :
    ((g * ∑ l, (level_weight p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * field_extension_degree p 1 I := by
  rw [weight_one_eval_formula]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem evaluation_in_filtration_module [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : witt_vector_family p σ (computable_with_exp_bound K dep)} {g : ℤ} (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) T) g m (z l))
    (I : grid_index_type (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (g * field_extension_degree p 1 I) := by
  classical
  have := Fintype.ofFinite σ
  rw [← weighted_sum_real_identity]
  exact mem_weighted_set_from_filtration hn (evaluation_bounded_by_filtration (Φ := graded_ideal_generator p dep K (m + 1) T)
    (valuation_weight_filtration.weight_filtration_monotone _) (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) hz I c)

theorem evaluation_scales_filtration_by_g [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : witt_vector_family p σ (computable_with_exp_bound K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) T) g m (z l)) {A : computable_with_exp_bound K (fun _ : σ => m + 1)}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) :
    ev K _ z A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ball_monotone_membership (fun _ => le_rfl) ?_
    (evaluation_in_filtration_module hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha) (by exact_mod_cast hg)

theorem monomial_evaluation_in_small_filtration [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {y : witt_vector_family p L K} {z : witt_vector_family p σ (computable_with_exp_bound K dep)}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector dep K (m + 1) T y) (-1) m (z l)) {I : grid_index_type (fun _ : σ => m + 1)}
    (hI : γ < field_extension_degree p 1 I) :
    ev K _ z (monomial I 1) ∈ comap_submodule_graded_ideal_witt_constructions dep K y (indicator_function_graded_ideal_witt_constructions T) γ := by
  classical
  have := Fintype.ofFinite σ
  have h := evaluation_bounded_by_filtration (K := K) (Φ := twisted_ideal_by_witt_vector dep K (m + 1) T y)
    (fun _ _ hxy _ hP => valuation_weight_filtration.weight_filtration_monotone _ hxy hP)
    (fun c => by
      change alg_ev_map dep K y (algebraMap K _ c) ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K _).F 0
      rw [AlgHom.commutes]
      exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c) hz I 1
  rw [neg_mul] at h
  have h' := eval_filtration_element_in_valuation_set hn h
  rw [weighted_sum_real_identity, Int.cast_one, one_mul] at h'
  exact strict_gamma_subset hI h'

end polynomial_filtration_2

private theorem solution_set_closed_under_list_update {L V : Type} [DecidableEq L] {p : ℕ}
    [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → ℤ} {q : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N}
    (x₀ : boolean_formula (bounded_height_framework.move_type L V)) (l : List (boolean_formula (bounded_height_framework.move_type L V)))
    (h0 : q ∈ bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p dep N y x₀) (hl : ∀ w ∈ l, q ∈ bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p dep N y w) :
    q ∈ bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..),
      ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

section points
variable {ι κ φ : Type} {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def indexed_family_component (i : Fin s) : witt_vector_family p ι (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ (m + 1) s)) :=
  fun l => duality_pairing_construction_instance (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def base_component_witt_vector : witt_vector_family p ι (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ (m + 1) s)) :=
  fun l => duality_pairing_construction_instance (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem decomposition_sum_identity (i : Fin s) :
    indexed_family_component (κ := κ) (φ := φ) (m := m) p i + difference_map_for_index_i (κ := κ) (φ := φ) (n := m + 1) p i =
      base_component_witt_vector (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, indexed_family_component, base_component_witt_vector, difference_map_for_index_i]
  abel

theorem ev_succ_eq_eval_succ :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (base_component_witt_vector (κ := κ) (φ := φ) (m := m) (s := s) p) =
      algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p (m + 1) := by
  refine algHom_ext fun v => ?_
  rw [ev_witt_X_is_coeff, algebra_equiv_rename_constant_color, rename_X]
  change (teichm_ller_lift p (color_assignment ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl v.1.1)).coeff v.1.2 = _
  simp only [teichm_ller_lift, WittVector.coeff_mk,
    show v.1.2 < color_assignment ι κ φ (m + 1) s (.inl v.1.1) from v.2, ↓reduceDIte]
  rfl

theorem ev_indexed_succ_eq_indexed (i : Fin s) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (indexed_family_component (κ := κ) (φ := φ) (m := m) p i) =
      algebra_map_via_embedding (κ := κ) (φ := φ) p i := by
  refine algHom_ext fun v => ?_
  rw [ev_witt_X_is_coeff, algebra_map_via_embedding, rename_X]
  change (teichm_ller_lift p (color_assignment ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
  simp only [teichm_ller_lift, WittVector.coeff_mk,
    show v.1.2 < color_assignment ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2,
    ↓reduceDIte]
  rfl

private theorem conditional_bound [Finite (entropy_method_data ι κ φ s)] (T : Finset (entropy_method_data ι κ φ s))
    (t : entropy_method_data ι κ φ s) (ht : color_assignment ι κ φ (m + 1) s t = m + 1) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (color_assignment ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) T)
      (if t ∈ T then 1 else 0) m (duality_pairing_construction_instance (κ := κ) (φ := φ) (n := m + 1) p t) :=
  have := Fintype.ofFinite (entropy_method_data ι κ φ s)
  (graded_ideal_coefficient_property T t m).approx_eq_gamma (by rw [ht, Nat.sub_self, pow_zero])

theorem unit_bound_recursive_bound_estimates [Finite (entropy_method_data ι κ φ s)] (T : Finset (entropy_method_data ι κ φ s))
    (i : Fin s) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (color_assignment ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) T) 1 m
      (difference_map_for_index_i (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  have h t (ht : color_assignment ι κ φ (m + 1) s t = m + 1) :=
    (conditional_bound (p := p) T t ht).mono (valuation_weight_filtration.weight_filtration_monotone _) (by split_ifs <;> norm_num)
  filtration_sub_closed_under_subtraction (h _ rfl) (h _ rfl)

variable [Fintype ι] [Fintype κ] [Fintype φ]

theorem univ_bound (i : Fin s) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (color_assignment ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) 1 m
      (indexed_family_component (κ := κ) (φ := φ) (m := m) p i l) :=
  (conditional_bound Finset.univ _ rfl).approx_eq_gamma (by simp)

theorem zero_bound {i i' : Fin s} (hi : i' < i) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (color_assignment ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (filtered_prefix_subset κ i'))
      0 m (indexed_family_component (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : entropy_method_data ι κ φ s) ∉ filtered_prefix_subset κ i' := by
    simp [filtered_prefix_subset, not_le.2 hi]
  exact (conditional_bound (filtered_prefix_subset κ i') _ rfl).approx_eq_gamma (by simp [h])

theorem neg_one_congruence_bound (i : Fin s) (y : entropy_method_data ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)])
    (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (color_assignment ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (filtered_prefix_subset κ i)
      (int_to_witt_vector p _ y)) (-1) m (difference_map_for_index_i (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  set R := computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ (m + 1) s)
  set Φ := twisted_ideal_by_witt_vector (color_assignment ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (filtered_prefix_subset κ i)
    (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y)
  have hmem (t : entropy_method_data ι κ φ s) (ht : t ∈ filtered_prefix_subset κ i)
      (hd : color_assignment ι κ φ (m + 1) s t = m + 1) :
      valuation_weight_filtration.coeff_in_filter_scaled Φ (-1) m (teichm_ller_lift p (color_assignment ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) t - int_to_witt_vector p R y t) := by
    have h := coeff_neg_pow_eval (dep := color_assignment ι κ φ (m + 1) s) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (n := m + 1) (filtered_prefix_subset κ i) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y) t (m := m) (by omega)
    rw [ite_eq_left ht, hd, Nat.sub_self, pow_zero, witt_vector_family.witt_map_teichmuller_graded_ideal_witt_constructions] at h
    exact h
  have hE :
      valuation_weight_filtration.coeff_in_filter_scaled Φ (-1) m (int_to_witt_vector p R y (.inl l) - int_to_witt_vector p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have ht : WittVector.truncate (m + 1)
        (int_to_witt_vector p R y (.inl l) - int_to_witt_vector p R y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, truncate_teichmuller_congr (z' := fun _ => y (.inl l)) (hy l), sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have log_bound := hmem (.inl l) (by simp [filtered_prefix_subset]) rfl
  have h_indicator_eval := hmem (.inr (.inr (.inr (.inl (i, l))))) (by simp [filtered_prefix_subset]) rfl
  have key : difference_map_for_index_i (κ := κ) (φ := φ) (n := m + 1) p i l =
      (teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl l) - int_to_witt_vector p R y (.inl l) -
        (teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inr (.inr (.inl (i, l))))) -
          int_to_witt_vector p R y (.inr (.inr (.inr (.inl (i, l))))))) +
      (int_to_witt_vector p R y (.inl l) - int_to_witt_vector p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    unfold difference_map_for_index_i duality_pairing_construction_instance
    abel
  rw [key]
  exact (filtration_sub_closed_under_subtraction log_bound h_indicator_eval).add hE

end points

theorem main_lemma_step_two_holds : main_lemma_step_two := by
  intro _ ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A complex_invariance derivative_extension_analytic _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have not_indep_x := color_assignment_bounded_by_n (ι := ι) (κ := κ) (φ := φ) (s := s) hn
  set h_group_elem := 2 * base_weight k s * N
  set term : grid_index_type (fun _ : ι => m + 1) → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ (m + 1) s) := fun J =>
    algebra_map_via_embedding (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (difference_map_for_index_i (κ := κ) (φ := φ) (n := m + 1) p i)
        (monomial J 1) with log_height_bound
  set S := (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support
  have pair_shift_succ : algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ S, term J := by
    rw [← ev_succ_eq_eval_succ (κ := κ) (φ := φ) (m := m) (s := s) (p := p),
      ← decomposition_sum_identity (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      truncated_binomial_matrix _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [ev_indexed_succ_eq_indexed]
  have total_coeff_degree (J : grid_index_type (fun _ : ι => m + 1)) : term J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance := by
    have hB := evaluation_scales_filtration_by_g not_indep_x zero_le_one (univ_bound (p := p) i) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 J hC)
    have hH := evaluation_in_filtration_module not_indep_x (unit_bound_recursive_bound_estimates (p := p) Finset.univ i) J 1
    rw [ev_indexed_succ_eq_indexed, weight_univ_eq_one] at hB
    rw [weight_univ_eq_one] at hH
    exact ball_monotone_membership (fun _ => le_rfl) (by simp) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB hH)
  have hoff (J : grid_index_type (fun _ : ι => m + 1)) (left_kernel_of_one_minus_eps : field_extension_degree p 1 J ≤ h_group_elem) (i' : Fin s) (hi' : i' < i) :
      term J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (filtered_prefix_subset κ i')) h_group_elem := by
    have hB := evaluation_scales_filtration_by_g not_indep_x le_rfl (zero_bound (p := p) hi') (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 J hC)
    have hH := evaluation_in_filtration_module not_indep_x (unit_bound_recursive_bound_estimates (p := p) (filtered_prefix_subset κ i') i) J 1
    rw [ev_indexed_succ_eq_indexed] at hB
    exact ball_monotone_membership (fun _ => le_rfl) (by simpa using left_kernel_of_one_minus_eps) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB hH)
  refine ⟨S.filter (fun J => field_extension_degree p 1 J ≤ h_group_elem), fun J left_kernel_of_one_minus_eps => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 left_kernel_of_one_minus_eps).2
    exact ⟨hJ', total_coeff_degree J, hoff J hJ'⟩
  have hsplit : algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
      ∑ J ∈ S.filter (fun J => field_extension_degree p 1 J ≤ h_group_elem), term J * A =
        ∑ J ∈ S.filter (fun J => ¬ field_extension_degree p 1 J ≤ h_group_elem), term J * A := by
    rw [pair_shift_succ, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not S (fun J => field_extension_degree p 1 J ≤ h_group_elem)]
    exact add_sub_cancel_left _ _
  rw [hsplit]
  have existence_special_eigenvector (g : ι → Fin (bound_index ι (m + 1) s k + 1)) :
      ∑ J ∈ S.filter (fun J => ¬ field_extension_degree p 1 J ≤ h_group_elem), term J * A ∈
        comap_submodule_graded_ideal_witt_constructions (color_assignment ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p _ (y' (.inr (.inr (i, g)))))
          (indicator_function_graded_ideal_witt_constructions (filtered_prefix_subset κ i)) h_group_elem := by
    have hy (l : ι) : y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
        y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
      have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
      simp only [eval_sum_type_case, le_refl, ↓reduceIte] at h2
      exact h2.trans (hcong (.inr (.inr (i, g))) (.inl l)).symm
    refine Submodule.sum_mem _ fun J left_kernel_of_one_minus_eps => ?_
    have hI := monomial_evaluation_in_small_filtration not_indep_x (neg_one_congruence_bound (p := p) i _ hy)
      (not_le.1 (Finset.mem_filter.1 left_kernel_of_one_minus_eps).2)
    have e : term J * A = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1)
        (difference_map_for_index_i (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) *
          (algebra_map_via_embedding (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) * A) := by
      simp only [log_height_bound]
      ring
    rw [e]
    exact ideal_closed_under_multiplication_graded_ideal_witt_constructions (weight_nonneg_witt_filtration_valuation_bound _) hI _
  refine ⟨Submodule.sum_mem _ fun J _ => mem_open_sublevel_iff.2 fun a ha =>
    (mem_closed_sublevel_iff.1 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (total_coeff_degree J) hA) a ha).trans_lt hN, ?_⟩
  exact solution_set_closed_under_list_update _ _ (existence_special_eigenvector _) fun w hw => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact existence_special_eigenvector g

end multivariate_polynomial_homogeneous.tower_double_exp_bound
