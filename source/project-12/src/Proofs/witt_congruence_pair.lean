module
public import Proofs.derivative_constraint_submodule
public import Proofs.witt_vector_valuation_rename

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
open MvPolynomial valuation_weight_filtration

section of_target
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} {a a' b b' : WittVector p S}

structure witt_congruence_pair (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : coeff_in_filter_scaled Φ 0 m b
  diff : coeff_in_filter_scaled Φ (-1) m (a - b)

theorem witt_congruence_pair.left (hm : Monotone Φ.F) (h : witt_congruence_pair Φ m a b) : coeff_in_filter_scaled Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem witt_congruence_pair.sub_2 (h : witt_congruence_pair Φ m a b) (h' : witt_congruence_pair Φ m a' b') : witt_congruence_pair Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.val_le_neg, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.val_le_neg

theorem witt_congruence_pair.mul (hm : Monotone Φ.F) (h : witt_congruence_pair Φ m a b) (h' : witt_congruence_pair Φ m a' b') : witt_congruence_pair Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).approx_eq_gamma (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).approx_eq_gamma (by simp)).add ((h.base.mul h'.diff).approx_eq_gamma (by simp))

theorem witt_congruence_pair.pow (hm : Monotone Φ.F) (h : witt_congruence_pair Φ m a b) (e : ℕ) : witt_congruence_pair Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using coeff_in_filter_scaled.one_2, by simpa using coeff_in_filter_scaled.zero_2⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end of_target

def curve_point_to_tuple (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def index_map_fin2_to_fin7 : Fin 2 → Fin 7 := ![0, 1]

theorem index_map_fin3_avoids_six (v k : Fin 3) : curve_point_to_tuple v k ≠ 6 := by revert v k; decide
theorem index_map_fin2_avoids_six (k : Fin 2) : index_map_fin2_to_fin7 k ≠ 6 := by revert k; decide
theorem index_map_fin3_in_valid_set (v k : Fin 3) : curve_point_to_tuple v k ∈ one_2 := by revert v k; decide
theorem index_map_fin2_in_valid_set (k : Fin 2) : index_map_fin2_to_fin7 k ∈ one_2 := by revert k; decide

theorem ghost_component_identity_for_non_six {n : ℕ} {l : Fin 7} (h : l ≠ 6) : special_index_seq n l = n := ite_eq_right h
theorem ghost_component_succ_bound (m : ℕ) (l : Fin 7) : special_index_seq (m + 1) l ≤ m + 1 := by unfold special_index_seq; split_ifs <;> omega
theorem polynomial_coeff_equals_ghost_component (n : ℕ) (v k : Fin 3) : const_fin_fun 3 n k = special_index_seq n (curve_point_to_tuple v k) := (ghost_component_identity_for_non_six (index_map_fin3_avoids_six v k)).symm
theorem witt_poly_two_eq_eval (n : ℕ) (k : Fin 2) : const_fin_fun 2 n k = special_index_seq n (index_map_fin2_to_fin7 k) := (ghost_component_identity_for_non_six (index_map_fin2_avoids_six k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def ghost_component_from_witt (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (curve_point_to_tuple v i)) (index_map_fin2_to_fin7 k)

theorem map_sig_component (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (index_map_fin2_to_fin7 k)) = sig v e (fun i => f (z i)) (index_map_fin2_to_fin7 k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, index_map_fin2_to_fin7]

theorem ring_hom_commutes_with_ghost_component (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (ghost_component_from_witt v e w k) = ghost_component_from_witt v e (fun l => f (w l)) k :=
  map_sig_component v e f _ k

theorem ghost_component_of_sig (z : Fin 3 → A) (k : Fin 2) : ghost_component_from_witt v e (sig v e z) k = sig v e z (index_map_fin2_to_fin7 k) := by
  have : (fun i => sig v e z (curve_point_to_tuple v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [ghost_component_from_witt, this]
end ring

section to_module_map
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} (v : Fin 3) (e : ℕ)

theorem phi_preserves_sig_bound (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, coeff_in_filter_scaled Φ 1 m (z i)) (k : Fin 2) :
    coeff_in_filter_scaled Φ (e + 1 : ℕ) m (sig v e z (index_map_fin2_to_fin7 k)) := by
  have h0 : coeff_in_filter_scaled Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : coeff_in_filter_scaled Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).approx_eq_gamma (by simp)
  have h2 : coeff_in_filter_scaled Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.val_le_neg
  fin_cases v <;> fin_cases k <;> assumption

theorem phi_preserves_sig_congruence (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, witt_congruence_pair Φ m (z i) (z' i)) (k : Fin 2) :
    witt_congruence_pair Φ m (sig v e z (index_map_fin2_to_fin7 k)) (sig v e z' (index_map_fin2_to_fin7 k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.sub_2 h0
  fin_cases v <;> fin_cases k <;> assumption
end to_module_map

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def inverse_log_squared : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin 2) (computable_with_exp_bound K (special_index_seq (m + 1))) :=
  fun k => teichm_ller_lift p (special_index_seq (m + 1)) K (index_map_fin2_to_fin7 k) - ghost_component_from_witt v e (teichm_ller_lift p (special_index_seq (m + 1)) K) k

variable (K m) in
def alg_hom_rename : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →ₐ[K] computable_with_exp_bound K (special_index_seq (m + 1)) := rename (reindex_dependency_map (curve_point_to_tuple v) (polynomial_coeff_equals_ghost_component (m + 1) v))

theorem eval_commutes_with_rename_witt_filtration_valuation_bound (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    alg_hom_rename K m v (ev K _ (sig_pair_from_fin3 p K m v e) Q) = ev K _ (ghost_component_from_witt v e (teichm_ller_lift p (special_index_seq (m + 1)) K)) Q := by
  rw [ev_map_commute]
  congr 2
  funext k
  have hx : sig_pair_from_fin3 p K m v e k = sig v e (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) (index_map_fin2_to_fin7 k) := by fin_cases k <;> rfl
  rw [main_hypothesis_structure_valuation_geometric_conditions_2.map, hx, map_sig_component, ghost_component_from_witt]
  congr 1
  funext i
  exact witt_vector_map_rename_coeff (polynomial_coeff_equals_ghost_component (m + 1) v) i

theorem witt_poly_component_bound {l : Fin 7} (hl : l ≠ 6) :
    coeff_in_filter_scaled (graded_ideal_generator p (special_index_seq (m + 1)) K (m + 1) Finset.univ) 1 m (teichm_ller_lift p (special_index_seq (m + 1)) K l) := by
  simpa [ghost_component_identity_for_non_six hl] using graded_ideal_coefficient_property (p := p) (dep := special_index_seq (m + 1)) (K := K) (n := m + 1) Finset.univ l m

theorem ghost_component_bound_witt_filtration_valuation_bound (k : Fin 2) : coeff_in_filter_scaled (graded_ideal_generator p (special_index_seq (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (ghost_component_from_witt v e (teichm_ller_lift p (special_index_seq (m + 1)) K) k) :=
  phi_preserves_sig_bound v e filtration_F_is_monotone (fun i => witt_poly_component_bound (index_map_fin3_avoids_six v i)) k

theorem correction_term_bound (k : Fin 2) :
    coeff_in_filter_scaled (graded_ideal_generator p (special_index_seq (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (inverse_log_squared p K m v e k) := by
  rw [inverse_log_squared, sub_eq_add_neg]
  exact ((witt_poly_component_bound (index_map_fin2_avoids_six k)).mono filtration_F_is_monotone (by omega)).add (ghost_component_bound_witt_filtration_valuation_bound v e k).val_le_neg

theorem map_congruence_component (y : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ one_2) :
    witt_congruence_pair (twisted_ideal_by_witt_vector (special_index_seq (m + 1)) K (m + 1) one_2 y) m (teichm_ller_lift p (special_index_seq (m + 1)) K l)
      (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K (special_index_seq (m + 1))) y l) := by
  refine ⟨coeff_in_filter_scaled.subfield_x (constants_in_filtration_y_zero y) (y l), ?_⟩
  simpa [ghost_component_identity_for_non_six hl, hl'] using coeff_neg_pow_eval (dep := special_index_seq (m + 1)) (n := m + 1) one_2 y l (m := m)
    (by rw [ghost_component_identity_for_non_six hl]; omega)

theorem correction_term_negative_bound (z : Fin 3 → ℤ) (k : Fin 2) :
    coeff_in_filter_scaled (twisted_ideal_by_witt_vector (special_index_seq (m + 1)) K (m + 1) one_2 (int_to_witt_vector p K (sig v e z))) (-1) m (inverse_log_squared p K m v e k) := by
  set y := int_to_witt_vector p K (sig v e z) with hy
  have h1 := map_congruence_component (m := m) y (index_map_fin2_avoids_six k) (index_map_fin2_in_valid_set k)
  have h2 := phi_preserves_sig_congruence v e (monotone_filter_function y) (fun i => map_congruence_component (m := m) y (index_map_fin3_avoids_six v i) (index_map_fin3_in_valid_set v i)) k
  have h3 := (h1.sub_2 h2).diff
  have h4 : ghost_component_from_witt v e (main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K (special_index_seq (m + 1))) y) k = main_hypothesis_structure_valuation_geometric_conditions_2.map (C : K →+* computable_with_exp_bound K (special_index_seq (m + 1))) y (index_map_fin2_to_fin7 k) := by
    rw [hy, main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_teichmuller_graded_ideal_witt_constructions]
    have := ring_hom_commutes_with_ghost_component v e (Int.castRingHom (WittVector p (computable_with_exp_bound K (special_index_seq (m + 1))))) (sig v e z) k
    rw [ghost_component_of_sig] at this
    exact this.symm
  rw [ghost_component_from_witt] at h4
  rwa [h4, sub_self, sub_zero] at h3

theorem polynomial_decomposition_formula (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    ev K _ (fun k => teichm_ller_lift p (special_index_seq (m + 1)) K (index_map_fin2_to_fin7 k)) P = ∑ I ∈ (frobenius_composition p _ K P).support,
      alg_hom_rename K m v (ev K _ (sig_pair_from_fin3 p K m v e) (D p K I P)) * ev K _ (inverse_log_squared p K m v e) (monomial I 1) := by
  have : (fun k => teichm_ller_lift p (special_index_seq (m + 1)) K (index_map_fin2_to_fin7 k)) = ghost_component_from_witt v e (teichm_ller_lift p (special_index_seq (m + 1)) K) + inverse_log_squared p K m v e := by
    funext k; simp [inverse_log_squared]
  rw [this, truncated_binomial_matrix _ _ P subset_rfl]
  simp only [eval_commutes_with_rename_witt_filtration_valuation_bound]

theorem evaluation_bound_monomial_membership {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} {δ : ℝ} (hδ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 δ) (I : grid_index_type (const_fin_fun 2 (m + 1))) :
    alg_hom_rename K m v (ev K _ (sig_pair_from_fin3 p K m v e) (D p K I P)) * ev K _ (inverse_log_squared p K m v e) (monomial I 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (special_index_seq (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := eval_maps_valuation_set (ghost_component_succ_bound m) (ghost_component_bound_witt_filtration_valuation_bound v e) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hδ)
  have hI : (monomial I 1 : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (dual_vector_sum_formula p 1 I) :=
    mem_closed_sublevel_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := eval_maps_valuation_set (ghost_component_succ_bound m) (correction_term_bound v e) hI
  rw [eval_commutes_with_rename_witt_filtration_valuation_bound]
  convert mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2 using 2
  push_cast; ring

theorem monomial_eval_in_ball (z : Fin 3 → ℤ) {θ : ℝ} {I : grid_index_type (const_fin_fun 2 (m + 1))} (hI : θ < dual_vector_sum_formula p 1 I) :
    ev K _ (inverse_log_squared p K m v e) (monomial I 1) ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (sig v e z)) (indicator_function_graded_ideal_witt_constructions one_2) θ :=
  strict_gamma_subset (evaluation_monomial_membership_witt_filtration_valuation_bound (ghost_component_succ_bound m) (correction_term_negative_bound v e z) I) hI

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
