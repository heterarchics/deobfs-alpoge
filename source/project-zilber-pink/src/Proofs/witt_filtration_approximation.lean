module
public import Proofs.derivative_constraint_submodule
public import Proofs.witt_vector_rename_weight

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
open MvPolynomial valuation_weight_filtration

section Z_satisfies_relation
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}
  {a a' b b' : WittVector p S}

structure witt_congruence_pair (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : coeff_in_filter_scaled Φ 0 m b
  diff : coeff_in_filter_scaled Φ (-1) m (a - b)

theorem witt_congruence_pair.left (hm : Monotone Φ.F) (h : witt_congruence_pair Φ m a b) : coeff_in_filter_scaled Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem witt_congruence_pair.sub_2 (h : witt_congruence_pair Φ m a b) (h' : witt_congruence_pair Φ m a' b') : witt_congruence_pair Φ m (a - a') (b - b') :=
  ⟨by convert h.base.add h'.base.neg_2 using 1; abel,
    by convert h.diff.add h'.diff.neg_2 using 1; abel⟩

theorem witt_congruence_pair.mul (hm : Monotone Φ.F) (h : witt_congruence_pair Φ m a b) (h' : witt_congruence_pair Φ m a' b') :
    witt_congruence_pair Φ m (a * a') (b * b') :=
  ⟨(h.base.mul h'.base).of_equality (by norm_num), by
    rw [show a * a' - b * b' = (a - b) * a' + b * (a' - b') by ring1]
    exact ((h.diff.mul (h'.left hm)).add (h.base.mul h'.diff)).of_equality (by norm_num)⟩

theorem witt_congruence_pair.pow (hm : Monotone Φ.F) (h : witt_congruence_pair Φ m a b) (e : ℕ) : witt_congruence_pair Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using coeff_in_filter_scaled.one_2, by simpa using coeff_in_filter_scaled.integrable_zero_2⟩
  | succ e ih => simpa only [pow_succ] using ih.mul hm h

end Z_satisfies_relation

def theta_proportionality (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def ad_orthogonality : Fin 2 → Fin 7 := ![0, 1]

theorem nonzero_equivalence (v k : Fin 3) : theta_proportionality v k ≠ 6 := by revert v k; decide

theorem ne_six_witt_filtration_valuation_bound_3 (k : Fin 2) : ad_orthogonality k ≠ 6 := by revert k; decide

theorem F_equivalence_transfer (v k : Fin 3) : theta_proportionality v k ∈ one_2 := by revert v k; decide

theorem index_map_fin2_in_valid_set (k : Fin 2) : ad_orthogonality k ∈ one_2 := by revert k; decide

theorem eq_id_when_ne_six {n : ℕ} {l : Fin 7} (h : l ≠ 6) : special_index_seq n l = n := by simp [special_index_seq, h]

theorem bound_graded_ideal_witt_constructions (m : ℕ) (l : Fin 7) : special_index_seq (m + 1) l ≤ m + 1 := by unfold special_index_seq; split_ifs <;> omega

theorem eq_compose (n : ℕ) (v k : Fin 3) : const_fin_fun 3 n k = special_index_seq n (theta_proportionality v k) :=
  (eq_id_when_ne_six (nonzero_equivalence v k)).symm

theorem witt_poly_two_eq_eval (n : ℕ) (k : Fin 2) : const_fin_fun 2 n k = special_index_seq n (ad_orthogonality k) := (eq_id_when_ne_six (ne_six_witt_filtration_valuation_bound_3 k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def ghost_component_from_witt (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (theta_proportionality v i)) (ad_orthogonality k)

private theorem sig_index_recovery (z : Fin 3 → A) (i : Fin 3) : sig v e z (theta_proportionality v i) = z i := by
  fin_cases v <;> fin_cases i <;> rfl

theorem map_preserves_sig (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (ad_orthogonality k)) = sig v e (fun i => f (z i)) (ad_orthogonality k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, ad_orthogonality]

theorem ring_hom_commutes_with_witt_filtration_valuation_bound (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) :
    f (ghost_component_from_witt v e w k) = ghost_component_from_witt v e (fun l => f (w l)) k := map_preserves_sig v e f _ k

theorem of_sig_indexed (z : Fin 3 → A) (k : Fin 2) : ghost_component_from_witt v e (sig v e z) k = sig v e z (ad_orthogonality k) := by
  simp only [ghost_component_from_witt, sig_index_recovery]

end ring

section to_module_map
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} (v : Fin 3)
  (e : ℕ)

theorem sig_preserves_witt_vector_bound (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, coeff_in_filter_scaled Φ 1 m (z i))
    (k : Fin 2) : coeff_in_filter_scaled Φ (e + 1 : ℕ) m (sig v e z (ad_orthogonality k)) := by
  have h0 : coeff_in_filter_scaled Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : coeff_in_filter_scaled Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).of_equality (by simp)
  have h2 : coeff_in_filter_scaled Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]; exact h1.add h0.neg_2
  fin_cases v <;> fin_cases k <;> first | exact h0 | exact h1 | exact h2

theorem sig_preserves_witt_vector_equiv (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S}
    (hz : ∀ i, witt_congruence_pair Φ m (z i) (z' i)) (k : Fin 2) :
    witt_congruence_pair Φ m (sig v e z (ad_orthogonality k)) (sig v e z' (ad_orthogonality k)) := by
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  fin_cases v <;> fin_cases k <;> first | exact hz 0 | exact h1 | exact h1.sub_2 (hz 0)

end to_module_map

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def inv_sq : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) :=
  fun k => teichm_ller_lift p (special_index_seq (m + 1)) K (ad_orthogonality k) - ghost_component_from_witt v e (teichm_ller_lift p (special_index_seq (m + 1)) K) k

variable (K m) in
def alg_hom_rename : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 3 (m + 1)) →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1)) := rename (reindex_dependency_map (theta_proportionality v) (eq_compose (m + 1) v))

theorem evaluation_compatibility_witt_filtration_valuation_bound (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :
    alg_hom_rename K m v (ev K _ (option_elim_fun p K m v e) Q) = ev K _ (ghost_component_from_witt v e (teichm_ller_lift p (special_index_seq (m + 1)) K)) Q := by
  refine (ev_commutes_with_alg_hom_graded_ideal_witt_constructions _ _ Q).trans (congrArg (ev K _ · Q) (funext fun k => ?_))
  have hk : option_elim_fun p K m v e k = sig v e (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) (ad_orthogonality k) := by fin_cases k <;> rfl
  rw [triplet_structure.map, hk, map_preserves_sig]
  exact congrArg (sig v e · (ad_orthogonality k)) (funext (witt_vector_map_rename_compat (eq_compose (m + 1) v)))

theorem ghost_component_verschiebung_property {l : Fin 7} (hl : l ≠ 6) :
    coeff_in_filter_scaled (graded_ideal_generator p (special_index_seq (m + 1)) K (m + 1) Finset.univ) 1 m (teichm_ller_lift p (special_index_seq (m + 1)) K l) := by
  simpa [eq_id_when_ne_six hl] using valuation_on_basis_polynomial (p := p) (K := K) (dep := special_index_seq (m + 1)) (n := m + 1)
    Finset.univ l m

theorem ghost_component_bound_witt_filtration_valuation_bound (k : Fin 2) : coeff_in_filter_scaled (graded_ideal_generator p (special_index_seq (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (ghost_component_from_witt v e (teichm_ller_lift p (special_index_seq (m + 1)) K) k) :=
  sig_preserves_witt_vector_bound v e filtration_F_is_monotone (fun i => ghost_component_verschiebung_property (nonzero_equivalence v i)) k

theorem satisfies_witt_bound (k : Fin 2) :
    coeff_in_filter_scaled (graded_ideal_generator p (special_index_seq (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (inv_sq p K m v e k) := by
  show coeff_in_filter_scaled _ _ m (teichm_ller_lift p (special_index_seq (m + 1)) K (ad_orthogonality k) - ghost_component_from_witt v e (teichm_ller_lift p (special_index_seq (m + 1)) K) k)
  rw [sub_eq_add_neg]
  exact ((ghost_component_verschiebung_property (ne_six_witt_filtration_valuation_bound_3 k)).mono filtration_F_is_monotone (by omega)).add (ghost_component_bound_witt_filtration_valuation_bound v e k).neg_2

theorem map_preserves_witt_equivalence (y : triplet_structure p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ one_2) :
    witt_congruence_pair (weighted_ideal_valuation (special_index_seq (m + 1)) K (m + 1) one_2 y) m (teichm_ller_lift p (special_index_seq (m + 1)) K l)
      (triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))) y l) where
  base j _ := by simpa [triplet_structure.map] using constant_in_filtered_component y ((y l).coeff j)
  diff := by
    have hd : special_index_seq (m + 1) l = m + 1 := eq_id_when_ne_six hl
    simpa [hl', hd] using valuation_on_residual_polynomial (dep := special_index_seq (m + 1)) (n := m + 1) one_2 y l (m := m)
      (by rw [hd]; omega)

theorem integer_sig_satisfies_witt_bound (z : Fin 3 → ℤ) (k : Fin 2) :
    coeff_in_filter_scaled (weighted_ideal_valuation (special_index_seq (m + 1)) K (m + 1) one_2 (int_to_witt_vector p K (sig v e z))) (-1) m (inv_sq p K m v e k) := by
  have h := (map_preserves_witt_equivalence (m := m) (int_to_witt_vector p K (sig v e z)) (ne_six_witt_filtration_valuation_bound_3 k) (index_map_fin2_in_valid_set k)).sub_2
    (sig_preserves_witt_vector_equiv v e (monotone_filter_function _) (fun i => map_preserves_witt_equivalence (m := m) _ (nonzero_equivalence v i) (F_equivalence_transfer v i)) k)
  have h0 := map_preserves_sig v e (Int.castRingHom (WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))))) z k
  simp only [triplet_structure.map_teichmuller_2, int_to_witt_vector, sig_index_recovery, eq_intCast] at h h0
  simp only [h0, sub_self] at h
  have hd := h.diff
  rwa [sub_zero] at hd

theorem polynomial_evaluation_decomposition_witt_filtration_valuation_bound (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) :
    ev K _ (fun k => teichm_ller_lift p (special_index_seq (m + 1)) K (ad_orthogonality k)) P = ∑ I ∈ (distance_bound_for_approximants_probabilistic_independence_bounds p _ K P).support,
      alg_hom_rename K m v (ev K _ (option_elim_fun p K m v e) (D p K I P)) * ev K _ (inv_sq p K m v e) (monomial I 1) := by
  rw [show (fun k => teichm_ller_lift p (special_index_seq (m + 1)) K (ad_orthogonality k)) = ghost_component_from_witt v e (teichm_ller_lift p _ K) + inv_sq p K m v e from
    funext fun k => (add_sub_cancel _ _).symm, ev_add_eq_sum_D _ _ P subset_rfl]
  simp only [evaluation_compatibility_witt_filtration_valuation_bound]

theorem derivative_term_in_ball {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))} {δ : ℝ} (hδ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 δ)
    (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    alg_hom_rename K m v (ev K _ (option_elim_fun p K m v e) (D p K I P)) * ev K _ (inv_sq p K m v e) (monomial I 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (special_index_seq (m + 1)) K 1 ((e + 1) * δ) := by
  have hI : (monomial I 1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (degree_2 p 1 I) :=
    mem_closed_sublevel_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  rw [evaluation_compatibility_witt_filtration_valuation_bound]
  convert mem_set_mul_add_grade (ev_poly_mem (bound_graded_ideal_witt_constructions m) (ghost_component_bound_witt_filtration_valuation_bound v e) (mem_set_div_grade I hδ))
    (ev_poly_mem (bound_graded_ideal_witt_constructions m) (satisfies_witt_bound v e) hI) using 2
  push_cast; ring1

theorem monomial_eval_in_ball (z : Fin 3 → ℤ) {θ : ℝ} {I : spanning_communicator_condition (const_fin_fun 2 (m + 1))} (hI : θ < degree_2 p 1 I) :
    ev K _ (inv_sq p K m v e) (monomial I 1) ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (sig v e z)) (coefficients_small_mod_p one_2) θ :=
  mem_of_lt_implies_mem (monomial_evaluation_filtration_bound (bound_graded_ideal_witt_constructions m) (integer_sig_satisfies_witt_bound v e z) I) hI

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
