import Proofs.witt_approximation_core
import Proofs.universal_sum_matrix_bound
import Proofs.homogeneous_elimination

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace ghost_component_weight

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def ghost_component_weight_2 (v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem ghost_coeff_scaled_monomial (σ : ℤ) (t : Fin 3) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) (if t = 1 then 0 else σ) m
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < const_fin_fun 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K t).coeff j = X w := by
    rw [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * ghost_component_weight_2 p m w := by
    by_cases ht : t = 1 <;> simp [ghost_component_weight_2, w, ht]
  rw [hc, hw]
  exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (fun v => σ * ghost_component_weight_2 p m v) w

private theorem ghost_coeff_mapped_witt_vector (σ : ℤ) (θ : WittVector p K) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) 0 m
        (WittVector.map (C : K →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _

private theorem ghost_component_frobenius_property (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) σ m (witt_vector_pair_construction p K m θ e i) := by
  have h0 := ghost_coeff_scaled_monomial (p := p) (K := K) (m := m) σ 0
  have h1 := ghost_coeff_scaled_monomial (p := p) (K := K) (m := m) σ 1
  have h2 := ghost_coeff_scaled_monomial (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((ghost_coeff_mapped_witt_vector σ θ).mul h0).approx_eq_gamma (zero_add σ)
  have hl := ((h1.pow e).mul h2).approx_eq_gamma (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem weight_of_support_element_ghost_component_weight {θ : WittVector p K} {e : ℕ} {a : grid_index_type (const_fin_fun 2 (m + 1))} {c : K}
    {b : grid_index_type (const_fin_fun 3 (m + 1))} (hb : b ∈ (ev K _ (witt_vector_pair_construction p K m θ e) (monomial a c)).support) :
    Finsupp.weight (ghost_component_weight_2 p m) b = ∑ i, (level_weight p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (ghost_component_weight_2 p m) b ≤ σ * ∑ i, (level_weight p a i : ℤ) := by
    intro σ
    have homogeneous_form_eval_diophantine_approximation_main_2 : ev K _ (witt_vector_pair_construction p K m θ e) (monomial a c) ∈
        (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v).F (σ * ∑ i, (level_weight p a i : ℤ)) := by
      refine filtration_bound_from_coefficients (K := K) (dep := const_fin_fun 2 (m + 1)) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v)
          (valuation_weight_filtration.weight_filtration_monotone _)
        (fun c => ?_) (z := witt_vector_pair_construction p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c
      · exact ghost_component_frobenius_property σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := valuation_weight_filtration.weight_filtration_mem_iff.1 homogeneous_form_eval_diophantine_approximation_main_2 b hb
    have hσ : Finsupp.weight (fun v => σ * ghost_component_weight_2 p m v) b = σ * Finsupp.weight (ghost_component_weight_2 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem weight_decomposition_for_D {θ : WittVector p K} {e : ℕ} {I : grid_index_type (const_fin_fun 2 (m + 1))}
    {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} {b : grid_index_type (const_fin_fun 3 (m + 1))}
    (hb : b ∈ (ev K _ (witt_vector_pair_construction p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support,
      degree_2 p 1 a = (Finsupp.weight (ghost_component_weight_2 p m) b : ℤ) *
               ((p : ℝ) / (p : ℝ) ^ (m + 1)) + degree_2 p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h_const_apply⟩ := hasse_derivative_support_weight_bound ha'
  refine ⟨a, ha, ?_⟩
  rw [weight_of_support_element_ghost_component_weight hb']
  simp only [weight_one_eval_formula, h_const_apply, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem support_weight_split {θ : WittVector p K} {e : ℕ} {g γ : ℝ} {P P' : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}
    (h : P + P' ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g) (hP : ∀ a ∈ P.support, degree_2 p 1 a = γ)
    (hP' : ∀ a ∈ P'.support, degree_2 p 1 a ≠ γ) : P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g := by
  simp only [evaluation_submodule_height_bound_framework_4, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (witt_vector_pair_construction p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * degree_2 p 1 I ≤ (b (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (witt_vector_pair_construction p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * degree_2 p 1 I ≤ (b (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (witt_vector_pair_construction p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := weight_decomposition_for_D hb
    obtain ⟨a', ha', hd'⟩ := weight_decomposition_for_D hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end ghost_component_weight

open ghost_component_weight in
theorem holds_weighted_homogeneous_ideal_bound_3 : ghost_component_weight := by
  intro p _ K _ m q θ r l T s P h h0
  classical
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * monomial_weight p v) (degree_2 p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if degree_2 p 1 a = degree_2 p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, degree_2 p 1 a = degree_2 p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have h_prod_bound : ∀ a ∈ (P - P₁).support, degree_2 p 1 a ≠ degree_2 p 1 a₀ := fun a ha total_coeff_degree => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left total_coeff_degree, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, degree_2 p 1 a₀, fun hz => ?_, ?_, mem_valuation_set_iff_val_eq.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  simp only [submodule_intersection_construction_height_bound_framework_4, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨mem_closed_sublevel_iff.2 fun a ha => mem_closed_sublevel_iff.1 h.1 a (hsupp a ha).2, fun v e he positive_definite_lattice_reduction_holds => ?_⟩
  refine support_weight_split (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_prod_bound
  rw [add_sub_cancel]
  exact h.2 v e he positive_definite_lattice_reduction_holds

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

end

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

theorem diophantine_approximation_existence_witt_approximation_core (m N : ℕ) (hN : 2 * m + 3 ≤ N) : homogeneous_poly_annihilation m N ((N + 1) ^ (4 * m + 2)) := by
  have le : weighted_degree_support.bound_r_m_N 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := weighted_degree_support.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem theorem_applied (q : ℕ) : uniform_existence_property q (shifted_composite_expr q) (power_of_4_minus_one q) (exponent_bound_formula_witt_approximation_core q) :=
  main_result_witt_approximation_core (derive_hypothesis_A (from_hF witt_vector_map_lemma_instance) auxiliary_condition_instance)
      (opaque_composition_statement derivative_bound_lemma_instance holds_weighted_homogeneous_ideal_bound_3)
    (fun q l => bounded_height_framework.E.witt_approximation_core.approximation_transfer_3.sum_bound_implies_matrix_bound_witt_vector_polynomial_bounds_3 2 q _ _ l
      (bounded_height_framework.E.witt_approximation_core.approximation_transfer_3.universal_sum_bound_result 2 (q + 1) (offset_q_plus_four q) (linear_expr_3q_plus_16 q) (holds_witt_approximation_core_3 q).1
          (holds_witt_approximation_core_3 q).2 l))
    diophantine_approximation_existence_witt_approximation_core q

end bounded_height_framework.height_bound_framework.witt_approximation_core
