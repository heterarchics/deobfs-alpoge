import Proofs.support_weight_truncation
import Auxiliary.witt_teichmuller_twist

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem weight_mul_pow_eq_weight_scaled {σ : Type} (c : σ → ℕ) (a : spanning_communicator_condition (fun _ : σ => n)) :
    degree_2 p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb =>
    simp only [degree_2, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [degree_2, Finsupp.weight_single, dvd_map, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem mem_filter_implies_scaled_mem {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : σ => n)}
    (h : Q ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
  rw [valuation_weight_filtration.finsupp_weight_coe_int_valuation_weight_filtration] at h1
  have h2 : ((Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), weight_mul_pow_eq_weight_scaled]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem weight_add_mul_linear {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring

theorem weight_zero_function {σ : Type} (a : σ →₀ ℕ) : Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]

theorem weight_indicator_eq_apply {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp

variable {ι φ : Type} {s : ℕ}

def ghost_component_indicator_witt_vector_weight_filtration : index_type_v1 ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

theorem ghost_map_coefficient_bound_zero (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    valuation_weight_filtration.coeff_in_filter_scaled (p := p) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 0 m (c : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast, ← map_intCast (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n))]
  exact valuation_weight_filtration.constant_in_flag_zero u _

theorem ghost_map_coefficient_bound_vietoris (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ m (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with hj
  · exact valuation_weight_filtration.weighted_flag_monotone u (h j hj) (valuation_weight_filtration.monomial_in_finite_support_set u _)
  · exact zero_mem _

theorem ghost_map_coefficient_bound_v (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(zero_label, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ m (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [witt_vector_indeterminate, WittVector.coeff_mk]
  split_ifs with hj
  · exact valuation_weight_filtration.weighted_flag_monotone u (h j hj) (valuation_weight_filtration.monomial_in_finite_support_set u _)
  · exact zero_mem _

theorem ghost_map_bound_weakened (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (ceil_t_pow m : ℕ)
    (hν : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ m (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n)) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) (((n : ℤ) - 1) * γ) m (witt_frobenius_correction_poly (ι := ι) (φ := φ) (s := s) p K n ceil_t_pow) := by
  unfold witt_frobenius_correction_poly
  refine valuation_weight_filtration.coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((ghost_map_coefficient_bound_zero u m _).mul (hν.pow i)).of_equality (zero_add _)).mono (valuation_weight_filtration.weighted_flag_monotone u)
    (mul_le_mul_of_nonneg_right hi' hγ)

theorem product_coefficient_filtration_bound (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ) (h_gamma_2 : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι)
    (ceil_t_pow j : ℕ) (hx : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) h_gamma_2 j (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l)))
    (hν : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ j (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n)) :
    (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l) * witt_frobenius_correction_poly p K n ceil_t_pow).coeff j ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F ((h_gamma_2 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (ghost_map_bound_weakened u hγ ceil_t_pow j hν)) j le_rfl

theorem aeval_monomial_expansion_witt_vector_weight_filtration (k : ℕ) (τ : ι → ℝ) :
    witt_algebra_map (s := s) (φ := φ) p K n k τ = aeval fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) =>
      (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl v.1.1) * witt_frobenius_correction_poly p K n (entropy_bound_function n k τ v.1.1)).coeff v.1.2 := rfl

theorem aeval_on_monomial_variable (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    witt_algebra_map (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule (fun _ : ι => n))) =
      (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l) * witt_frobenius_correction_poly p K n (entropy_bound_function n k τ l)).coeff j :=
  aeval_X _ _

theorem aeval_monomial_filtration_bound (k : ℕ) (τ : ι → ℝ) (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ)
    (G : tree_node_tree_pullback_submodule (fun _ : ι => n) → ℤ)
    (hG : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => n), (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl v.1.1) *
      witt_frobenius_correction_poly p K n (entropy_bound_function n k τ v.1.1)).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (G v))
    (a : spanning_communicator_condition (fun _ : ι => n)) (c : K) :
    witt_algebra_map (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (Finsupp.weight G a) := by
  rw [aeval_monomial_expansion_witt_vector_weight_filtration]
  have hC : ∀ c : K, algebraMap K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n)) c ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact valuation_weight_filtration.constant_in_flag_zero u c
  exact valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_le (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) (valuation_weight_filtration.weighted_flag_monotone u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

theorem aeval_polynomial_vanishing (k : ℕ) (τ : ι → ℝ) (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(zero_label, j), hj.2⟩ ≤ 0) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : ι => n)) :
    witt_algebra_map (s := s) (φ := φ) p K n k τ P ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => n), (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl v.1.1) *
      witt_frobenius_correction_poly p K n (entropy_bound_function n k τ v.1.1)).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F ((fun _ => 0) v) := fun v =>
    valuation_weight_filtration.weighted_flag_monotone u (le_of_eq (by simp))
      (product_coefficient_filtration_bound u 0 le_rfl v.1.1 _ v.1.2
        (ghost_map_coefficient_bound_vietoris u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (ghost_map_coefficient_bound_v u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := aeval_monomial_filtration_bound k τ u _ hG a (P.coeff a)
  rwa [weight_zero_function] at h

theorem monomial_norm_bound_witt_vector_weight_filtration (k : ℕ) (τ : ι → ℝ) (matrix_to_complex : index_type_v1 ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, matrix_to_complex (Sum.inl l) ≤ c l) (hg : matrix_to_complex zero_label ≤ g) (a : spanning_communicator_condition (fun _ : ι => n)) (c₀ : K) :
    witt_algebra_map (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (matrix_to_complex l : ℝ))
      (degree_2 p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * degree_2 p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ := fun v => ((matrix_to_complex v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => n), (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl v.1.1) *
      witt_frobenius_correction_poly p K n (entropy_bound_function n k τ v.1.1)).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F
        ((fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    valuation_weight_filtration.weighted_flag_monotone u (le_of_eq (by push_cast; ring))
      (product_coefficient_filtration_bound u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (ghost_map_coefficient_bound_vietoris u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (ghost_map_coefficient_bound_v u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := mem_filter_implies_scaled_mem matrix_to_complex (aeval_monomial_filtration_bound k τ u _ hG a c₀)
  rw [weight_add_mul_linear, valuation_weight_filtration.finsupp_weight_coe_int_valuation_weight_filtration, valuation_weight_filtration.finsupp_weight_coe_int_valuation_weight_filtration] at h
  refine mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h b hb).trans (le_of_eq ?_)
  have mu_transform := weight_mul_pow_eq_weight_scaled (p := p) c a
  have eval_permuted_u_factorization := weight_mul_pow_eq_weight_scaled (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -mu_transform - ((n : ℝ) - 1) * eval_permuted_u_factorization

theorem coeff_zero_of_construction_eq_one (hn : 0 < n) (ceil_t_pow : ℕ) : (witt_frobenius_correction_poly (ι := ι) (φ := φ) (s := s) p K n ceil_t_pow).coeff 0 = 1 := by
  let c₀ : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n)) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (witt_vector_indeterminate p K n) = 0 := by simp [c₀, witt_vector_indeterminate]
  have e : (witt_frobenius_correction_poly (ι := ι) (φ := φ) (s := s) p K n ceil_t_pow).coeff 0 = c₀ (witt_frobenius_correction_poly p K n ceil_t_pow) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, witt_frobenius_correction_poly, map_sum, Finset.sum_range_succ']
  simp [hν]

theorem coeff_zero_of_single_variable_poly {σ : Type} (hn : 0 < n) (l : σ) :
    (teichm_ller_lift p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule (fun _ : σ => n)) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  exact dif_pos hn

theorem composition_commutes_with_rename (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (witt_algebra_map (s := s) (φ := φ) p K n k τ).comp (conjugate_tau p (fun _ : ι => n) K) =
      (conjugate_tau p (fun _ : index_type_v1 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : witt_algebra_map (s := s) (φ := φ) p K n k τ ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0) =
      (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (coeff_zero_of_single_variable_poly hn l)).trans (aeval_on_monomial_variable k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, coeff_zero_of_construction_eq_one hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, conjugate_tau, conjugate_tau, aeval_X, aeval_X, map_pow, e]

end

open Classical in
theorem ghost_map_properties_witt_vector_weight_filtration_3 : ghost_map_properties_witt_vector_weight_filtration_2 := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := aeval_polynomial_vanishing (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = diag_self n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h b hb
    rw [weight_indicator_eq_apply] at h1
    show b (diag_self n hn) = 0
    omega
  ·
    have h := aeval_polynomial_vanishing (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((ghost_component_indicator_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ)) (fun l j hj => by simp [ghost_component_indicator_witt_vector_weight_filtration])
      (fun j hj => by simp [ghost_component_indicator_witt_vector_weight_filtration, zero_label]) P
    have h' := mem_filter_implies_scaled_mem ghost_component_indicator_witt_vector_weight_filtration h
    have hω : ∀ l, right_component_weight (ι := ι) (φ := φ) (s := s) l ≤ (ghost_component_indicator_witt_vector_weight_filtration l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [right_component_weight, ghost_component_indicator_witt_vector_weight_filtration]
    refine mem_closed_sublevel_iff.2 fun b hb => (valuation_ring_monotone_in_bound hω b).trans ((mem_closed_sublevel_iff.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, symm_tau_J_relations (ι := ι) (φ := φ) (s := s) n k τ l ≤ (nat_weight_function n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [symm_tau_J_relations, nat_weight_function]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : witt_algebra_map (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (nat_weight_function n k τ l : ℝ))
        (degree_2 p (fun l => (entropy_bound_function n k τ l : ℝ)) a + ((n : ℝ) - 1) * degree_2 p 1 a) := by
      have := monomial_norm_bound_witt_vector_weight_filtration (s := s) (φ := φ) (p := p) (K := K) k τ (nat_weight_function n k τ) (entropy_bound_function n k τ) 1
        (fun l => le_rfl) (by simp [nat_weight_function, zero_label]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine mem_closed_sublevel_iff.2 fun b hb => (valuation_ring_monotone_in_bound hω b).trans ((mem_closed_sublevel_iff.1 h b hb).trans ?_)
    exact add_le_add (mem_closed_sublevel_iff.1 he a ha) (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : witt_algebra_map (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1
        (degree_2 p 1 a + ((n : ℝ) - 1) * degree_2 p 1 a) := by
      have := monomial_norm_bound_witt_vector_weight_filtration (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1) (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h b hb).trans ?_
    calc degree_2 p 1 a + ((n : ℝ) - 1) * degree_2 p 1 a = n * degree_2 p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (composition_commutes_with_rename hn k τ) _

end bounded_height_framework.E.diophantine_approximation_main_3
