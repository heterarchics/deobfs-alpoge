import Proofs.witt_vector_frobenius_4
import Auxiliary.witt_teichmuller_twist

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem weight_mul_pow_eq_weight_scaled {σ : Type} (c : σ → ℕ) (a : grid_index_type (fun _ : σ => n)) :
    degree_2 p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb =>
    simp only [degree_2, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [degree_2, Finsupp.weight_single, monomial_weight, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem membership_transfer_scaled {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : computable_with_exp_bound K (fun _ : σ => n)}
    (h : Q ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
  rw [valuation_weight_filtration.weight_nat_to_int_cast] at h1
  have h2 : ((Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) :
      ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), weight_mul_pow_eq_weight_scaled]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem weight_add_mul_linear {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring

theorem finsupp_weight_zero_eq_zero {σ : Type} (a : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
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

theorem witt_vector_coefficient_bound_witt_vector_weight_filtration (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    valuation_weight_filtration.coeff_in_filter_scaled (p := p) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 0 m (c : WittVector p (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n))) :=
        fun j _ => by
  have e : (c : WittVector p (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
      ← map_intCast (C : K →+* computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n))]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero u _

theorem ghost_map_coefficient_bound_vietoris (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ m (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with hj
  · exact valuation_weight_filtration.weight_filtration_monotone u (h j hj) (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration u _)
  · exact zero_mem _

theorem ghost_map_coefficient_bound_v (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(zero_label, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ m (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [witt_vector_indeterminate, WittVector.coeff_mk]
  split_ifs with hj
  · exact valuation_weight_filtration.weight_filtration_monotone u (h j hj) (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration u _)
  · exact zero_mem _

theorem ghost_map_bound_weakened (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (ceil_t_pow m : ℕ)
    (hν : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ m (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n)) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) (((n : ℤ) - 1) * γ) m (def_witt_binomial_series (ι := ι) (φ := φ) (s := s) p K n ceil_t_pow) := by
  unfold def_witt_binomial_series
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((witt_vector_coefficient_bound_witt_vector_weight_filtration u m _).mul (hν.pow i)).approx_eq_gamma (zero_add _)).mono (valuation_weight_filtration.weight_filtration_monotone u)
    (mul_le_mul_of_nonneg_right hi' hγ)

theorem coeff_product_filtration_bound (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ) (h_gamma : ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (l : ι)
    (ceil_t_pow j : ℕ) (hx : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) h_gamma j (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l)))
    (hν : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ j (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n)) :
    (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l) * def_witt_binomial_series p K n ceil_t_pow).coeff j ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F ((h_gamma + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (ghost_map_bound_weakened u hγ ceil_t_pow j hν)) j le_rfl

theorem witt_poly_as_aeval (k : ℕ) (τ : ι → ℝ) :
    def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ = aeval fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) =>
      (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl v.1.1) * def_witt_binomial_series p K n (sum_lo_sq_times n k τ v.1.1)).coeff
          v.1.2 := rfl

theorem aeval_on_monomial_variable (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule (fun _ : ι => n))) =
      (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l) * def_witt_binomial_series p K n (sum_lo_sq_times n k τ l)).coeff j :=
  aeval_X _ _

theorem monomial_filtration_bound_witt_vector_weight_filtration (k : ℕ) (τ : ι → ℝ) (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ)
    (G : tree_node_tree_pullback_submodule (fun _ : ι => n) → ℤ)
    (hG : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => n), (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl v.1.1) *
      def_witt_binomial_series p K n (sum_lo_sq_times n k τ v.1.1)).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (G v))
    (a : grid_index_type (fun _ : ι => n)) (c : K) :
    def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (Finsupp.weight G a) := by
  rw [witt_poly_as_aeval]
  have hC : ∀ c : K, algebraMap K (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) c ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F 0 :=
      fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact valuation_weight_filtration.constant_in_weight_filtration_zero u c
  exact valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) (valuation_weight_filtration.weight_filtration_monotone u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

theorem aeval_polynomial_vanishing (k : ℕ) (τ : ι → ℝ) (u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(zero_label, j), hj.2⟩ ≤ 0) (P : computable_with_exp_bound K (fun _ : ι => n)) :
    def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ P ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => n), (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl v.1.1) *
      def_witt_binomial_series p K n (sum_lo_sq_times n k τ v.1.1)).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F ((fun _ => 0) v) := fun v =>
    valuation_weight_filtration.weight_filtration_monotone u (le_of_eq (by simp))
      (coeff_product_filtration_bound u 0 le_rfl v.1.1 _ v.1.2
        (ghost_map_coefficient_bound_vietoris u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (ghost_map_coefficient_bound_v u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := monomial_filtration_bound_witt_vector_weight_filtration k τ u _ hG a (P.coeff a)
  rwa [finsupp_weight_zero_eq_zero] at h

theorem monomial_norm_bound_witt_vector_weight_filtration (k : ℕ) (τ : ι → ℝ) (option_indexed_sequence : index_type_v1 ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, option_indexed_sequence (Sum.inl l) ≤ c l) (hg : option_indexed_sequence zero_label ≤ g) (a : grid_index_type (fun _ : ι => n)) (c₀ : K) :
    def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (option_indexed_sequence l : ℝ))
      (degree_2 p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * degree_2 p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n) → ℤ := fun v => ((option_indexed_sequence v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => n), (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl v.1.1) *
      def_witt_binomial_series p K n (sum_lo_sq_times n k τ v.1.1)).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F
        ((fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    valuation_weight_filtration.weight_filtration_monotone u (le_of_eq (by push_cast; ring))
      (coeff_product_filtration_bound u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (ghost_map_coefficient_bound_vietoris u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (ghost_map_coefficient_bound_v u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := membership_transfer_scaled option_indexed_sequence (monomial_filtration_bound_witt_vector_weight_filtration k τ u _ hG a c₀)
  rw [weight_add_mul_linear, valuation_weight_filtration.weight_nat_to_int_cast, valuation_weight_filtration.weight_nat_to_int_cast] at h
  refine mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h b hb).trans (le_of_eq ?_)
  have mu_transform := weight_mul_pow_eq_weight_scaled (p := p) c a
  have eval_permuted_u_factorization := weight_mul_pow_eq_weight_scaled (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -mu_transform - ((n : ℝ) - 1) * eval_permuted_u_factorization

theorem witt_poly_constant_coeff_one (hn : 0 < n) (ceil_t_pow : ℕ) :
    (def_witt_binomial_series (ι := ι) (φ := φ) (s := s) p K n ceil_t_pow).coeff 0 = 1 := by
  let c₀ : WittVector p (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) →+* computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (witt_vector_indeterminate p K n) = 0 := by simp [c₀, witt_vector_indeterminate]
  have e : (def_witt_binomial_series (ι := ι) (φ := φ) (s := s) p K n ceil_t_pow).coeff 0 = c₀ (def_witt_binomial_series p K n ceil_t_pow) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, def_witt_binomial_series, map_sum, Finset.sum_range_succ']
  simp [hν]

theorem coeff_zero_of_single_variable_poly {σ : Type} (hn : 0 < n) (l : σ) :
    (teichm_ller_lift p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule (fun _ : σ => n)) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  exact dif_pos hn

theorem composition_commutes_with_rename (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ).comp (map_stab p (fun _ : ι => n) K) =
      (map_stab p (fun _ : index_type_v1 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0) =
      (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (coeff_zero_of_single_variable_poly hn l)).trans (aeval_on_monomial_variable k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, witt_poly_constant_coeff_one hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, map_stab, map_stab, aeval_X, aeval_X, map_pow, e]

end

open Classical in
theorem witt_poly_is_witt_vector : prop_witt_eval_map_properties := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := aeval_polynomial_vanishing (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = constant_degree_element n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h b hb
    rw [weight_indicator_eq_apply] at h1
    show b (constant_degree_element n hn) = 0
    omega
  ·
    have h := aeval_polynomial_vanishing (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((ghost_component_indicator_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
          (fun l j hj => by simp [ghost_component_indicator_witt_vector_weight_filtration])
      (fun j hj => by simp [ghost_component_indicator_witt_vector_weight_filtration, zero_label]) P
    have h' := membership_transfer_scaled ghost_component_indicator_witt_vector_weight_filtration h
    have hω : ∀ l, right_component_weight (ι := ι) (φ := φ) (s := s) l ≤ (ghost_component_indicator_witt_vector_weight_filtration l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [right_component_weight, ghost_component_indicator_witt_vector_weight_filtration]
    refine mem_closed_sublevel_iff.2 fun b hb => (weighted_sum_monotone_in_weights hω b).trans
        ((mem_closed_sublevel_iff.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, real_weight_function_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) n k τ l ≤ (nat_weight_function n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [real_weight_function_witt_vector_weight_filtration, nat_weight_function]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K
        (fun l => (nat_weight_function n k τ l : ℝ))
        (degree_2 p (fun l => (sum_lo_sq_times n k τ l : ℝ)) a + ((n : ℝ) - 1) * degree_2 p 1 a) := by
      have := monomial_norm_bound_witt_vector_weight_filtration (s := s) (φ := φ) (p := p) (K := K) k τ (nat_weight_function n k τ)
          (sum_lo_sq_times n k τ) 1
        (fun l => le_rfl) (by simp [nat_weight_function, zero_label]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine mem_closed_sublevel_iff.2 fun b hb => (weighted_sum_monotone_in_weights hω b).trans ((mem_closed_sublevel_iff.1 h b hb).trans ?_)
    exact add_le_add (mem_closed_sublevel_iff.1 he a ha) (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : def_witt_algebra_eval_map (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1
        (degree_2 p 1 a + ((n : ℝ) - 1) * degree_2 p 1 a) := by
      have := monomial_norm_bound_witt_vector_weight_filtration (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1)
          (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h b hb).trans ?_
    calc degree_2 p 1 a + ((n : ℝ) - 1) * degree_2 p 1 a = n * degree_2 p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (composition_commutes_with_rename hn k τ) _

end bounded_height_framework.E.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace graded_weight_subalgebra

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def integer_weight_function_graded_weight_subalgebra (v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n)) : ℤ := ((nat_weight_function n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def filtered_subalgebra_def : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
      (integer_weight_function_graded_weight_subalgebra (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : computable_with_exp_bound K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem finsupp_weight_eq_int_cast (a : grid_index_type (fun _ : index_type_v1 ι φ s => n)) :
    Finsupp.weight (integer_weight_function_graded_weight_subalgebra p n k τ) a = (indicator_at_offset p n k τ a : ℤ) := by
  rw [indicator_at_offset, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [integer_weight_function_graded_weight_subalgebra]

theorem weighted_homogeneous_mem_submodule {F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} {N : ℕ}
    (h : F ∈ (filtered_subalgebra_def p K n k τ).F N) : F ∈ support_exact_submodule p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [support_exact_submodule, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [finsupp_weight_eq_int_cast] at h'
  exact_mod_cast h'

theorem generator_filtration_membership (l : index_type_v1 ι φ s) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_subalgebra_def p K n k τ) (nat_weight_function n k τ l) m (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K l) := by
  intro j _
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (integer_weight_function_graded_weight_subalgebra p n k τ) (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s =>
      n)) using 1
    simp [integer_weight_function_graded_weight_subalgebra]
  · exact zero_mem _

theorem extended_weight_equals_E (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (sum_lo_sq_times n k τ) a ≤ E) :
    Finsupp.weight (nat_weight_function (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (zero_label : index_type_v1 ι φ s)
          (E - Finsupp.weight (sum_lo_sq_times n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
        Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • sum_lo_sq_times n k τ l) + (E - Finsupp.weight (sum_lo_sq_times n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem weight_as_sum_over_support (S : index_type_v1 ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (nat_weight_function n k τ v : ℤ) = (Finsupp.weight (nat_weight_function n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}

theorem filtration_mul_prod {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, valuation_weight_filtration.coeff_in_filter_scaled Φ (γ v) m (f v)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact valuation_weight_filtration.coeff_in_filter_scaled.one_2
  | insert v t boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end graded_weight_subalgebra

end bounded_height_framework.E.diophantine_approximation_main_5

end

end
