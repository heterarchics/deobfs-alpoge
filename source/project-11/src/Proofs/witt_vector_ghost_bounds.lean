import Proofs.witt_vector_binomial_series
import Auxiliary.witt_teichmuller_twist

open scoped BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem weight_times_prime_pow_identity {σ : Type} (c : σ → ℕ) (a : grid_index_type (fun _ : σ => n)) :
    field_extension_degree p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [field_extension_degree]
  | add a b ha hb =>
    simp only [field_extension_degree, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [field_extension_degree, Finsupp.weight_single, monomial_weight, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

private theorem membership_transfer_via_weight {σ : Type} (c : σ → ℕ) {x : ℤ}
    {Q : computable_with_exp_bound K (fun _ : σ => n)}
    (h : Q ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
  rw [valuation_weight_filtration.weight_as_integer_sum] at h1
  have h2 : ((Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ)
      ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), weight_times_prime_pow_identity]
  exact mul_le_mul_of_nonneg_right h2 hp.le

private theorem finsupp_weight_additivity {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add,
    mul_left_comm]

private theorem finsupp_weight_single_bounds_group {σ : Type} (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (Finsupp.single w (1 : ℤ)) a = a w := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h <;> simp_all

variable {ι φ : Type} {s : ℕ}

private def ghost_component_indicator_bounds_group : variable_index_type_bounds_group ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

private theorem ghost_map_trunc_bound_zero (u : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    valuation_weight_filtration.coeff_in_filter_scaled (p := p) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) 0 m
      (c : WittVector p (computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
    ← map_intCast (C : K →+* computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n))]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero u _

omit [Fact p.Prime] in
private theorem ghost_map_trunc_bound_inl (u : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ m (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K (Sum.inl l)) :=
  fun j _ => by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with hj
  · exact valuation_weight_filtration.weight_filtration_monotone u (h j hj) (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration u _)
  · exact zero_mem _

omit [Fact p.Prime] in
private theorem ghost_map_trunc_bound_special (u : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(zero_marker, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ m (witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [witt_vector_x_generator, WittVector.coeff_mk]
  split_ifs with hj
  · exact valuation_weight_filtration.weight_filtration_monotone u (h j hj) (valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration u _)
  · exact zero_mem _

private theorem ghost_map_trunc_bound_scaled (u : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) → ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (m j : ℕ)
    (hν : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ j (witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p K n)) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) (((n : ℤ) - 1) * γ) j
      (witt_vector_binomial_series (ι := ι) (φ := φ) (s := s) p K n m) := by
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((ghost_map_trunc_bound_zero u j _).mul (hν.pow i)).approx_eq_gamma (zero_add _)).mono (valuation_weight_filtration.weight_filtration_monotone u)
    (mul_le_mul_of_nonneg_right hi' hγ)

private theorem coeff_product_in_filter
    (u : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) → ℤ) (h_gamma_2 : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι) (m j : ℕ)
    (hx : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) h_gamma_2 j (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K (Sum.inl l)))
    (hν : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) γ j (witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p K n)) :
    (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K (Sum.inl l) * witt_vector_binomial_series p K n m).coeff j ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F ((h_gamma_2 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (ghost_map_trunc_bound_scaled u hγ m j hν)) j le_rfl

private theorem monomial_image_in_weighted_filter (k : ℕ) (τ : ι → ℝ)
    (u : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) → ℤ) (G : tree_node_tree_pullback_submodule (fun _ : ι => n) → ℤ)
    (hG : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => n), (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K (Sum.inl v.1.1) *
      witt_vector_binomial_series p K n (ceiling_weighted_value n k τ v.1.1)).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (G v))
    (a : grid_index_type (fun _ : ι => n)) (c : K) :
    alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ (monomial a c) ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (Finsupp.weight G a) := by
  have hC : ∀ c : K, algebraMap K (computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) c ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact valuation_weight_filtration.constant_in_weight_filtration_zero u c
  exact valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u) (valuation_weight_filtration.weight_filtration_monotone u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

private theorem image_in_zero_filtration (k : ℕ) (τ : ι → ℝ)
    (u : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(zero_marker, j), hj.2⟩ ≤ 0) (P : computable_with_exp_bound K (fun _ : ι => n)) :
    alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ P ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have h := monomial_image_in_weighted_filter (p := p) (K := K) k τ u (fun _ => 0) (fun v =>
    valuation_weight_filtration.weight_filtration_monotone u (le_of_eq (by simp))
      (coeff_product_in_filter u 0 le_rfl v.1.1 _ v.1.2
        (ghost_map_trunc_bound_inl u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (ghost_map_trunc_bound_special u 0 (fun j hj => (hν j hj).trans (by simp)) _))) a (P.coeff a)
  rwa [show Finsupp.weight (fun _ : tree_node_tree_pullback_submodule (fun _ : ι => n) => (0 : ℤ)) a = 0 by
    simp [Finsupp.weight_apply]] at h

private theorem monomial_image_degree_bound_bounds_group (k : ℕ) (τ : ι → ℝ) (option_indexed_sequence : variable_index_type_bounds_group ι φ s → ℕ)
    (c : ι → ℕ) (g : ℕ) (hc : ∀ l, option_indexed_sequence (Sum.inl l) ≤ c l) (hg : option_indexed_sequence zero_marker ≤ g)
    (a : grid_index_type (fun _ : ι => n)) (c₀ : K) :
    alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (option_indexed_sequence l : ℝ))
      (field_extension_degree p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * field_extension_degree p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) → ℤ := fun v => ((option_indexed_sequence v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
    with hu
  have hG : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => n),
      (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K (Sum.inl v.1.1) *
        witt_vector_binomial_series p K n (ceiling_weighted_value n k τ v.1.1)).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F
        (((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) + ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) := fun v =>
    valuation_weight_filtration.weight_filtration_monotone u (le_of_eq (by push_cast; ring))
      (coeff_product_in_filter u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (ghost_map_trunc_bound_inl u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (ghost_map_trunc_bound_special u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := membership_transfer_via_weight option_indexed_sequence (monomial_image_in_weighted_filter k τ u _ hG a c₀)
  rw [finsupp_weight_additivity, valuation_weight_filtration.weight_as_integer_sum, valuation_weight_filtration.weight_as_integer_sum] at h
  refine mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h b hb).trans (le_of_eq ?_)
  have mu_transform := weight_times_prime_pow_identity (p := p) c a
  have eval_permuted_u_factorization := weight_times_prime_pow_identity (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -mu_transform - ((n : ℝ) - 1) * eval_permuted_u_factorization

private theorem constant_coeff_one (hn : 0 < n) (m : ℕ) :
    (witt_vector_binomial_series (ι := ι) (φ := φ) (s := s) p K n m).coeff 0 = 1 := by
  have hν : WittVector.constantCoeff (witt_vector_x_generator (ι := ι) (φ := φ) (s := s) p K n) = 0 := by
    simp [witt_vector_x_generator]
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [← WittVector.constantCoeff_apply, witt_vector_binomial_series, map_sum, Finset.sum_range_succ']
  simp [-WittVector.constantCoeff_apply, hν]

private theorem ring_hom_comp_rename_inl (k : ℕ) (τ : ι → ℝ) :
    (alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ).comp (map_stab p (fun _ : ι => n) K) =
      (map_stab p (fun _ : variable_index_type_bounds_group ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0) =
      (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K (Sum.inl l)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ (σ : Type) (l : σ), (teichm_ller_lift p (fun _ : σ => 0) K l).coeff 0 = 0 := by
        simp [teichm_ller_lift]
      rw [h0, h0, map_zero]
    · calc alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0)
          _ = alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ (X ⟨(l, 0), hn⟩) := by
            rw [show (teichm_ller_lift p (fun _ : ι => n) K l).coeff 0 = X ⟨(l, 0), hn⟩ by simp [teichm_ller_lift, hn]]
          _ = (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K (Sum.inl l) *
              witt_vector_binomial_series p K n (ceiling_weighted_value n k τ l)).coeff 0 := by
            exact aeval_X _ _
          _ = _ := by rw [WittVector.mul_coeff_zero, constant_coeff_one hn, mul_one]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, map_stab, map_stab, aeval_X, aeval_X, map_pow, e]

end

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (k : ℕ)
  (τ : ι → ℝ)

theorem image_support_restriction (hn : 0 < n) (P : computable_with_exp_bound K (fun _ : ι => n)) :
    alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ P ∈
      restrictSupport K {a | a (constant_degree_instance n hn) = 0} := by
  have h := image_in_zero_filtration (s := s) (φ := φ) (p := p) (K := K) k τ
    (Finsupp.single (constant_degree_instance n hn) 1)
    (fun l j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) => v.1.1) h) Sum.inl_ne_inr).le)
    (fun j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n) => v.1.2) h) hj.1.ne').le) P
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h b hb
  rw [finsupp_weight_single_bounds_group] at h1
  change b (constant_degree_instance n hn) = 0
  omega

theorem image_in_weighted_subspace_zero (P : computable_with_exp_bound K (fun _ : ι => n)) :
    alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K indicator_weight_function_bounds_group 0 := by
  have h := membership_transfer_via_weight (p := p) ghost_component_indicator_bounds_group
    (image_in_zero_filtration (s := s) (φ := φ) (p := p) (K := K) k τ _
      (fun l j hj => by simp [ghost_component_indicator_bounds_group])
      (fun j hj => by simp [ghost_component_indicator_bounds_group, zero_marker]) P)
  have hω : ∀ l, indicator_weight_function_bounds_group (ι := ι) (φ := φ) (s := s) l ≤ (ghost_component_indicator_bounds_group l : ℝ) := by
    rintro (l | _ | _) <;> simp [indicator_weight_function_bounds_group, ghost_component_indicator_bounds_group]
  exact mem_closed_sublevel_iff.2 fun b hb => (weighted_sum_monotone_in_weights hω b).trans ((mem_closed_sublevel_iff.1 h b hb).trans (by simp))

theorem image_weighted_subspace_pair {P : computable_with_exp_bound K (fun _ : ι => n)} {d e : ℝ} (hn : 0 < n)
    (hd : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d) (he : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (ceiling_weighted_value n k τ l : ℝ)) e) :
    alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (vertex_weight_fn n k τ) (e + (n - 1) * d) ∧
      alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (n * d) := by
  rw [P.as_sum, map_sum]
  constructor
  · refine sum_mem fun a ha => ?_
    have h := monomial_image_degree_bound_bounds_group (s := s) (φ := φ) (p := p) (K := K) k τ
      (nat_eval_on_sum_type n k τ) (ceiling_weighted_value n k τ) 1 (fun l => le_rfl)
      (by simp [nat_eval_on_sum_type, zero_marker]) a (P.coeff a)
    rw [Nat.cast_one] at h
    have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hn)
    have hω : ∀ l, vertex_weight_fn (ι := ι) (φ := φ) (s := s) n k τ l ≤
        (nat_eval_on_sum_type n k τ l : ℝ) := by
      rintro (l | _ | _) <;> simp [vertex_weight_fn, nat_eval_on_sum_type]
    refine mem_closed_sublevel_iff.2 fun b hb => (weighted_sum_monotone_in_weights hω b).trans ((mem_closed_sublevel_iff.1 h b hb).trans ?_)
    exact add_le_add (mem_closed_sublevel_iff.1 he a ha) (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hd a ha) hn1)
  · refine sum_mem fun a ha => ?_
    have h := monomial_image_degree_bound_bounds_group (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun _ => 1) (fun _ => 1) 1 (fun l => le_rfl) le_rfl a (P.coeff a)
    rw [Nat.cast_one] at h
    refine mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h b hb).trans ?_
    calc field_extension_degree p 1 a + ((n : ℝ) - 1) * field_extension_degree p 1 a = n * field_extension_degree p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hd a ha) n.cast_nonneg

theorem map_rename_inl_commute (U : MvPolynomial ι ℤ) :
    alg_hom_evaluation_map (s := s) (φ := φ) p K n k τ (map_stab p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
      map_stab p _ K (MvPolynomial.map (Int.castRingHom K)
        (rename (Sum.inl : ι → variable_index_type_bounds_group ι φ s) U)) := by
  rw [map_rename]
  exact AlgHom.congr_fun (ring_hom_comp_rename_inl k τ) _

end

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
