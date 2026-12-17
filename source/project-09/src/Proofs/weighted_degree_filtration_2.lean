import Proofs.support_weight_truncation

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem weight_single_witt_vector_weight_filtration (m : ℕ) :
    indicator_nonneg_real (φ := φ) (s := s) p n k τ (Finsupp.single (constant_degree_element n hn) m) = m := by
  unfold indicator_nonneg_real
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [constant_degree_element, zero_label, nat_weight_function]

theorem weight_additive_witt_vector_weight_filtration (a b : grid_index_type (fun _ : index_type_v1 ι φ s => n)) :
    indicator_nonneg_real p n k τ (a + b) = indicator_nonneg_real p n k τ a + indicator_nonneg_real p n k τ b := by
  unfold indicator_nonneg_real
  exact map_add _ a b

theorem weighted_degree_eq_sum (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) (S : Finset (grid_index_type (fun _ : index_type_v1 ι φ s => n)))
    (hS : F.support ⊆ S) :
    matrix_step_filtration_foundations p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (constant_degree_element n hn) (N - indicator_nonneg_real p n k τ a)) (F.coeff a) := by
  unfold matrix_step_filtration_foundations
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem add_witt_vector_weight_filtration (F G : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    matrix_step_filtration_foundations p K n k hn τ N (F + G) = matrix_step_filtration_foundations p K n k hn τ N F + matrix_step_filtration_foundations p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1, notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [weighted_degree_eq_sum p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    weighted_degree_eq_sum p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    weighted_degree_eq_sum p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem weighted_degree_smul (c : K) (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    matrix_step_filtration_foundations p K n k hn τ N (c • F) = c • matrix_step_filtration_foundations p K n k hn τ N F := by
  rw [weighted_degree_eq_sum p K n k hn τ N (c • F) F.support support_smul, matrix_step_filtration_foundations, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def matrix_step_filtration_foundations.weighted_degree_linear_map : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) →ₗ[K] computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) where
  toFun := matrix_step_filtration_foundations p K n k hn τ N
  map_add' := add_witt_vector_weight_filtration p K n k hn τ N
  map_smul' := weighted_degree_smul p K n k hn τ N

theorem weighted_degree_finset_sum {α : Type*} (S : Finset α) (f : α → computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    matrix_step_filtration_foundations p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, matrix_step_filtration_foundations p K n k hn τ N (f i) :=
  map_sum (matrix_step_filtration_foundations.weighted_degree_linear_map p K n k hn τ N) f S

theorem weighted_degree_monomial (b : grid_index_type (fun _ : index_type_v1 ι φ s => n)) (c : K) :
    matrix_step_filtration_foundations p K n k hn τ N (monomial b c) = monomial (b + Finsupp.single (constant_degree_element n hn) (N - indicator_nonneg_real p n k τ b)) c := by
  classical
  rw [weighted_degree_eq_sum p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem weighted_degree_support_restrict (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) (S : Set (grid_index_type (fun _ : index_type_v1 ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (constant_degree_element n hn) (N - indicator_nonneg_real p n k τ a) ∈ S) :
    matrix_step_filtration_foundations p K n k hn τ N F ∈ restrictSupport K S := by
  unfold matrix_step_filtration_foundations
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem weight_bounded_by_N {F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (hF : F ∈ support_bounded_submodule p K n k τ N)
    {a : grid_index_type (fun _ : index_type_v1 ι φ s => n)} (ha : a ∈ F.support) : indicator_nonneg_real p n k τ a ≤ N := by
  unfold support_bounded_submodule at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem mul_witt_vector_weight_filtration (N' : ℕ) {F G : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (hF : F ∈ support_bounded_submodule p K n k τ N)
    (hG : G ∈ support_bounded_submodule p K n k τ N') :
    matrix_step_filtration_foundations p K n k hn τ (N + N') (F * G) = matrix_step_filtration_foundations p K n k hn τ N F * matrix_step_filtration_foundations p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, weighted_degree_eq_sum p K n k hn τ N F F.support subset_rfl,
    weighted_degree_eq_sum p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [weighted_degree_finset_sum, weighted_degree_monomial]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := weight_bounded_by_N p K n k τ N hF ha
  have h2 := weight_bounded_by_N p K n k τ N' hG hb
  rw [monomial_mul, weight_additive_witt_vector_weight_filtration,
    show N + N' - (indicator_nonneg_real p n k τ a + indicator_nonneg_real p n k τ b) = (N - indicator_nonneg_real p n k τ a) + (N' - indicator_nonneg_real p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem weighted_degree_one : matrix_step_filtration_foundations (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (constant_degree_element n hn) ^ N := by
  rw [← C_1, C_apply, weighted_degree_monomial, X_pow_eq_monomial]
  congr 1
  simp [indicator_nonneg_real]

theorem weighted_degree_range {F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (hF : F ∈ support_bounded_submodule p K n k τ N) :
    matrix_step_filtration_foundations p K n k hn τ N F ∈ support_exact_submodule p K n k τ N := by
  unfold support_exact_submodule
  refine weighted_degree_support_restrict p K n k hn τ N F _ fun a ha => ?_
  show indicator_nonneg_real p n k τ (a + Finsupp.single (constant_degree_element n hn) (N - indicator_nonneg_real p n k τ a)) = N
  rw [weight_additive_witt_vector_weight_filtration, weight_single_witt_vector_weight_filtration]
  have := weight_bounded_by_N p K n k τ N hF ha
  omega

theorem weight_add_single_index (ω : index_type_v1 ι φ s → ℝ) (a : grid_index_type (fun _ : index_type_v1 ι φ s => n)) (m : ℕ) :
    dual_vector_sum_formula p ω (a + Finsupp.single (constant_degree_element n hn) m) = dual_vector_sum_formula p ω a + m * (ω zero_label * monomial_weight p (constant_degree_element (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold dual_vector_sum_formula
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem weight_factor_formula : monomial_weight p (constant_degree_element (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [monomial_weight, constant_degree_element, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem filter_shift_bound_additive {F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (d : ℝ) (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d) :
    matrix_step_filtration_foundations p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold weight_le_submodule_graded_ideal_witt_constructions_2 at hF ⊢
  refine weighted_degree_support_restrict p K n k hn τ N F _ fun a ha => ?_
  have h1 : dual_vector_sum_formula p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show dual_vector_sum_formula p 1 (a + Finsupp.single (constant_degree_element n hn) (N - indicator_nonneg_real p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [weight_add_single_index, weight_factor_formula p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - indicator_nonneg_real p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - indicator_nonneg_real p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem trunc_preserves_weighted_bound {F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (d : ℝ)
    (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (right_component_weight (ι := ι) (φ := φ) (s := s)) d) :
    matrix_step_filtration_foundations p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (right_component_weight (ι := ι) (φ := φ) (s := s)) d := by
  unfold weight_le_submodule_graded_ideal_witt_constructions_2 at hF ⊢
  refine weighted_degree_support_restrict p K n k hn τ N F _ fun a ha => ?_
  have h1 : dual_vector_sum_formula p right_component_weight a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show dual_vector_sum_formula p right_component_weight (a + Finsupp.single (constant_degree_element n hn) (N - indicator_nonneg_real p n k τ a)) ≤ d
  have h0 : right_component_weight (ι := ι) (φ := φ) (s := s) zero_label = 0 := rfl
  rw [weight_add_single_index, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem weight_of_special_weight_formula (a : grid_index_type (fun _ : index_type_v1 ι φ s => n)) :
    dual_vector_sum_formula p (real_weight_function_witt_vector_weight_filtration n k τ) a = (indicator_nonneg_real p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [dual_vector_sum_formula, indicator_nonneg_real, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : real_weight_function_witt_vector_weight_filtration n k τ l = (nat_weight_function n k τ l : ℝ) := by rcases l with l | u | q <;> simp [real_weight_function_witt_vector_weight_filtration, nat_weight_function]
  simp only [monomial_weight, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem weighted_set_equiv_scaled (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) (E : ℕ) :
    F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration n k τ) E ↔ F ∈ support_bounded_submodule p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have h_set_eq_singleton : {a : grid_index_type (fun _ : index_type_v1 ι φ s => n) | dual_vector_sum_formula p (real_weight_function_witt_vector_weight_filtration n k τ) a ≤ (E : ℝ)} =
      {a | indicator_nonneg_real p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, weight_of_special_weight_formula p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold weight_le_submodule_graded_ideal_witt_constructions_2 support_bounded_submodule
  rw [h_set_eq_singleton]

theorem monomial_drop_zero_coeff (e : grid_index_type (fun _ : index_type_v1 ι φ s => n)) (he : e (constant_degree_element n hn) = 0) (m : ℕ) (c : K) :
    specialized_aeval K n hn (monomial (e + Finsupp.single (constant_degree_element n hn) m) c) = monomial e c := by
  have h1 : specialized_aeval K n hn (X (constant_degree_element (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [specialized_aeval]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold specialized_aeval
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v boolean_component_weight => ?_
  have hv' : v ≠ constant_degree_element n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp boolean_component_weight) he
  simp [hv']

theorem trunc_inverts_monomial_lift {G : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} (hG : G ∈ support_exact_submodule p K n k τ N) :
    matrix_step_filtration_foundations p K n k hn τ N (specialized_aeval K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, indicator_nonneg_real p n k τ b = N := fun b hb => by
    unfold support_exact_submodule at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, weighted_degree_finset_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := weight_additive_witt_vector_weight_filtration p n k τ (b.erase (constant_degree_element n hn)) (Finsupp.single (constant_degree_element n hn) (b (constant_degree_element n hn)))
  rw [Finsupp.erase_add_single, weight_single_witt_vector_weight_filtration, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (constant_degree_element n hn) + Finsupp.single (constant_degree_element n hn) (b (constant_degree_element n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [monomial_drop_zero_coeff K n hn _ Finsupp.erase_same, weighted_degree_monomial,
    show N - indicator_nonneg_real p n k τ (b.erase (constant_degree_element n hn)) = b (constant_degree_element n hn) by omega]

end

theorem instance_witt_vector_weight_filtration : main_truncation_properties := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_, fun E => ?_,
    fun hG => ?_⟩
  · exact mul_witt_vector_weight_filtration p K n k hn τ N N' hF hG
  · exact weighted_degree_one p K n k hn τ N'
  · exact add_witt_vector_weight_filtration p K n k hn τ N F G
  · exact weighted_degree_smul p K n k hn τ N c F
  · exact weighted_degree_range p K n k hn τ N hF
  · exact filter_shift_bound_additive p K n k hn τ N d hF
  · exact trunc_preserves_weighted_bound p K n k hn τ N d hF
  · exact weighted_set_equiv_scaled p K n k hn τ F E
  · exact trunc_inverts_monomial_lift p K n k hn τ N hG

end bounded_height_framework.E.diophantine_approximation_main_4
