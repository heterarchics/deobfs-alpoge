import Proofs.witt_vector_frobenius_4
import Proofs.graded_ideal_witt_constructions
import Proofs.weight_submodule_monotone
import Proofs.frobenius_lift_filtration

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem weight_map_domain_formula {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem weight_scaled_by_constant {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem finsupp_weight_up_mul {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (weighted_degree_support.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [weighted_degree_support.finsupp_map_up_single, Finsupp.weight_single, Finsupp.weight_single,
                    smul_eq_mul, smul_eq_mul]; ring

private theorem finsupp_weight_monotone_in_weight {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact
                    Nat.mul_le_mul_left _ (h u)

private theorem monomial_in_restrict_support {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)}
    {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]

section map_stab
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)

private abbrev finsupp_up_add_hom : (index_type_v1 ι φ s →₀ ℕ) →+ grid_index_type (fun _ : index_type_v1 ι φ s => n) :=
  weighted_degree_support.up (weighted_degree_support.app_bot (dep := fun _ : index_type_v1 ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)

private theorem frobenius_on_witt_poly (K : Type) [Field K] (l : index_type_v1 ι φ s) :
    map_stab p (fun _ : index_type_v1 ι φ s => n) K (X l) =
      X (weighted_degree_support.app_bot (dep := fun _ : index_type_v1 ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [map_stab, aeval_X]
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos hn]
  rfl

private theorem frobenius_on_monomial (K : Type) [Field K] (b : index_type_v1 ι φ s →₀ ℕ) (c : K) :
    map_stab p (fun _ : index_type_v1 ι φ s => n) K (monomial b c) = monomial (finsupp_up_add_hom p hn b) c :=
  weighted_degree_support.alg_hom_sends_monomial_general (frobenius_on_witt_poly p hn K) b c

private theorem frobenius_map_monomial_sum_witt_vector_weight_filtration (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → index_type_v1 ι φ s →₀ ℕ)
    (c : α → ℤ) :
    map_stab p (fun _ : index_type_v1 ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (finsupp_up_add_hom p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, frobenius_on_monomial]

private theorem rename_inl_as_monomial_sum (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → index_type_v1 ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → index_type_v1 ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _

private theorem weight_of_up_mapped_finsupp (k : ℕ) (τ : ι → ℝ) (a : ι →₀ ℕ) :
    indicator_at_offset p n k τ (finsupp_up_add_hom (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (sum_lo_sq_times n k τ) a := by
  rw [indicator_at_offset, finsupp_weight_up_mul, weight_map_domain_formula, ← weight_scaled_by_constant]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [weighted_degree_support.app_bot, pow_zero, mul_one]
  rfl

end map_stab

section f_is_additive
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) {p : ℕ}
  [Fact p.Prime]
  {K : Type} [Field K]

private theorem prop_witt_twist_properties.mul_witt_vector_weight_filtration (hHL : prop_witt_twist_properties) {N N' : ℕ} {F G : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)}
    (hF : F ∈ support_bounded_submodule p K n k τ N) (hG : G ∈ support_bounded_submodule p K n k τ N') :
    matrix_step_filtration_foundations p K n k hn τ (N + N') (F * G) = matrix_step_filtration_foundations p K n k hn τ N F * matrix_step_filtration_foundations p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG

private theorem prop_witt_twist_properties.weighted_degree_one (hHL : prop_witt_twist_properties) (N : ℕ) :
    matrix_step_filtration_foundations (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (constant_degree_element n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1

private theorem prop_witt_twist_properties.add_witt_vector_weight_filtration (hHL : prop_witt_twist_properties) (N : ℕ) (F G : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    matrix_step_filtration_foundations p K n k hn τ N (F + G) = matrix_step_filtration_foundations p K n k hn τ N F + matrix_step_filtration_foundations p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1

private theorem prop_witt_twist_properties.operator_preserves_degree_bound (hHL : prop_witt_twist_properties) (N : ℕ)
    {F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} {d : ℝ}
    (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d) : matrix_step_filtration_foundations p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF

include hn in
private theorem prop_witt_twist_properties.weighted_set_equiv_scaled (hHL : prop_witt_twist_properties) (E : ℕ) (F : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration n k τ) E ↔ F ∈ support_bounded_submodule p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E

private theorem operator_monomial (N : ℕ) (m : grid_index_type (fun _ : index_type_v1 ι φ s => n)) (c : K) :
    matrix_step_filtration_foundations p K n k hn τ N (monomial m c) = monomial
        (m + Finsupp.single (constant_degree_element n hn) (N - indicator_at_offset p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [matrix_step_filtration_foundations, hc]
  · rw [matrix_step_filtration_foundations, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private theorem prop_witt_twist_properties.weighted_degree_finset_sum (hHL : prop_witt_twist_properties) (N : ℕ) {α : Type} (S : Finset α)
    (F : α → computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :
    matrix_step_filtration_foundations p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, matrix_step_filtration_foundations p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [matrix_step_filtration_foundations]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.add_witt_vector_weight_filtration hn τ, ih]

private theorem prop_witt_twist_properties.operator_power_identity (hHL : prop_witt_twist_properties) {B : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} {E : ℕ}
    (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration n k τ) E) (m : ℕ) :
    matrix_step_filtration_foundations p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = matrix_step_filtration_foundations p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.weighted_degree_one hn τ, pow_zero]
  | succ m ih =>
    have b_le_approximation : B ^ m ∈ support_bounded_submodule p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.weighted_set_equiv_scaled hn τ _ _).1 h
    have bdd_above_witness : B ∈ support_bounded_submodule p K n k τ (p ^ (n - 1) * E) := (hHL.weighted_set_equiv_scaled hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.mul_witt_vector_weight_filtration hn τ b_le_approximation bdd_above_witness]
    congr 1
    ring

end f_is_additive

section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
  [Fact p.Prime]

private theorem prop_witt_twist_properties.operator_frobenius_commutation (hHL : prop_witt_twist_properties) (U : MvPolynomial ι ℤ) :
    matrix_step_filtration_foundations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (p ^ (n - 1) * max_poly_weight (sum_lo_sq_times n k τ) U)
        (map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → index_type_v1 ι φ s) U))) =
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _)
               (hom (s := s) (φ := φ) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) U) U)) := by
  rw [rename_inl_as_monomial_sum, hom, frobenius_map_monomial_sum_witt_vector_weight_filtration p hn, frobenius_map_monomial_sum_witt_vector_weight_filtration p hn, hHL.weighted_degree_finset_sum hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [operator_monomial, weight_of_up_mapped_finsupp, map_add, weighted_degree_support.finsupp_map_up_single, ← mul_tsub]
  rfl

include hn in
private theorem mapped_integer_poly_in_filter (U : MvPolynomial ι ℤ) :
    map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → index_type_v1 ι φ s) U)) ∈
      support_bounded_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (p ^ (n - 1) * max_poly_weight (sum_lo_sq_times n k τ) U) := by
  rw [rename_inl_as_monomial_sum, frobenius_map_monomial_sum_witt_vector_weight_filtration p hn]
  refine Submodule.sum_mem _ fun a ha => monomial_in_restrict_support ?_ _
  show indicator_at_offset p n k τ _ ≤ _
  rw [weight_of_up_mapped_finsupp]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (sum_lo_sq_times n k τ) a) ha)

include hn in
private theorem bounded_degree_poly_in_filter {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → index_type_v1 ι φ s) U)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 d := by
  rw [rename_inl_as_monomial_sum, frobenius_map_monomial_sum_witt_vector_weight_filtration p hn]
  refine Submodule.sum_mem _ fun a ha => monomial_in_restrict_support ?_ _
  show degree_2 p 1 _ ≤ (d : ℝ)
  rw [weighted_degree_support.weight_of_unit_exponent_embedding_image (fun _ => hn), weight_map_domain_formula]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1

end hom

private theorem degree_bound_arithmetic_witt_vector_weight_filtration {n k G c0 max_poly_weight : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc0 : c0 = (n + 1) * k ^ 2)
    (e_mul_u_eq_zero : max_poly_weight ≤ c0 * k) :
    G * max_poly_weight + c0 * k + n * k ≤ degree_bound_coefficient_witt_vector_weight_filtration n k ∧ G * k + 2 * G + n * k ≤ degree_bound_coefficient_witt_vector_weight_filtration n k := by
  have hE : degree_bound_coefficient_witt_vector_weight_filtration n k = 12 * (c0 * k ^ 3) := by rw [degree_bound_coefficient_witt_vector_weight_filtration, count_bound_formula, hc0]; ring
  have k_at_least_three : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have transfer_prop_a : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have degree_le_x : k ≤ k ^ 2 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 2 := Nat.pow_le_pow_right hk (by norm_num)
  have e1 : G * max_poly_weight ≤ c0 * k ^ 3 :=
    calc G * max_poly_weight ≤ k * (c0 * k) := Nat.mul_le_mul hG e_mul_u_eq_zero
      _ = c0 * k ^ 2 := by ring
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by norm_num))
  have e2 : c0 * k ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ k_at_least_three
  have eval_rename_sum_inr_eq_aeval_map : k ^ 2 ≤ c0 * k ^ 3 :=
    calc k ^ 2 ≤ c0 := transfer_prop_a
      _ = c0 * 1 := (mul_one c0).symm
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk)
  have bounded_rational_projection_from_linear_map : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have bounded_height_and_index_main_implication : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem implication_chain_one_witt_vector_weight_filtration : nonarchimedean_root_bounds := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f total_coeff_degree hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have h_comp_cond : ∀ l, sum_lo_sq_times n k τ l ≤ c0 := fun l => by
    rw [sum_lo_sq_times, Nat.ceil_le, hc0, count_bound_formula]
    push_cast
    have h := mul_le_mul_of_nonneg_left (hτ l).2
        (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2)
    linarith
  have e_mul_u_eq_zero : max_poly_weight (sum_lo_sq_times n k τ) (u j f) ≤ c0 * k := by
    unfold max_poly_weight
    refine Finset.sup_le fun a ha => ?_
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans total_coeff_degree
    calc Finsupp.weight (sum_lo_sq_times n k τ) a ≤ Finsupp.weight (fun _ => c0 * 1) a :=
          finsupp_weight_monotone_in_weight (fun l => by rw [mul_one]; exact h_comp_cond l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := weight_scaled_by_constant c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨h_degree_bound_10, degree_bound_ineq⟩ := degree_bound_arithmetic_witt_vector_weight_filtration hk hnk hg hc0 e_mul_u_eq_zero
  have hGE : g j f * max_poly_weight (sum_lo_sq_times n k τ) (u j f) ≤ degree_bound_coefficient_witt_vector_weight_filtration n k := by omega
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, h_theta, h_fourth_chosen⟩ := hPL ι φ n s k hn τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A
  have h_weight_membership : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (sum_lo_sq_times n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine weight_submodule_polynomial_decomposition.norm_monotonicity (ω' := fun _ => (c0 : ℝ))
        (fun l => by exact_mod_cast h_comp_cond l) le_rfl ?_
    refine mem_closed_sublevel_iff.2 fun a ha => ?_
    rw [weight_submodule_polynomial_decomposition.weight_constant_function]
    exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, h_bound_3⟩ := h_theta k ((c0 : ℝ) * k) hA h_weight_membership
  have hφ : def_witt_algebra_eval_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (def_witt_polynomial_power p n u g j f * A) =
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _)
               (rename (Sum.inl : ι → index_type_v1 ι φ s) (u j f))) ^ g j f *
        def_witt_algebra_eval_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ A := by
    rw [map_mul, show def_witt_polynomial_power p n u g j f =
        map_stab p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, h_fourth_chosen]
  have bdd_above_witness := mapped_integer_poly_in_filter (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have scaled_equiv_result := (hHL.weighted_set_equiv_scaled hn τ _ _).2 bdd_above_witness
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine weight_submodule_polynomial_decomposition.norm_monotonicity (fun _ => le_rfl) ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 scaled_equiv_result (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 h_degree_bound_10
    push_cast at h
    linarith
  have hA2 : def_witt_algebra_eval_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ A ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ)
                                                            ((degree_bound_coefficient_witt_vector_weight_filtration n k - g j f * max_poly_weight (sum_lo_sq_times n k τ) (u j f) : ℕ) : ℝ) := by
    refine weight_submodule_polynomial_decomposition.norm_monotonicity (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 h_degree_bound_10
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have h_submodule_le := (hHL.weighted_set_equiv_scaled hn τ _ _).1 hA2
  have uniform_avg_in_set : map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _)
      (rename (Sum.inl : ι → index_type_v1 ι φ s) (u j f))) ^ g j f ∈
      support_bounded_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (p ^ (n - 1) * (g j f * max_poly_weight (sum_lo_sq_times n k τ) (u j f))) := by
    have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 scaled_equiv_result (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.weighted_set_equiv_scaled hn τ _ _).1 h
  have hsplit := hHL.mul_witt_vector_weight_filtration hn τ uniform_avg_in_set h_submodule_le
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show def_witt_frobenius_twist_scaled p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k) =
      matrix_step_filtration_foundations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (p ^ (n - 1) * degree_bound_coefficient_witt_vector_weight_filtration n k) from rfl,
    hsplit, hHL.operator_power_identity hn τ scaled_equiv_result, hHL.operator_frobenius_commutation hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have log_height_division_bound : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.operator_preserves_degree_bound (k := k) hn τ
      (p ^ (n - 1) * (degree_bound_coefficient_witt_vector_weight_filtration n k - g j f * max_poly_weight (sum_lo_sq_times n k τ) (u j f))) h_bound_3
  rw [log_height_division_bound] at hH
  have h_r_bound_le_qy := hHL.operator_preserves_degree_bound (k := k) hn τ (p ^ (n - 1) * max_poly_weight (sum_lo_sq_times n k τ) (u j f))
    (bounded_degree_poly_in_filter (φ := φ) (s := s) hn p (u j f) total_coeff_degree)
  rw [log_height_division_bound, hHL.operator_frobenius_commutation hn τ p] at h_r_bound_le_qy
  have hX1 : ∀ l : index_type_v1 ι φ s, map_stab p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_v1 ι φ s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := fun l => by
    have h := algebra_map_homogeneous_degree_bound (p := p) (dep := fun _ : index_type_v1 ι φ s => n) (fun _ => hn)
        (isHomogeneous_X (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l)
    rw [Nat.cast_one] at h
    exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le h
  obtain ⟨h_bc_result, hbc_result⟩ := hBC ι κ φ n s k hn hk τ ρ u p (Sum.inr ((⟨j, hj⟩, f), 0))
  have h_preservation : generic_polynomial_assignment n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      hom (s := s) (φ := φ) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (u j f)) (u j f) - X (nonzero_label ⟨j, hj⟩ f 0) * X
          (nonzero_label ⟨j, hj⟩ f 1) := rfl
  rw [h_bc_result, h_preservation] at hbc_result
  simp only [map_sub, map_mul, map_X] at hbc_result
  have witt_power_eq_avg : witt_power_of_variable (s := s) p n g j f =
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (nonzero_label (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [witt_power_of_variable, variable_index_mapping, dif_pos hj, map_X]
  rw [witt_power_eq_avg]
  generalize map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (u j f)) (u j f))) = Y at h_r_bound_le_qy hbc_result ⊢
  generalize matrix_step_filtration_foundations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ
      (p ^ (n - 1) * (degree_bound_coefficient_witt_vector_weight_filtration n k - g j f * max_poly_weight (sum_lo_sq_times n k τ) (u j f)))
    (def_witt_algebra_eval_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (nonzero_label ⟨j, hj⟩ f 0)
  have he1 := hX1 (nonzero_label ⟨j, hj⟩ f 1)
  generalize map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (nonzero_label (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 hbc_result ⊢
  generalize map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (nonzero_label (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = bounded_function_finset at he1 hbc_result ⊢
  have hD0 : (0 : ℝ) ≤ k + max_poly_weight (sum_lo_sq_times n k τ) (u j f) + 2 := by positivity
  have h_finite_union_decomp := weight_submodule_polynomial_decomposition.norm_monotonicity (fun _ => le_rfl) (by linarith) h_r_bound_le_qy
      (γ' := k + max_poly_weight (sum_lo_sq_times n k τ) (u j f) + 2)
  have hxD := weight_submodule_polynomial_decomposition.norm_monotonicity (fun _ => le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (max_poly_weight (sum_lo_sq_times n k τ) (u j f))]) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hv1 he1)
    (γ' := k + max_poly_weight (sum_lo_sq_times n k τ) (u j f) + 2)
  have hQ : (∑ i ∈ Finset.range (g j f), Y ^ i * (bv * bounded_function_finset) ^ (g j f - 1 - i)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (g j f * (k + max_poly_weight (sum_lo_sq_times n k τ) (u j f) + 2)) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i + (g j f - 1 - i) ≤ g j f := by have := Finset.mem_range.1 hi; omega
    refine weight_submodule_polynomial_decomposition.norm_monotonicity (fun _ => le_rfl) ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_finite_union_decomp i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hxD _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hD0
  have h_geom_sum := geom_sum₂_mul Y (bv * bounded_function_finset) (g j f)
  have heq : Y ^ g j f * H = bv ^ g j f * (bounded_function_finset ^ g j f * H) +
      (Y - bv * bounded_function_finset) * ((∑ i ∈ Finset.range (g j f), Y ^ i * (bv * bounded_function_finset) ^ (g j f - 1 - i)) * H) := by
    linear_combination (-H) * h_geom_sum
  have hcs : ((degree_bound_coefficient_witt_vector_weight_filtration n k - g j f * max_poly_weight (sum_lo_sq_times n k τ) (u j f) : ℕ) : ℝ) =
      degree_bound_coefficient_witt_vector_weight_filtration n k - (g j f : ℝ) * max_poly_weight (sum_lo_sq_times n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 degree_bound_ineq
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have h_witt_in_filter : (0 : ℝ) ≤ (g j f : ℝ) * max_poly_weight (sum_lo_sq_times n k τ) (u j f) := by positivity
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hbc_result) ?_)
  · refine weight_submodule_polynomial_decomposition.norm_monotonicity (fun _ => le_rfl) ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 he1 _) hH)
    rw [hcs]
    linarith [Nat.cast_nonneg (α := ℝ) (g j f)]
  · refine weight_submodule_polynomial_decomposition.norm_monotonicity (fun _ => le_rfl) ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hH)
    rw [hcs]
    linarith

end bounded_height_framework.E.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem alternating_binomial_identity_witt_vector_weight_filtration (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i *
        ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem nilpotent_poly_times_one_plus_x_identity {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem witt_vector_pow_coeff_zero_witt_vector_weight_filtration {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem teichmuller_lift_inl_eq_constant (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    modified_weight_function_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) =
        teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inl l) := rfl

theorem witt_poly_at_twisted_zeta_equals_one_plus_frobenius (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    modified_weight_function_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n zero_label = 1 + witt_vector_indeterminate p K n := rfl

theorem witt_poly_agrees_on_inr_inr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    modified_weight_function_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem witt_poly_at_constant_bound_variable_is_one (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    specialized_aeval (ι := ι) (φ := φ) (s := s) K n hn (X (constant_degree_element n hn)) = 1 := by
  rw [specialized_aeval]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem witt_poly_at_other_variable_is_identity (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n))
    (boolean_component_weight : v ≠ constant_degree_element n hn) : specialized_aeval K n hn (X v) = X v := by
  rw [specialized_aeval]
  refine (aeval_X _ _).trans ?_
  exact if_neg boolean_component_weight

theorem witt_frobenius_zeroth_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [witt_vector_indeterminate]

theorem truncate_witt_product_eq_one (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (ceil_t_pow : ℕ) :
    WittVector.truncate n (def_witt_binomial_series (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ceil_t_pow) *
      WittVector.truncate n (1 + witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n) ^ ceil_t_pow = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (witt_vector_indeterminate (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (m + 1)) with card_def_2
  have hN : N ^ (m + 1) = 0 := by
    rw [card_def_2, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, witt_vector_pow_coeff_zero_witt_vector_weight_filtration _ (witt_frobenius_zeroth_coeff_zero p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ ceil_t_pow, WittVector.truncate (m + 1)
      (def_witt_binomial_series (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) ceil_t_pow) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((ceil_t_pow + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro ceil_t_pow
    simp only [def_witt_binomial_series, map_sum, map_mul, map_intCast, map_pow, card_def_2]
  rw [map_add, map_one, ← card_def_2]
  induction ceil_t_pow with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ ceil_t_pow ih =>
    rw [hB] at ih ⊢
    have step := nilpotent_poly_times_one_plus_x_identity N m hN
        (fun i => (-1 : ℤ) ^ i * ((ceil_t_pow + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((ceil_t_pow + i - 1).choose i : ℤ)) (by simp) (fun i => alternating_binomial_identity_witt_vector_weight_filtration ceil_t_pow i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ ceil_t_pow), ← mul_assoc, step, ih]

end

end bounded_height_framework.E.diophantine_approximation_main_5

end

end
