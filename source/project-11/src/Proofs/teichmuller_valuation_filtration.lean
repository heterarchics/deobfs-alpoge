import Proofs.witt_vector_conjecture
import Proofs.graded_ideal_witt_constructions
import Proofs.witt_vector_evaluation_3
import Proofs.witt_vector_valuation_rename
import Auxiliary.witt_teichmuller_twist

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section valuation_linear_combination_transcendence
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem teichmuller_map_preserves_filtration_single {ι : Type} {dep : ι → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (WittVector.map (C : K →+* computable_with_exp_bound K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem ghost_component_generator_in_filtration_one (m : ℕ) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (teichm_ller_lift p (fun _ : ι => m + 1) K l) :=
  (graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).approx_eq_gamma (by simp)

private theorem polynomial_filtration_bound {m : ℕ} {P : computable_with_exp_bound K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 γ := by
  have h := witt_filtration_valuation_bound.mem_weighted_set_from_filtration (p := p) (fun _ => le_rfl) hP
  simp only [witt_filtration_valuation_bound.weight_univ_eq_one] at h
  exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hx

private theorem membership_in_valuation_set {m l : ℕ} {P : computable_with_exp_bound K fun _ : ι => m + 1}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :
    P ∈ (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F (1 * (p : ℤ) ^ l) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine valuation_weight_filtration.weight_filtration_mem_iff.2 fun a ha => ?_
  rw [valuation_weight_filtration.weight_as_integer_sum, one_mul]
  have h1 := weight_finsupp_identity (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [witt_filtration_valuation_bound.weight_univ_eq_one] at h1
  have h2 : field_extension_degree p 1 a ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) := mem_closed_sublevel_iff.1 hP a ha
  have h4 : (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a : ℝ) * p ≤ (p : ℝ) ^ l * p := by
    rw [h1, ← pow_succ]
    calc field_extension_degree p 1 a * (p : ℝ) ^ (m + 1) ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) * (p :
          ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ (l + 1) := div_mul_cancel₀ _ (by positivity)
  have h3 : (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a : ℝ) ≤ (p : ℝ) ^ l :=
      le_of_mul_le_mul_right h4 hp
  exact_mod_cast h3

private theorem evaluation_preserves_norm_bound {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : witt_vector_family p ι (computable_with_exp_bound K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : computable_with_exp_bound K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (graded_ideal_generator p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ witt_filtration_valuation_bound.elementary_sym_monotone (fun c' => witt_filtration_valuation_bound.constants_in_filtration_zero_witt_filtration_valuation_bound c')
      (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (c : ℤ) * (weight_exponent_function p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (weight_exponent_function p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [weight_exponent_function]
      rw [hw]
      exact h
    · have h1 := weight_finsupp_identity (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
          (fun _ => le_rfl) Finset.univ a
      simp only [witt_filtration_valuation_bound.weight_univ_eq_one] at h1
      have h2 : field_extension_degree p 1 a ≤ γ := mem_closed_sublevel_iff.1 hQ a ha
      have h3 : (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have reduction_coordinate_height_dichotomy : Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
          (c : ℤ) * (weight_exponent_function p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [reduction_coordinate_height_dichotomy]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine polynomial_filtration_bound hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤
        c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring

private theorem monomial_valuation_membership {κ : Type} {dep : κ → ℕ} (b : grid_index_type dep) (x : K) :
    monomial b x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (field_extension_degree p 1 b) :=
  mem_closed_sublevel_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

omit [Fintype ι] [DecidableEq ι] in
private theorem product_in_weight_sum {m : ℕ} {κ : Type} (s : Finset κ) (f : κ → computable_with_exp_bound K fun _ : ι => m + 1)
    (e : κ → ℕ)
    (g : κ → ℝ) (hf : ∀ k ∈ s, f k ^ e k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (g k)) :
    ∏ k ∈ s, f k ^ e k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_closed_sublevel_iff.2 fun a ha => ?_
    have ha' : a ∈ (monomial (0 : grid_index_type fun _ : ι => m + 1) (1 : K)).support := ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
    exact le_of_eq (map_zero _)
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hf k (Finset.mem_insert_self k s))
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
end valuation_linear_combination_transcendence

section reduction_problem_data
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

private def wit_witt_vector_index (m : ℕ) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_zero_pow_in_witt_set (m : ℕ) (l : ι) (e : ℕ) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 ^ e ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 ((e : ℝ) * p / (p : ℝ) ^ (m + 1)) := by
  rw [show (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 =
      X (wit_witt_vector_index m l) by simp [teichm_ller_lift, wit_witt_vector_index], X_pow_eq_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), field_extension_degree, Finsupp.weight_single, nsmul_eq_mul]
  exact le_of_eq
      (by simp only [monomial_weight, wit_witt_vector_index, Pi.one_apply, one_mul, zero_add, pow_one, mul_div_assoc])

private theorem ghost_component_valuation_bound (r m : ℕ) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (m : ℤ) m
      (binomial_expansion_teichmuller p r m (teichm_ller_lift p (fun _ : ι => m + 1) K l)) := by
  have hU := ghost_component_generator_in_filtration_one (p := p) (K := K) m l
  have ht : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (WittVector.teichmuller p ((teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0)) :=
    valuation_weight_filtration.coeff_in_filter_scaled.witt_vector_predicate_teichmuller (by simpa using hU 0 (Nat.zero_le m))
  have hs : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (teichm_ller_lift p (fun _ : ι => m + 1) K l - WittVector.teichmuller p
          ((teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hU.add ht.tag_negate
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hC : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 0 m
      ((r.choose i : ℕ) : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)) := by
    rw [← map_natCast (WittVector.map (C : K →+* computable_with_exp_bound K fun _ : ι => m + 1))]
    exact teichmuller_map_preserves_filtration_single _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) m _
  exact ((hC.mul (ht.pow (m - i))).mul (hs.pow i)).approx_eq_gamma (by rw [Nat.cast_sub hi']; ring)

private theorem coeff_r_th_power_decomposition [CharP K p] (hS : teichmuller_coeff_decomposition) {m r : ℕ} (h_m_le_n : m ≤ r) (l : ι)
    (W : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)) {j : ℕ} (hj : j ≤ m) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l ^ r * W).coeff j =
      (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 ^ ((r - m) * p ^ j) *
        (binomial_expansion_teichmuller p r m (teichm_ller_lift p (fun _ : ι => m + 1) K l) * W).coeff j := by
  have h := hS p (computable_with_exp_bound K fun _ : ι => m + 1) r m h_m_le_n (teichm_ller_lift p (fun _ : ι => m + 1) K l)
  have ht := valuation_weight_filtration.witt_truncate_eq_iff.2 h
  have ht' : WittVector.truncate (m + 1) (teichm_ller_lift p (fun _ : ι => m + 1) K l ^ r * W) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 ^ (r - m)) *
        (binomial_expansion_teichmuller p r m (teichm_ller_lift p (fun _ : ι => m + 1) K l) * W)) := by
    rw [map_pow (WittVector.teichmuller p), ← mul_assoc, map_mul, map_mul, ht]
  rw [valuation_weight_filtration.witt_truncate_eq_iff.1 ht' j hj, valuation_weight_filtration.teichmuller_times_witt_coeff, ← pow_mul]

private theorem eval_monomial_power_product_formula [CharP K p] (hS : teichmuller_coeff_decomposition) {N m r : ℕ} (h_m_le_n : m ≤ r)
    (u : Fin N → ι)
    (W : witt_vector_family p (Fin N) (computable_with_exp_bound K fun _ : ι => m + 1)) (a : grid_index_type fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) (fun k => teichm_ller_lift p (fun _ : ι => m + 1) K (u k) ^ r * W k)
        (monomial a 1) =
      (∏ k, (teichm_ller_lift p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * level_weight p a k)) *
        ev K (fun _ : Fin N => m + 1)
          (fun k => binomial_expansion_teichmuller p r m (teichm_ller_lift p (fun _ : ι => m + 1) K (u k)) * W k)
              (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, C_1, map_one, map_one, mul_one]
    refine (Finset.prod_eq_one fun k _ => ?_).symm
    rw [show level_weight p (0 : grid_index_type fun _ : Fin N => m + 1) k = 0 from map_zero _, mul_zero, pow_zero]
  | add a b ha hb =>
    have hm : (monomial (a + b) (1 : K) : computable_with_exp_bound K fun _ : Fin N => m + 1) =
        monomial a 1 * monomial b 1 := by
      rw [monomial_mul, one_mul]
    have h_const_apply : ∀ k, level_weight p (a + b) k = level_weight p a k + level_weight p b k := fun k => map_add _ _ _
    have H_product_rule : ∏ k, (teichm_ller_lift p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * level_weight p (a + b) k) =
        (∏ k, (teichm_ller_lift p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * level_weight p a k)) *
          ∏ k, (teichm_ller_lift p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * level_weight p b k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [h_const_apply k, mul_add, pow_add]
    rw [hm, map_mul, map_mul, ha, hb, H_product_rule]
    ring
  | single v e =>
    have h_const_apply : ∀ k, level_weight p (Finsupp.single v e) k = if v.1.1 = k then e * p ^ v.1.2 else 0 :=
        fun k => by
      rw [level_weight, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
    rw [← X_pow_eq_monomial, map_pow, map_pow, ev_witt_X_is_coeff, ev_witt_X_is_coeff]
    try beta_reduce
    rw [coeff_r_th_power_decomposition p hS h_m_le_n (u v.1.1) (W v.1.1) (Nat.le_of_lt_succ v.2),
      Finset.prod_eq_single v.1.1 (fun k _ hk => by
          rw [h_const_apply, if_neg (Ne.symm hk), mul_zero, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), h_const_apply, if_pos rfl, mul_pow, ← pow_mul,
      mul_assoc, mul_comm (p ^ v.1.2) e]

private theorem support_exponent_lower_bound {N m c : ℕ} {Q : computable_with_exp_bound K fun _ : Fin N => m + 1} (k : Fin N)
    (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K (indicator_function_graded_ideal_witt_constructions {k}) c) {a : grid_index_type fun _ : Fin N => m + 1}
    (ha : a ∈ Q.support) :
    p ^ m * c ≤ level_weight p a k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h := mem_closed_superlevel_iff.1 hQ a ha
  rw [weight_one_eval_formula, Finset.sum_eq_single k (fun l _ hl => by simp [indicator_function_graded_ideal_witt_constructions, hl])
    (fun h => absurd (Finset.mem_univ k) h)] at h
  simp only [indicator_function_graded_ideal_witt_constructions, Finset.mem_singleton_self, ↓reduceIte, one_mul] at h
  have h2 : (c : ℝ) * (p : ℝ) ^ (m + 1) ≤ level_weight p a k * p := (le_div_iff₀ (by positivity)).1 h
  have h3 : (c : ℝ) * (p : ℝ) ^ m ≤ level_weight p a k :=
    le_of_mul_le_mul_right (by rw [mul_assoc, ← pow_succ]; exact h2) hp
  have h4 : ((p ^ m * c : ℕ) : ℝ) ≤ level_weight p a k := by push_cast; linarith
  exact_mod_cast h4
end reduction_problem_data

theorem main_theorem_statement_witt_vector_filtration_2 : teichmuller_decomposition_implies_evaluation_factorization := by
  unfold teichmuller_decomposition_implies_evaluation_factorization evaluation_factorization_conjecture
  intro hS p _ K _ _ ι _ _ N m r c u W Q γ h_m_le_n hW h_one_minus_eps one_minus_eps_commutes_with_ad
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h_deg : ∀ k, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
      ((m + 1 : ℕ) : ℤ) m
      (binomial_expansion_teichmuller p r m (teichm_ller_lift p (fun _ : ι => m + 1) K (u k)) * W k) := fun k =>
    ((ghost_component_valuation_bound p r m (u k)).mul (fun l hl =>
        membership_in_valuation_set (hW k l (Nat.lt_succ_of_le hl)))).approx_eq_gamma
      (by push_cast; ring)
  refine ⟨∑ a ∈ Q.support, Q.coeff a • ((∏ k, (teichm_ller_lift p (fun _ : ι => m + 1) K (u k)).coeff 0 ^
      ((r - m) * (level_weight p a k - p ^ m * c))) * ev K (fun _ : Fin N => m + 1)
        (fun k => binomial_expansion_teichmuller p r m (teichm_ller_lift p (fun _ : ι => m + 1) K (u k)) * W k)
            (monomial a 1)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    have total_coeff_degree : field_extension_degree p 1 a ≤ γ := mem_closed_sublevel_iff.1 h_one_minus_eps a ha
    have moller_character_formula : 0 ≤ field_extension_degree p 1 a := finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) a
    have hmem := mul_mem_valuation_set_graded_ideal_witt_constructions_2
      (product_in_weight_sum Finset.univ (fun k => (teichm_ller_lift p (fun _ : ι => m + 1) K (u k)).coeff 0)
        (fun k => (r - m) * (level_weight p a k - p ^ m * c))
        (fun k => (((r - m) * (level_weight p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))
        (fun k _ => coeff_zero_pow_in_witt_set p m (u k) _))
      (evaluation_preserves_norm_bound _ (m + 1) h_deg (monomial_valuation_membership (p := p) a (1 : K)))
    have hsum : ∑ k, (((r - m) * (level_weight p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1) ≤
        ((r - m : ℕ) : ℝ) * field_extension_degree p 1 a := by
      rw [weight_one_eval_formula]
      simp only [Pi.one_apply, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (((r - m) * (level_weight p a k - p ^ m * c) : ℕ) : ℝ) ≤ ((r - m : ℕ) : ℝ) * level_weight p a k := by
        exact_mod_cast Nat.mul_le_mul_left (r - m) (Nat.sub_le _ _)
      calc (((r - m) * (level_weight p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)
          ≤ ((r - m : ℕ) : ℝ) * level_weight p a k * p / (p : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp.le) (by positivity)
        _ = ((r - m : ℕ) : ℝ) * ((level_weight p a k : ℝ) * p / (p : ℝ) ^ (m + 1)) := by ring
    have hr : ((r - m : ℕ) : ℝ) = r - m := Nat.cast_sub h_m_le_n
    have h5 : ((r : ℝ) + 1) * field_extension_degree p 1 a ≤ ((r : ℝ) + 1) * γ :=
        mul_le_mul_of_nonneg_left total_coeff_degree (by positivity)
    refine mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 hmem b hb).trans ?_
    rw [hr] at hsum
    have hm1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hm1]
    nlinarith [hsum, h5, moller_character_formula]
  · have hmono : ∀ a : grid_index_type fun _ : Fin N => m + 1,
        (monomial a (Q.coeff a) : computable_with_exp_bound K fun _ : Fin N => m + 1) =
        Q.coeff a • monomial a 1 := fun a => by rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmono, map_smul, mul_smul_comm, eval_monomial_power_product_formula p hS h_m_le_n u W a, ← mul_assoc,
        ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show map_stab p (fun _ : ι => m + 1) K (X (u k)) =
        (teichm_ller_lift p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ p ^ m from by
      rw [map_stab, aeval_X, Nat.add_sub_cancel], ← pow_mul, ← pow_add]
    congr 1
    have hle := Nat.mul_le_mul_left (r - m) (support_exponent_lower_bound p k (one_minus_eps_commutes_with_ad k) ha)
    rw [mul_tsub, show p ^ m * ((r - m) * c) = (r - m) * (p ^ m * c) by ring, Nat.add_sub_of_le hle]

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
