import Proofs.witt_vector_index_type
import Proofs.witt_vector_polynomial_factorization
import Proofs.witt_vector_frobenius_weight
import Proofs.graded_witt_vector_filtration
import Proofs.witt_vector_valuation
import Proofs.witt_vector_frobenius_2
import Proofs.homogenize_univariate_poly

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework (submodule_intersection_construction_height_bound_framework_4 submodule_span_product bound_q_s_l_m bound_r_s_l_m bound_s_l_m_alt bound_q_m bound_s_l_m global_bound_constant)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (witt_p_weight bound_div_16 twisted_gl_map)
open bounded_height_framework.height_bound_framework.polynomial_data_structure.valuation_set_submodule_bounds (norm_monotonicity valuation_set_contains_scalars submodule_valuation_monotone submodule_join_filtration
  mul_mem_span_mul_ball_add
  valuation_sum_pow_mul degree_bound_lower_estimate_valuation_set_submodule_bounds)

namespace valuation_ball_decomposition

section valuation_filter_properties
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem binomial_expansion_in_filtered_module {u v : computable_with_exp_bound K dep} {c : ℝ} (hu : u ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (boolean_component_weight : v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (g G : ℕ) :
    ∃ A B : computable_with_exp_bound K dep, (u + v) ^ (g + G) = u ^ g * A + v ^ G * B ∧ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (G * c) ∧
      B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (g * c) := by
  set n := g + G with hn
  refine ⟨∑ i ∈ (Finset.range (n + 1)).filter (fun i => g ≤ i),
      (n.choose i) • (u ^ (i - g) * v ^ (n - i)),
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬g ≤ i), (n.choose i) • (u ^ i * v ^ (n - i - G)),
        ?_, ?_, ?_⟩
  · rw [add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => g ≤ i)]
    simp only [Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.1 hi).2
      have e : u ^ i = u ^ g * u ^ (i - g) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, norm_inv_two_i_complex_le_one⟩ := Finset.mem_filter.1 hi
      have inv_le_one_2 := Finset.mem_range.1 hi1
      have e : v ^ (n - i) = v ^ G * v ^ (n - i - G) := by rw [← pow_add]; congr 1; omega
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (norm_monotonicity (le_of_eq ?_)
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hu (i - g)) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 boolean_component_weight (n - i))))
    have hi' := (Finset.mem_filter.1 hi).2
    have hi1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    rw [← add_mul, ← Nat.cast_add, show i - g + (n - i) = G by omega]
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (norm_monotonicity (le_of_eq ?_)
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hu i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 boolean_component_weight (n - i - G))))
    have hi' := (Finset.mem_filter.1 hi).2
    rw [← add_mul, ← Nat.cast_add, show i + (n - i - G) = g by omega]

theorem filtration_membership_transfer {N : Submodule K (computable_with_exp_bound K dep)} {a z b ρ φ ψ tree_lift_data E : computable_with_exp_bound K dep} {s : K}
    (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hz : z ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hb : b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hρ : ρ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hφ : φ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hψ : ψ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 Ψ)
    (h_bound_18 : tree_lift_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hzb : z * b + ρ * φ - algebraMap K (computable_with_exp_bound K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * tree_lift_data ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) :
    tree_lift_data ∈ (Submodule.span K {φ ^ G} ⊔ N) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (c + 2 * g + 2 * G + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (computable_with_exp_bound K dep) s with hxs
  have h_nonneg_product : (0 : ℝ) ≤ K' * G := by positivity
  have h_product_nonneg : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_min_spec : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hu : z * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := by
    have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 hz hb
    norm_num at this
    exact this
  have boolean_component_weight : ρ * φ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := by
    have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 hρ hφ
    norm_num at this
    exact this
  obtain ⟨A, B, hAB, hA, hB⟩ := binomial_expansion_in_filtered_module hu boolean_component_weight g G
  have wronskian_valuation_bounds_2 := geom_sum₂_mul x (z * b + ρ * φ) (g + G)
  have term_slmghy := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range (g + G), x ^ i * (z * b + ρ * φ) ^ (g + G - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ (g + G) * tree_lift_data = (z * b + ρ * φ - x) * -(S₁ * tree_lift_data) +
      -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * tree_lift_data) * (z ^ g * A)) + e *
          (a ^ (K' * G) * (z ^ g * A)) +
      (φ - a ^ K' * ψ) * -(S₂ * (d * (z ^ g * A))) + φ ^ G *
          (d * (z ^ g * A) + ρ ^ G * (B * tree_lift_data)) := by
    rw [pow_mul]
    linear_combination (-tree_lift_data) * wronskian_valuation_bounds_2 - (d * (z ^ g * A)) * term_slmghy + tree_lift_data * hAB
  have valuation_eq : tree_lift_data = (s ^ (g + G))⁻¹ • (x ^ (g + G) * tree_lift_data) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul,
        inv_mul_cancel₀ (pow_ne_zero _ hs), map_one,
      one_mul]
  have hx0 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := norm_monotonicity (by norm_num) (valuation_set_contains_scalars 1 s)
  have hw : z * b + ρ * φ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 2 := add_mem hu boolean_component_weight
  have h_z_in_analytic : z ^ g * A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (g + G * 2) := by simpa using mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hz g) hA
  have haK : a ^ (K' * G) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (K' * G) := by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have weight_submodule_mem : a ^ K' * ψ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (K' + Ψ + 1) := by
    have h1 : a ^ K' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 K' := by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 ha K'
    exact norm_monotonicity (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 hψ)
  have hφ' : φ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (K' + Ψ + 1) :=
      norm_monotonicity (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  have rho_le_iterate : ρ ^ G * (B * tree_lift_data) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (G * 1 + (g * 2 + c)) :=
      mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hρ G) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB h_bound_18)
  rw [valuation_eq, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine submodule_join_filtration _ _ (Submodule.mul_mem_mul hzb (norm_monotonicity ?_ (neg_mem (mul_mem_valuation_set_graded_ideal_witt_constructions_2
      (valuation_sum_pow_mul (by norm_num) hx0 hw (g + G)) h_bound_18))))
    push_cast
    linarith
  · exact submodule_join_filtration _ _ (neg_mem (submodule_valuation_monotone _ (by linarith) (mul_mem_span_mul_ball_add _ hx h_z_in_analytic)))
  · exact submodule_join_filtration _ _ (submodule_valuation_monotone _ (by linarith) (mul_mem_span_mul_ball_add _ he (mul_mem_valuation_set_graded_ideal_witt_constructions_2 haK h_z_in_analytic)))
  · refine submodule_join_filtration _ _ (Submodule.mul_mem_mul hφψ (norm_monotonicity ?_ (neg_mem (mul_mem_valuation_set_graded_ideal_witt_constructions_2
      (valuation_sum_pow_mul hC weight_submodule_mem hφ' G) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hd h_z_in_analytic)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (add_mem (norm_monotonicity (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hd h_z_in_analytic)) (norm_monotonicity (by linarith) rho_le_iterate))

end valuation_filter_properties

section valuation_exponent_bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem evaluation_commutes_with_polynomial_map (h : MvPolynomial (Fin 2) K) :
    ev K _ (base_pair p K r m) (map_stab p (const_fin_fun 2 (m + 1)) K h) =
      map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) := by
  have e : (ev K _ (base_pair p K r m)).comp (map_stab p (const_fin_fun 2 (m + 1)) K) =
      (map_stab p (ring_dim r m) K).comp (aeval
          ![(X move_type.index_zero_index_type_constructors_3 : MvPolynomial (move_type r) K), X move_type.index_one_index_type_constructors_3]) := by
    have hu : ∀ l : Fin 2, (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ :=
        fun l => by
      simp only [teichm_ller_lift, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, map_stab, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem mv_polynomial_coeff_bound (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (base_pair p K r m i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have boolean_component_weight : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (base_pair p K r m i).coeff j =
      X (⟨(![move_type.index_zero_index_type_constructors_3, move_type.index_one_index_type_constructors_3] i, j), boolean_component_weight⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) := by
    fin_cases i <;> simp [base_pair, teichm_ller_lift, hj] <;> rfl
  rw [e]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show degree_2 p 1 (Finsupp.single _ 1) ≤ _
  simp only [degree_2, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [monomial_weight, one_smul, ring_dim, pow_succ]
  field_simp
  rfl

theorem evaluation_preserves_filtration_valuation_ball_decomposition {γ : ℝ} {Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) :
    ev K _ (base_pair p K r m) Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 γ := by
  simpa using bounded_height_framework.height_bound_framework.polynomial_data_structure.evaluation_bound_product_theorem p K (ring_dim r m) m 1 2
      (base_pair p K r m) 1 γ Q zero_le_one
    (fun _ => zero_le_one) (fun i j hj => mv_polynomial_coeff_bound i hj) hQ

theorem zeta_in_unit_ball (y : move_type r) : variable_to_witt p K r m y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 1 := by
  have h := bounded_height_framework.height_bound_framework.polynomial_data_structure.conditional_polynomial_degree_bounds.total_degree_norm_bound (p := p) (dep := ring_dim r m)
    (fun _ => Nat.succ_pos m) (X y : MvPolynomial (move_type r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem specific_element_filtration_bound :
    map_stab p (ring_dim r m) K (jacobian_determinant_polynomial_witt_vector_decomposition K r) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1
             (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine bounded_height_framework.height_bound_framework.polynomial_data_structure.conditional_polynomial_degree_bounds.total_degree_norm_bound (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (move_type.index_var j) ^ (entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex r j - 1) :
      MvPolynomial (move_type r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp

end valuation_exponent_bounds

section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}

theorem map_decomposition_case_2 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    map_stab p (ring_dim r m) K (map (twisted_gl_map p K m) (construct_polynomials_from_witt_data p K r K' g₀ θ s₀ n₀ M 2)) =
      variable_to_witt p K r m move_type.zeta * variable_to_witt p K r m move_type.beta +
          variable_to_witt p K r m move_type.delta_index * variable_to_witt p K r m move_type.lead -
        algebraMap K _ (twisted_gl_map p K m s₀) := by
  simp [construct_polynomials_from_witt_data, constraint_system_algebraic_number_theory_minkowski, variable_to_witt]

theorem map_decomposition_case_3 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    map_stab p (ring_dim r m) K (map (twisted_gl_map p K m) (construct_polynomials_from_witt_data p K r K' g₀ θ s₀ n₀ M 3)) =
      variable_to_witt p K r m move_type.lead - variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ K' * map_stab p (ring_dim r m) K
          (jacobian_determinant_polynomial_witt_vector_decomposition K r) := by
  simp [construct_polynomials_from_witt_data, constraint_system_algebraic_number_theory_minkowski, variable_to_witt, jacobian_determinant_polynomial_witt_vector_decomposition]

end Relations

end valuation_ball_decomposition

open valuation_ball_decomposition in
theorem is_witt_vector_decomposition : valuation_ball_decomposition := by
  intro poly_eval_hypothesis h_extra_13 h_poly_eval_2 polynomial_evaluation_main_result q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h
      δ _ hδ hO
  classical
  set I := submodule_from_evaluated_polynomials p K r m k (construct_polynomials_from_witt_data p K r (bound_q_m q m) g₀ θ s₀ n₀ M)
  set idx_2 := bound_div_16 q r s l m κ
  set w := witt_p_weight p (const_fin_fun 2 (m + 1))
  have hcap := degree_bound_lower_estimate_valuation_set_submodule_bounds (s := s) (l := l) (m := m) (κ := κ) hq hr
  have h_idx_bound : (idx_2 : ℝ) + 2 * (bound_r_s_l_m r s l m : ℕ) + 2 * (bound_s_l_m_alt s l m : ℕ) +
      (bound_q_m q m : ℕ) * (bound_s_l_m_alt s l m : ℕ) +
      (bound_s_l_m_alt s l m : ℕ) * ((bound_q_m q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) ≤
          4 * idx_2 := by
    have h1 := (Nat.cast_le (α := ℝ)).2 hcap
    have h2 : (bound_s_l_m_alt s l m : ℝ) ≤ (bound_s_l_m_alt s l m : ℕ) *
        ((bound_q_m q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) (bound_q_m q m),
              Nat.cast_nonneg (α := ℝ) ((r ^ 2 + 1) * r ^ 2)])
    push_cast at h1 h2 ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) κ, Nat.cast_nonneg (α := ℝ) (bound_r_s_l_m r s l m),
      Nat.cast_nonneg (α := ℝ) (bound_q_m q m * bound_s_l_m_alt s l m)]
  have from_membership : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold global_bound_constant bound_q_m
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : variable_to_witt p K r m move_type.zeta * variable_to_witt p K r m move_type.beta +
      variable_to_witt p K r m move_type.delta_index * variable_to_witt p K r m move_type.lead - algebraMap K _
          (twisted_gl_map p K m s₀) ∈ I := by
    rw [← map_decomposition_case_2 (bound_q_m q m) g₀ θ s₀ n₀ M]
    exact polynomial_evaluation_main_result p K r m k _ 2 from_membership
  have hφψ : variable_to_witt p K r m move_type.lead -
      variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_m q m * map_stab p (ring_dim r m) K (jacobian_determinant_polynomial_witt_vector_decomposition K r) ∈ I := by
    rw [← map_decomposition_case_3 (bound_q_m q m) g₀ θ s₀ n₀ M]
    exact polynomial_evaluation_main_result p K r m k _ 3 from_membership
  have hs : twisted_gl_map p K m s₀ ≠ 0 := (hs₀.map (twisted_gl_map p K m)).ne_zero
  have hRoot := coefficient_bound_propagation_main witt_vector_factorization_result trunc_ge
  have h_last_component_2 := main_theorem_implies_result trivial_witt_vector_decomposition
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ P' : computable_with_exp_bound K (const_fin_fun 2 (m + 1)),
      P' ∈ submodule_intersection_construction_height_bound_framework_4 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ tree_lift_data : computable_with_exp_bound K (ring_dim r m),
        variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * ev K _ (base_pair p K r m) P' -
            variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * tree_lift_data ∈ I * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1
                (idx_2 : ℝ) ∧
          tree_lift_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * idx_2 : ℝ) ∧
          (∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
            tree_lift_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ
              ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ
                  move_type.beta)) ∧
          tree_lift_data ∈ (Submodule.span K {variable_to_witt p K r m move_type.lead ^ bound_s_l_m_alt s l m} ⊔ I) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (4 * idx_2 : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨tree_lift_data, hx, h_bound_18, hτ⟩ := h_extra_13 bounded_height_framework.height_bound_framework.polynomial_data_structure.graded_inverse_approximation_existence_instance
        bounded_height_framework.height_bound_framework.polynomial_data_structure.valuation_ring_properties_theorem hRoot h_last_component_2
      bounded_height_framework.height_bound_framework.polynomial_data_structure.main_result_weighted_homogeneous_ideal_bound_2 witt_weight_descent_property bounded_height_framework.height_bound_framework.homogeneous_polynomial_decomposition_height_bound_framework_4 q s l m κ r k
          hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := h_poly_eval_2 bounded_height_framework.height_bound_framework.polynomial_data_structure.graded_inverse_approximation_existence_instance bounded_height_framework.height_bound_framework.polynomial_data_structure.valuation_ring_properties_theorem hRoot h_last_component_2
        coprime_factorization_descent_witt_vector_decomposition
      bounded_height_framework.height_bound_framework.homogeneous_polynomial_decomposition_height_bound_framework_4 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM
          P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ idx_2 := Nat.cast_nonneg _
    refine ⟨tree_lift_data, hx, norm_monotonicity (by linarith) h_bound_18, hτ, ?_⟩
    exact submodule_valuation_monotone _ (by linarith) (filtration_membership_transfer (K' := bound_q_m q m)
        (G := bound_s_l_m_alt s l m)
      (g := bound_r_s_l_m r s l m) hs (Nat.cast_nonneg _) (zeta_in_unit_ball _) (zeta_in_unit_ball _) (zeta_in_unit_ball _)
          (zeta_in_unit_ball _)
      (zeta_in_unit_ball _) specific_element_filtration_bound h_bound_18 hzb hφψ hx hE)
  obtain ⟨n, f, shift_preserves_span_pair, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA shift_span_pair_third using fun i => (shift_preserves_span_pair i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have h_weighted_homog_sum : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra h_contradiction
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => h_contradiction ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose tree_lift_data h_bound_18 using fun x : Fin n × S => valuation_bound_estimate_discriminant_solution_decomposition _ (poly_eval_hypothesis _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → computable_with_exp_bound K (ring_dim r m) :=
      fun x => f x.1 • ev K _ (base_pair p K r m) (A x.1) with def_a_prime
  have hA' : ∀ x, A' x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (evaluation_preserves_filtration_valuation_ball_decomposition (norm_monotonicity (Nat.cast_le.2 hδ) (hA x.1)))
  have scaled_eval_bound : variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
      map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) =
      ∑ x : Fin n × S, variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
        ev K _ (base_pair p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← evaluation_commutes_with_polynomial_map, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, shift_span_pair_third i, map_mul]
    conv_lhs => rw [← h_weighted_homog_sum i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [def_a_prime, Algebra.smul_def]
    ring
  have hdiff : variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
      map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) -
      ∑ x : Fin n × S, variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * tree_lift_data x * A' x ∈
        I * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * idx_2 : ℝ) := by
    rw [scaled_eval_bound, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact submodule_valuation_monotone _ (by linarith) (mul_mem_span_mul_ball_add _ (h_bound_18 x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => tree_lift_data (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (h_bound_18 (e j)).2.1, (h_bound_18 (e j)).2.2.1, (h_bound_18 (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * tree_lift_data x * A' x)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
