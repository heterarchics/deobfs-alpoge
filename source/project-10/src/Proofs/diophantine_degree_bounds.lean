module
public import Proofs.witt_vector_degree_bounds
public import Proofs.poly_divisibility_bounds
public import Proofs.polytope_eval_rename
public import Proofs.poly_eval_integrality
public import Proofs.witt_vector_weight_bounds_2
public import Proofs.finsupp_weight_evaluation
public import Proofs.witt_vector_coefficients
public import Proofs.monomial_generator_weight
public import Proofs.witt_vector_filtration_ideal
public import Proofs.witt_vector_polynomials_2
public import Proofs.filtered_submodule_witt
public import Proofs.inertia_ramification_index
public import Proofs.valuation_bounds
public import Proofs.witt_valuation_properties
public import Proofs.integer_approx_witt_coefficient
public import Proofs.integer_prime_factors
public import Proofs.prime_log_sum_bounds
public import Proofs.exp_height_bounds
public import Proofs.valuation_ratio_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_model_framework.diophantine_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.subalgebra_extension_existence bounded_height_framework.height_bound_implications.subalgebra_extension_existence.sieve_polytope_evaluation

theorem key_inequality_estimate {J X j_2 : ℝ} {k k' l D₀ c s C₁ W A dg : ℕ} (hk : 0 < k)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (hk' : 1 ≤ k') (j_squared_eq_neg_one : 0 ≤ J)
    (h_det_norm_lower_bound : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * j_2 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (j_2 + (dg : ℝ) ^ 2) := by
  have power_param := key_inequality_for_sieve_bound J X j_2 k k' _ D₀ c s C₁ W A dg hk rfl hk' j_squared_eq_neg_one h_det_norm_lower_bound hE hX
  have more := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hl)
    ((div_nonneg j_squared_eq_neg_one (Nat.cast_nonneg k)).trans hX)
  linarith

theorem auxiliary_diophantine_main (intro_hypothesis_3 : flat_index_bound_existence) (hM : prime_factorization_bound_property) {γ Φ B : Type} [Fintype B] {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B)
    {k c D₀ C₁ l W dg C A k' κ m J₀ J₁ : ℕ} (hs : 0 < s) (hk : 0 < k) (h_w_nonneg : 0 < W)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (main_theorem_assembly_3 : k ≤ dg) (hA : W + C * (4 * W + 1) ≤ A)
    (hk' : k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W ≤ k') (hJ₁ : J₀ + (D₀ + W + A * dg ^ 2 + A + 1) ≤ J₁)
    (h_intro_54 : ∀ (J : ℝ) (cp : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), 1 ≤ J →
      (∀ g, negation_vector (cp g) ≤ J) → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → mv_eval_with_integer_and_ring_vars cp t 𝓜.dl ≠ 0 →
      eval_mod_p cp (fun i => (t i : L)) ϑ 𝓜.W = 0 →
      ∃ v : ℤ, v ≠ 0 ∧ negation_vector v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val cp t ϑ a) ∧
        ∀ τ : L →+* ℂ, ‖τ (𝓜.val cp t ϑ a)‖ ≤ Real.exp (C₁ * J))
    (𝒜 : index_tuple B s A → auxiliary_data_type γ Φ B s A) (h_inf_eq : ∀ proper_subgroup_existence, (𝒜 proper_subgroup_existence).inf = proper_subgroup_existence)
    (h𝒜 : ∀ proper_subgroup_existence, auxiliary_data_valid 𝓜 l c W D₀ (𝒜 proper_subgroup_existence))
    (h_intro_3 : ∀ proper_subgroup_existence cp, 𝓜.representable cp → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => 2 ^ l + 1)
        (R : index_tuple B s A → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (4 * W : ℕ) ∧ ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (D₀ + 4 * W : ℕ) ∧
          R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) (4 * W : ℕ) ∧ (𝒜 proper_subgroup_existence).monic_homogeneous_degree_condition cp p (2 ^ l + 1) f Q₀ (R f))
    (hbound_2 : ∀ proper_subgroup_existence, number_field_auxiliary_condition (𝒜 proper_subgroup_existence) dg (2 ^ l + 1) C (4 * W) k' κ m J₀ J₀) : minimal_polynomial_auxiliary_condition 𝓜 k κ m J₁ J₁ := by
  intro J cp t E left_kernel_of_one_minus_eps hQ h_c_param ht hdl hsep hE h_adjoin_le_q L _ _ _ ϑ w β τ βi hcard h_extra_9 h_extra_40 eval_nonzero_2 hw cl_plus_aj_bound
  have ring_equiv_mul_div_identity : ∀ x : ℤ, 0 ≤ negation_vector x := fun x => Real.log_nonneg (le_max_left _ _)
  have h_det_norm_lower_bound : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J :=
    le_trans (by exact_mod_cast (show D₀ + W + A * dg ^ 2 ≤ J₁ by omega)) left_kernel_of_one_minus_eps
  have h_q_plus_one_bound : (1 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show 1 ≤ J₁ by omega)
  have h_aeval_eq_3 : (A : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show A ≤ J₁ by omega)
  have hJ₀ : (J₀ : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show J₀ ≤ J₁ by omega)
  have hJ1 : (1 : ℝ) ≤ J := h_q_plus_one_bound.trans left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := zero_le_one.trans hJ1
  have negation_vector_bound_2 : ∀ g, negation_vector (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right h_q_plus_one_bound (ring_equiv_mul_div_identity (cp g))) (hQ g)
  have h_le_sup_left : (A : ℝ) * negation_vector E ≤ J := (mul_le_mul_of_nonneg_right h_aeval_eq_3 (ring_equiv_mul_div_identity E)).trans h_adjoin_le_q
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have mul_le_mul_right_6 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have k_prime_lower_bound : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have mv_eval_nonzero : mv_eval_with_integer_and_ring_vars cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [mv_polynomial_eval_commute_cast]
    exact_mod_cast hdl
  obtain ⟨-, hinv, bounded_integral_power_and_root, -, -⟩ := h_c_param L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr mv_eval_nonzero) eval_nonzero_2 (fun f => by rw [auxiliary_structure_system_frame.val]; field_simp)
  have h_val_ne_zero : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, cons_le_sum_pairs, h_vec_mul_zero, h_gen_integral⟩ := h_intro_54 J cp t L ϑ hJ1 negation_vector_bound_2 ht hdl eval_nonzero_2
  obtain ⟨a, Ps, cls, proper_subgroup_existence, ha, hPs, aeval_gen_zero, hfi, hineq⟩ := intro_hypothesis_3 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.lattice_elem_from_scalars w β τ βi v E ((C₁ : ℝ) * J) hs h_w_nonneg hA cons_le_sum_pairs hE h_vec_mul_zero
    (fun y => ⟨(hinv y).1, (h_gen_integral y).1, (h_gen_integral y).2 τ⟩) hw
  beta_reduce at aeval_gen_zero hfi hineq
  obtain ⟨h_basis_ext, h_t_prop, hnone, hsome, -⟩ := h𝒜 proper_subgroup_existence
  have h_intro_var_25 := fun f => sieve_factorization_and_divisibility (h𝒜 proper_subgroup_existence) cp t a ϑ mv_eval_nonzero (fun n => (ha n).1) f
  have hif : ∀ f : index_tuple B s A, (if (𝒜 proper_subgroup_existence).holds_scheme_height_bounds f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 proper_subgroup_existence).holds_scheme_height_bounds f
    · simp [(h_basis_ext f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(h_basis_ext f).mpr h0] at hb
      simp [this]
  refine hbound_2 proper_subgroup_existence J cp (Sum.elim t a) 1 ?_ ?_ (sieve_transfer_property (h𝒜 proper_subgroup_existence) h_c_param) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans main_theorem_assembly_3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hJ₀.trans left_kernel_of_one_minus_eps
  · exact fun g => (mul_le_mul_of_nonneg_right hJ₀ (ring_equiv_mul_div_identity _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' j_squared_eq_neg_one)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right k_prime_lower_bound j_squared_eq_neg_one
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h𝒜 proper_subgroup_existence
    obtain ⟨hD, -⟩ := homogeneous_form_eval_diophantine_approximation_main_2 cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, map_rename_eval_commute]
      exact hsep _
  · exact (le_of_eq (by simp [negation_vector] : negation_vector 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) j_squared_eq_neg_one)
  · rw [h_t_prop, map_rename_eval_commute]
    exact h_extra_9
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, map_rename_eval_commute]
      exact h_extra_40 _
  · rw [h_t_prop, sieve_polytope_evaluation.poly_eval_rename_inl]
    exact eval_nonzero_2
  · intro f
    rw [(h_intro_var_25 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (h_val_ne_zero _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (h_gen_integral (𝓜.fr 𝓜.root i)).1
      rw [bounded_integral_power_and_root i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact padic_val_nonneg_from_integer_relation cons_le_sum_pairs (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (sum_log_primes_dividing_v_bound hM cons_le_sum_pairs hPs).trans (h_vec_mul_zero.trans (mul_le_mul_of_nonneg_right mul_le_mul_right_6 j_squared_eq_neg_one))
  · intro q hq
    obtain ⟨hβ, evaluate_at_infty, h_move_eq_2⟩ := aeval_gen_zero q hq
    have hyz := (h_intro_var_25 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) evaluate_at_infty
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, h_k_exists⟩ := h_move_eq_2 ((h_basis_ext (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(h_intro_var_25 (cls q)).2.2.1, map_zero]
    · rw [(h_intro_var_25 (cls q)).2.2.2 j, hβ, mv_polynomial_eval_commute_cast, map_mul, map_ratCast, (hw q).2 h_k_exists j g hg]
  · rw [h_inf_eq proper_subgroup_existence]
    intro i
    have hn := ((h_intro_var_25 proper_subgroup_existence).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact j_squared_eq_neg_one
  · rw [h_inf_eq proper_subgroup_existence]
    intro i
    have hn := ((h_intro_var_25 proper_subgroup_existence).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact j_squared_eq_neg_one
  · rw [h_inf_eq proper_subgroup_existence]
    simp only [fun f => (h_intro_var_25 f).2.1, hif]
    refine le_trans ?_ hineq
    exact key_inequality_estimate hk hl (by omega) j_squared_eq_neg_one h_det_norm_lower_bound h_le_sup_left cl_plus_aj_bound
  · intro p _ hp _
    obtain ⟨Q₀, R, h_log_height_nonneg, h_aeval_bound, hR⟩ := h_intro_3 proper_subgroup_existence cp h_c_param p (by omega) (by omega)
    refine ⟨Q₀, R, h_log_height_nonneg, membership_monotone_in_upper_bound h_aeval_bound (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨membership_monotone_in_upper_bound (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

def bit_length_double_factorial_bound (b : ℕ) : ℕ := bit_length_bound b (degree_bound_formula_diophantine_degree_bounds_3 b) b b

def def_diophantine_degree_bounds_2 (b : ℕ) : ℕ := 27 * degree_bound_formula_diophantine_degree_bounds_3 b * b ^ 2 * (4 * bit_length_double_factorial_bound b)

def def_diophantine_degree_bounds_3 (b : ℕ) : ℕ := b * ((2 * def_diophantine_degree_bounds_2 b + 4 * bit_length_double_factorial_bound b + b + 3) * auxiliary_polynomial_b b + 3)

def def_diophantine_degree_bounds_4 (b : ℕ) : ℕ := 2 ^ def_diophantine_degree_bounds_3 b * b * (def_diophantine_degree_bounds_3 b + 4 * bit_length_double_factorial_bound b) + 4 * bit_length_double_factorial_bound b

def def_diophantine_degree_bounds_5 (ev_join_meet_defect : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  def_diophantine_degree_bounds_4 b + ev_join_meet_defect b (2 ^ def_diophantine_degree_bounds_3 b + 1) * (4 * def_diophantine_degree_bounds_4 b + 1)

def error_term_def (ev_join_meet_defect : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + 2 * auxiliary_polynomial_b b + 1 + 2 * 2 ^ def_diophantine_degree_bounds_3 b + def_diophantine_degree_bounds_5 ev_join_meet_defect b + def_diophantine_degree_bounds_2 b + 4 * def_diophantine_degree_bounds_4 b

def def_diophantine_degree_bounds_7 (ev_join_meet_defect : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := b * (3 * (2 * def_diophantine_degree_bounds_5 ev_join_meet_defect b + 1) ^ b)

end bounded_height_framework.height_bound_implications.bounded_model_framework.diophantine_degree_bounds

namespace bounded_height_framework.height_bound_implications.bounded_model_framework
open entropy_decomposition_determinant bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.subalgebra_extension_existence diophantine_degree_bounds

def ghost_bound_expression (ev_join_meet_defect : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  degree_bound_formula_diophantine_degree_bounds_2 b (def_diophantine_degree_bounds_7 ev_join_meet_defect b) (def_diophantine_degree_bounds_3 b) (def_diophantine_degree_bounds_5 ev_join_meet_defect b + def_diophantine_degree_bounds_4 b + def_diophantine_degree_bounds_2 b + 1) +
    (5 * b + 2 ^ def_diophantine_degree_bounds_3 b + 4 * def_diophantine_degree_bounds_4 b + error_term_def ev_join_meet_defect b + 3 * def_diophantine_degree_bounds_7 ev_join_meet_defect b + 3) +
    (def_diophantine_degree_bounds_2 b + def_diophantine_degree_bounds_4 b + def_diophantine_degree_bounds_5 ev_join_meet_defect b * b ^ 2 + def_diophantine_degree_bounds_5 ev_join_meet_defect b + 1)

theorem ghost_bound_under_universal_prime_hypothesis (h_intro_32 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], bounded_pole_structure.witt_vector_weighted_frobenius p K)
    (ev_join_meet_defect : ℕ → ℕ → ℕ) : size_compatibility_condition ev_join_meet_defect (ghost_bound_expression ev_join_meet_defect) := by
  intro sum_lo_sq_times geometric_bound_sequence h_entropy_bound_5 γ Φ B _ _ _ s 𝓜 k b m hs hk hb h_size_bound_6
  have h_val_bound_9 : ∀ (p : ℕ) [Fact p.Prime], main_wit_existence_statement p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := fun p _ =>
    witt_vector_exists p _ (h_intro_32 p _) (main_result_prime_field_3 p _ multivariate_polynomial_weighted_evaluation_identity) (main_result_char_p p _ (witt_vector_teichmuller_identity_for_all_primes p) multivariate_polynomial_weighted_evaluation_identity)
      (main_result_char_p_field p _ (witt_vector_teichmuller_identity_for_all_primes p) multivariate_polynomial_weighted_evaluation_identity) (field_instance_holds _)
  have quadratic_form_bound_by_rank : s ≤ b := by omega
  have diophantine_approximation_property_holds_integral_extension_auto : k ≤ b := by omega
  have hB : Fintype.card B ≤ b := by omega
  have hg : 1 ≤ degree_bound_formula_diophantine_degree_bounds_3 b := by
    rw [degree_bound_formula_diophantine_degree_bounds_3]
    omega
  have hc : 1 ≤ bit_length_double_factorial_bound b := Nat.le_add_left 1 _
  have h_factorization_4 : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * degree_bound_formula_diophantine_degree_bounds_3 b ^ s) *
      (2000 * degree_bound_formula_diophantine_degree_bounds_3 b * s ^ 3) ^ s < 2 ^ bit_length_double_factorial_bound b := by
    refine lt_of_le_of_lt ?_ (product_lt_two_pow_bit_length b (degree_bound_formula_diophantine_degree_bounds_3 b) b b)
    have corollary_Q : 0 < b := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hB)
      (Nat.mul_le_mul (Nat.succ_le_succ h_size_bound_6.2.1.1) (Nat.pow_le_pow_right hg quadratic_form_bound_by_rank)))
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left quadratic_form_bound_by_rank 3)) s).trans
        (Nat.pow_le_pow_right (by positivity) quadratic_form_bound_by_rank))
  obtain ⟨D₀, h_eventually_2⟩ : ∃ D₀, D₀ = 27 * degree_bound_formula_diophantine_degree_bounds_3 b * s ^ 2 * (4 * bit_length_double_factorial_bound b) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ def_diophantine_degree_bounds_3 b * s * (def_diophantine_degree_bounds_3 b + 4 * bit_length_double_factorial_bound b) + 4 * bit_length_double_factorial_bound b :=
    ⟨_, rfl⟩
  have h_obtain_mid : D₀ ≤ def_diophantine_degree_bounds_2 b := by
    rw [h_eventually_2, def_diophantine_degree_bounds_2]
    gcongr
  have h_prod_bound_2 : W ≤ def_diophantine_degree_bounds_4 b := by
    rw [hW, def_diophantine_degree_bounds_4]
    gcongr
  have hn := card_bound_diophantine_degree_bounds (B := B) (s := s) hB quadratic_form_bound_by_rank (le_refl (def_diophantine_degree_bounds_5 ev_join_meet_defect b))
  rw [← def_diophantine_degree_bounds_7] at hn
  have hsize : ghost_bound_expression ev_join_meet_defect b = _ := ghost_bound_expression.eq_1 ev_join_meet_defect b
  have h_key : 0 < 2 ^ def_diophantine_degree_bounds_3 b := Nat.two_pow_pos _
  have h_nonneg_b_sq : 0 ≤ def_diophantine_degree_bounds_5 ev_join_meet_defect b * b ^ 2 := Nat.zero_le _
  refine auxiliary_diophantine_main (module_condition_prop galois_invariant_element_is_integer_main unit_p_adic_valuation_bound_holds valuation_axioms_hold_witt_coefficient_bounds integer_approximation_property_witt_coefficient_bounds_3 cocycle_hom_subgroup prime_log_sum_bound_instance (integer_to_auxiliary_approximation_implication integer_approximation_property_witt_coefficient_bounds_3))
    cocycle_hom_subgroup 𝓜 (c := 4 * bit_length_double_factorial_bound b) (D₀ := D₀) (C₁ := auxiliary_polynomial_b b) (l := def_diophantine_degree_bounds_3 b) (W := W) (dg := b)
    (C := ev_join_meet_defect b (2 ^ def_diophantine_degree_bounds_3 b + 1)) (A := def_diophantine_degree_bounds_5 ev_join_meet_defect b) (k' := error_term_def ev_join_meet_defect b)
    (J₀ := geometric_bound_sequence (ghost_bound_expression ev_join_meet_defect b) m) hs hk (by omega) ?_ diophantine_approximation_property_holds_integral_extension_auto ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ left_kernel_of_one_minus_eps hκ ht hdl h_threshold_pos => main_integrality_and_height_bound 𝓜 hk diophantine_approximation_property_holds_integral_extension_auto quadratic_form_bound_by_rank h_size_bound_6.1 h_size_bound_6.2.1 h_size_bound_6.2.2.1 left_kernel_of_one_minus_eps hκ ht hdl h_threshold_pos)
    (construct_monic_system 𝓜 _ (def_diophantine_degree_bounds_3 b) (4 * bit_length_double_factorial_bound b) W D₀) (fun _ => rfl) (main_construction_exists_diophantine_degree_bounds 𝓜 _ _ _ _) ?_
    fun proper_subgroup_existence => h_entropy_bound_5 b _ γ (Fin s) _ _ _ _ _ (4 * W) _ (ghost_bound_expression ev_join_meet_defect b) m (Nat.succ_pos _) ?_
      (Polynomial.natDegree_map_le.trans h_size_bound_6.2.1.1) ?_ ?_
      (main_bound_theorem_diophantine_degree_bounds h_size_bound_6 hn (E := def_diophantine_degree_bounds_5 ev_join_meet_defect b + def_diophantine_degree_bounds_4 b + def_diophantine_degree_bounds_2 b + 1) (by omega)
        (by omega) proper_subgroup_existence)
  · rw [def_diophantine_degree_bounds_3]
    gcongr
  · rw [def_diophantine_degree_bounds_5]
    gcongr
  · rw [error_term_def]
    omega
  · have hpos : 0 < ghost_bound_expression ev_join_meet_defect b := by omega
    have hmul := Nat.le_mul_of_pos_right (geometric_bound_sequence (ghost_bound_expression ev_join_meet_defect b) m) hpos
    rw [scaled_bound_bounded_model_framework_2, add_one_mul]
    omega
  · intro proper_subgroup_existence cp hcp p _ hp hA
    subst h_eventually_2 hW
    exact hilbert_nullstellensatz_type_result h_val_bound_9 𝓜 hs (complexity_bounded_by_degree_formula h_size_bound_6) hc h_factorization_4 _ (main_construction_exists_diophantine_degree_bounds 𝓜 _ _ _ _ proper_subgroup_existence) cp hcp p hp hA
  · rw [error_term_def]
    omega
  · rintro f (_ | i)
    · exact Polynomial.natDegree_X_le.trans (by omega)
    · exact Polynomial.natDegree_map_le.trans (h_size_bound_6.2.2.2.1 _).1
  · rw [Fintype.card_prod (index_tuple B s (def_diophantine_degree_bounds_5 ev_join_meet_defect b)) Bool, Fintype.card_bool, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_option, Fintype.card_unit, Fintype.card_fin]
    omega

end bounded_height_framework.height_bound_implications.bounded_model_framework
