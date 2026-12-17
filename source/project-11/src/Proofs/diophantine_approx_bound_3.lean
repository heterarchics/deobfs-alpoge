import Proofs.scaled_exponent_constraints
import Proofs.subunit_degree_bounds
import Proofs.swap_relation_preservation
import Proofs.prime_approximation_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant bounded_height_framework bounded_height_framework.E
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem eq_log_natAbs_diophantine_approximation_construction (x : ℤ) : bounded_height_framework.negation_vector x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [bounded_height_framework.negation_vector]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [bounded_height_framework.negation_vector, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

private theorem fin_sum_eq_list_map_sum_diophantine_approximation_construction {α : Type} (F : α → ℝ) :
    ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    change ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← fin_sum_eq_list_map_sum_diophantine_approximation_construction F l]
    simp

private theorem cubic_Q_bound_on_coefficients {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : parameter_data_structure d n} {m : ℕ}
    (h : K.parameter_constraints_decaying_lambda_parameters) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.decaying_lambda 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sqrt_kappa_prime * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sqrt_kappa_prime * K.J) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.q_lower_bound
      simp [hQ, h0] at this
    · exact h0
  have hσ := h.bounded_by_constant_q_pow_bounds.1
  have is_homogeneous_2 := h.lam_constant_at_least_one
  have left_kernel_of_one_minus_eps : 100 * (K.Q : ℝ) ^ 2 ≤ K.J :=
    (h.Q_pow_gap_exceeds_100 (by norm_num : 2 < 60)).trans h.U36_one_plus_U_bound
  have h_one_le_gr : (K.Q : ℝ) ^ 2 = 10000 * (m : ℝ) ^ 6 := by
    rw [show (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 by exact_mod_cast hQ]
    ring
  have j_squared_eq_neg_one := h.j_positive
  have half_kj_le_sig : 57 / 100 * (K.lam_constant * K.J) ≤ K.sqrt_kappa_prime * K.J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσ j_squared_eq_neg_one.le
  rw [h_one_le_gr] at left_kernel_of_one_minus_eps
  rw [parameter_data_structure.sequence_formula, h_one_le_gr, one_div_mul_eq_div, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine ⟨?_, by nlinarith⟩
  calc 3 * (K.lam_constant / (10000 * (m : ℝ) ^ 6) * K.J) * (1200 * (m : ℝ) ^ 6)
      = 9 / 25 * (K.lam_constant * K.J) := by field_simp; ring
    _ ≤ _ := by nlinarith

private theorem linear_combination_inequality_diophantine_approximation_construction {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ h_val_order E ε : ℝ}
    (hσ : 0 < σ) (left_kernel_of_one_minus_eps : 0 < J) (reduction_coordinate_height_dichotomy : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - h_val_order + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤
      ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_val_order / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ left_kernel_of_one_minus_eps
  have eA : ∑ i, lm i * (g i * σ) * R = σ * J * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.sum_sub_distrib, eA] at reduction_coordinate_height_dichotomy
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_le_iff_le_add, le_div_iff₀ hc]
  linarith

theorem construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois.exists_evaluation_matching {A : adelic_structure} {d : entropy_structure A} (T : bounded_height_framework.problem_data)
    {K : parameter_data_structure d T.n} {a : construction_data_diophantine_approximation_construction K T.dep T.τ} (V : a.representation_data_step_approximation_galois) (s :
        module_map_teichmuller.scale_params)
    (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (h : K.all_hypotheses_bundle_decaying_lambda_parameters)
    (hyp : sieve_main_bounds.sieve_hypotheses_sieve_main_bounds T s m) (hQ : K.Q = 100 * m ^ 3) (hQ' : K.Q ^ 12 ≤ Q')
    (boolean_component_weight : admissible_data_approximation_framework_3 T Q' K.J a.q y e) (intro_2 : ∀ r ∈ T.rules, a.weight_optimality r.ω) :
    ∃ L : sieve_main_bounds.sieve_data_sieve_main_bounds T s m (fun v l => bounded_height_framework.negation_vector (y v l) / K.J) (35 * m ^ 3)
        (1 / (1200 * (m : ℝ) ^ 6)),
      ∀ x : boolean_formula (sieve_main_bounds.indexed_family_sieve_main_bounds T), valued_lattice.val (x.eval L.value) =
        valued_lattice.val ((x.map (G.step_data_module_map_teichmuller.map fun v : sieve_main_bounds.tagged_vertex T =>
          scaled_exponent_map a.q a.index_to_nat y e v.1)).eval V.sub_from) := by
  have hU := h.from_parameter_inequality_bounds_2
  obtain ⟨hs, -, h_rules_length_le⟩ := key_construction_properties (K := K) hyp hQ
  obtain ⟨-, hadm, hz, h_j_bound_2⟩ := scaled_map_satisfies_constraints T a Q' y e hU hQ' boolean_component_weight
  obtain ⟨h_sum_bound_2, h_coefficient_bound⟩ := cubic_Q_bound_on_coefficients hU hQ
  have hc : 0 < K.sqrt_kappa_prime * K.J := mul_pos hU.sqrt_kappa_prime_positive hU.j_positive
  have hε : 0 ≤ K.decaying_lambda 2 * K.J := mul_nonneg (hU.pos_constant_q_pow_bounds_2 2).le hU.j_positive.le
  set mk_valuation_data_entropy_decomposition_determinant : sieve_main_bounds.indexed_family_sieve_main_bounds T → G.step_data_module_map_teichmuller T.dep (T.ι → ℤ) :=
    G.step_data_module_map_teichmuller.map fun v : sieve_main_bounds.tagged_vertex T => scaled_exponent_map a.q a.index_to_nat y e v.1 with hat
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (scaled_exponent_map a.q a.index_to_nat y e)
  have existence_special_eigenvector : ∀ o, a.valid_params_structure (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have h_intro_18 : ∀ x : boolean_formula (sieve_main_bounds.indexed_family_sieve_main_bounds T), A.sub_module_closure_inductive (x.eval
      fun b => V.sub_from (mk_valuation_data_entropy_decomposition_determinant b)) := by
    intro x
    induction x with
    | atom b => exact adelic_structure.act_preserves _ ((V.finite_step_range _ _).2 _)
    | sup x x' ih ih' => exact adelic_structure.vanishing_sup ih ih'
    | inf x x' ih ih' => exact adelic_structure.vanishing_inter ih ih'
  have h_theta_param : ∀ {b}, sieve_main_bounds.indexed_family_sieve_main_bounds.valid_params_structure T m b → a.valid_pair_condition_step_approximation_galois (mk_valuation_data_entropy_decomposition_determinant b) :=
      fun hb => ⟨hadm _, hb.1, hb.2.1⟩
  have holds_free_eval : ∀ {x : boolean_formula (sieve_main_bounds.indexed_family_sieve_main_bounds T)}, x.holds_free_lattice_evaluation (sieve_main_bounds.indexed_family_sieve_main_bounds.valid_params_structure T m)
      → (x.map mk_valuation_data_entropy_decomposition_determinant).holds_free_lattice_evaluation a.valid_pair_condition_step_approximation_galois :=
    fun hx => boolean_formula.holds_free_lattice_evaluation.bind_2 (q' := a.valid_pair_condition_step_approximation_galois) (g := fun b => boolean_formula.atom (mk_valuation_data_entropy_decomposition_determinant b)) (fun _ hb => h_theta_param hb) hx
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ s t β, mk_valuation_data_entropy_decomposition_determinant ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := fun s t β => by
    simp only [hat, G.step_data_module_map_teichmuller.map]
    exact congrArg (fun z => (⟨z, s, t, β⟩ : G.step_data_module_map_teichmuller T.dep (T.ι → ℤ))) hz
  have exp_nilpotent_intertiner : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g * s.N * K.sqrt_kappa_prime := fun r hr f hf =>
    mul_nonneg ((h_rules_length_le r hr).2 f hf).2.1 hU.sqrt_kappa_prime_positive.le
  have product_rule_arg : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
      fun r hr f hf hd =>
    ((boolean_component_weight.index_to_variable r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    carrier := A.M.Sub Unit
    value := fun b => V.sub_from (mk_valuation_data_entropy_decomposition_determinant b)
    slope := fun o S => a.phi_function (pt o) S / (K.sqrt_kappa_prime * K.J)
    carrier_to_real_2 := fun S S' => bilinear_lipschitz_energy.pairing_function A a.q S S' / (K.sqrt_kappa_prime * K.J)
    carrier_to_real := fun r f S S' =>
      gaussian_prime_sum_bounds.truncated_log_sum A (y r.z f.ϖ).natAbs (f.g * s.N * K.sqrt_kappa_prime) S S' /
          (K.sqrt_kappa_prime * K.J)
    h_sieve_nonneg :=
        fun x x' => div_nonneg (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.parallelogram_ineq A d a.q a.Λ _ _ (h_intro_18 x)
          (h_intro_18 x')).1 hc.le
    sieve_condition := fun r hr f hf S S' => by
      have h1 := (gaussian_prime_sum_bounds.combined_hypotheses_conjunction_implies_main.1 A (y r.z f.ϖ).natAbs _ S S' (exp_nilpotent_intertiner r hr f hf)).2
      rw [div_le_iff₀ hc, eq_log_natAbs_diophantine_approximation_construction]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.j_positive.ne']
    sieve_rule_bound := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (gaussian_prime_sum_bounds.combined_hypotheses_conjunction_implies_main.2.1 A _ _ S S' S'' (exp_nilpotent_intertiner r hr f hf))
          hc.le
    rule_formula_bound := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((bilinear_lipschitz_energy.all_hypotheses_bundle_holds.truncated_log_sum A d a.q _ _ (h_intro_18 x)
          (h_intro_18 x')).2.1 _ _ S
        (exp_nilpotent_intertiner r hr f hf) (product_rule_arg r hr f hf)).1 hc.le
    rule_satisfaction := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((bilinear_lipschitz_energy.all_hypotheses_bundle_holds.truncated_log_sum A d a.q _ _ (h_intro_18 x)
          (h_intro_18 x')).2.1 _ _ S
        (exp_nilpotent_intertiner r hr f hf) (product_rule_arg r hr f hf)).2 hc.le
    max_difference_of_two_omegas_bound := fun o x hx hw => by
      have h1 := V.eval_upper_bound_prime_approximation_evaluation hU hs (pt o) (x.map mk_valuation_data_entropy_decomposition_determinant) (existence_special_eigenvector o) (holds_free_eval hx)
        (by rw [module_map_teichmuller.unitary_approximation_setup.node_count_map_invariant, hQ]; omega)
      rw [boolean_formula.eval_map_determinant] at h1
      exact (div_le_iff₀ hc).2 (h1.trans (by linarith))
    h_sieve_bound_2 := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.parallelogram_ineq A d a.q (a.move (pt o) • a.Λ) _ _ (h_intro_18 x) (h_intro_18
            x')).2 hc.le
      have h4 : 4 / (K.sqrt_kappa_prime * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) := (div_le_iff₀ hc).2 h_coefficient_bound
      simp only [add_div] at h1
      simp only [construction_data_diophantine_approximation_construction.phi_function]
      linarith
    slope_lower_bound_2 := fun o b hb hf => by
      have p_j_eq_two_false : (mk_valuation_data_entropy_decomposition_determinant b).y = pt o ∨ ((mk_valuation_data_entropy_decomposition_determinant b).y = 0 ∧ (mk_valuation_data_entropy_decomposition_determinant b).s ≤ (mk_valuation_data_entropy_decomposition_determinant b).t) ∨
          (pt o = 0 ∧ divisible_decomposition K a.q a.index_to_nat (mk_valuation_data_entropy_decomposition_determinant b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, h_j_bound_2 _ (hb.2.2.2 hf)⟩)
        · rcases (hf : b.y = (v, true) ∨ sieve_main_bounds.indexed_family_sieve_main_bounds.is_trivial_element T b) with h1 | ⟨h0, hst⟩
          · left
            change scaled_exponent_map a.q a.index_to_nat y e b.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change scaled_exponent_map a.q a.index_to_nat y e b.y.1 = 0
            rw [h0]
            exact hz
      have h1 := V.eval_lower_bound_prime_approximation_evaluation hU hs (pt o) (mk_valuation_data_entropy_decomposition_determinant b) (existence_special_eigenvector o) (h_theta_param hb) p_j_eq_two_false
      rw [le_div_iff₀ hc]
      linarith
    rules_forall := fun r hr f hf => by
      obtain ⟨not_indep_x, hg0, h_last_hyp⟩ := (h_rules_length_le r hr).2 f hf
      have hpos := ((boolean_component_weight.index_to_variable r hr).1 f hf).1
      have h1 := V.sum_term_upper_bound h hs (scaled_exponent_map a.q a.index_to_nat y e r.z) f.ϖ (y r.z
          f.ϖ).natAbs
        (f.g * s.N) (G.count_in_set T.dep {f.ϖ} * s.A - r.θ * s.N)
        (fun β => if G.partition_block.fst_2 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0) (hadm r.z) not_indep_x
        (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 h_last_hyp
        (fun β => by simp only [Finset.mem_singleton])
      have e1 : mk_valuation_data_entropy_decomposition_determinant (G.scale_params.of_target T.dep s (0 : sieve_main_bounds.tagged_vertex T) {f.ϖ} (f.g +
          r.θ)) =
          ⟨0, fun β => if G.partition_block.fst_2 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
            G.count_in_set T.dep {f.ϖ} * s.A - r.θ * s.N - f.g * s.N⟩ := by
        change (⟨scaled_exponent_map a.q a.index_to_nat y e T.o,
          fun β => if G.partition_block.fst_2 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
          G.count_in_set T.dep {f.ϖ} * s.A - (f.g + r.θ) * s.N⟩ : G.step_data_module_map_teichmuller T.dep (T.ι →
              ℤ)) = _
        rw [hz]
        congr 1
        ring
      rw [e1, div_le_iff₀ hc]
      exact h1.trans (by linarith)
    liouville := fun r hr x x' hx hx' _ _ hw hβ h_k_g_snd => by
      obtain ⟨hω, -⟩ := h_rules_length_le r hr
      have hw' : expression_node_count (x.map mk_valuation_data_entropy_decomposition_determinant) + expression_node_count (x'.map mk_valuation_data_entropy_decomposition_determinant) ≤ K.Q := by
        rw [module_map_teichmuller.unitary_approximation_setup.node_count_map_invariant, module_map_teichmuller.unitary_approximation_setup.node_count_map_invariant, hQ]
        omega
      have h_eval_inf : ∀ l, r.ω l ≠ T.τ l → scaled_exponent_map a.q a.index_to_nat y e r.z l = 0 :=
          fun l hl => by
        rcases boolean_component_weight.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [scaled_exponent_map, h0, zero_mul]
      have hL := V.supremum_distance_bound hU hs (scaled_exponent_map a.q a.index_to_nat y e r.z) r.ω (r.γ * s.N)
          (x.map mk_valuation_data_entropy_decomposition_determinant)
        (x'.map mk_valuation_data_entropy_decomposition_determinant) (hadm r.z) (intro_2 r hr) hω h_eval_inf (holds_free_eval hx) (holds_free_eval hx') hw'
        (fun β => by rw [boolean_formula.eval_map_determinant, ← house_zero_eq_zero_house_function_and_theta_polynomials]; exact hβ β)
        (by rw [boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant, ← house_zero_eq_zero_house_function_and_theta_polynomials]; exact h_k_g_snd)
      rw [boolean_formula.eval_map_determinant, boolean_formula.eval_map_determinant] at hL
      have hcop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs :=
              by
        intro i j hij
        have h_submodule_pow_le := (boolean_component_weight.index_to_variable r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_submodule_pow_le i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_submodule_pow_le j i j.2 i.2 h1))
      have reduction_coordinate_height_dichotomy := (bilinear_lipschitz_energy.all_hypotheses_bundle_holds.truncated_log_sum A d a.q _ _ (h_intro_18 x) (h_intro_18 x')).2.2 (Fin
          r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sqrt_kappa_prime)
        (fun i => exp_nilpotent_intertiner r hr _ (List.getElem_mem i.2)) (fun i => product_rule_arg r hr _ (List.getElem_mem i.2))
        hcop
      simp only [← eq_log_natAbs_diophantine_approximation_construction] at reduction_coordinate_height_dichotomy
      have key := linear_combination_inequality_diophantine_approximation_construction (κ := Fin r.pl.length)
          (fun i => bounded_height_framework.negation_vector (y r.z r.pl[i].ϖ))
        (fun i => gaussian_prime_sum_bounds.truncated_log_sum A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sqrt_kappa_prime)
          (x.eval fun b => V.sub_from (mk_valuation_data_entropy_decomposition_determinant b)) (x'.eval fun b => V.sub_from (mk_valuation_data_entropy_decomposition_determinant b)))
        (fun i => r.pl[i].g * s.N) hU.sqrt_kappa_prime_positive hU.j_positive
        (R := valued_lattice.rel (x.eval fun b => V.sub_from (mk_valuation_data_entropy_decomposition_determinant b))
          (x'.eval fun b => V.sub_from (mk_valuation_data_entropy_decomposition_determinant b)))
        reduction_coordinate_height_dichotomy hL (ε := 1 / (1200 * (m : ℝ) ^ 6)) (by linarith only [h_sum_bound_2, hε])
      rw [← fin_sum_eq_list_map_sum_diophantine_approximation_construction, ← fin_sum_eq_list_map_sum_diophantine_approximation_construction]
      exact key }, fun x => congrArg valued_lattice.val (boolean_formula.eval_map_determinant V.sub_from mk_valuation_data_entropy_decomposition_determinant x).symm⟩

end multivariate_polynomial_homogeneous.scale_params
