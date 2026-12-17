import Proofs.alg_indep_transcendence_2
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial hiding funext
open IntermediateField E291425
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta alg_indep_cardinal_bound transcendence_degree_le_cardinal_reduction_valuation_roth)
open height_chain_conjectures.frame_data_structures (Lift torus_embedding_data good_matrix_predicate opt orbit_set_is_closed)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

structure pair_data_approximation_germ_main (f : homogeneous_injective_system κ 2) (Y : Set (zero_counting_open_domain → κ)) : Type where
  A : hermitian_complex_structure κ 2
  B : hermitian_complex_structure κ 2
  z : zero_counting_open_domain → κ
  analytic_apply_shift : valuation_algebraic_dependence_2 f A
  pB : valuation_algebraic_dependence_2 f B
  deg : A.totalDegree = B.totalDegree
  mem : z ∈ Y
  operators_norm_bounded_by_delta_seminorm : eval (z ∘ .inl) A ≠ 0
  exponential_growth_bounds_4 : eval (z ∘ .inl) B ≠ 0
namespace pair_data_approximation_germ_main
variable {f : homogeneous_injective_system κ 2} {Y : Set (zero_counting_open_domain → κ)}
def a (t : pair_data_approximation_germ_main f Y) : hermitian_complex_structure κ 2 := t.A * C (eval (t.z ∘ .inl) t.B)
def b (t : pair_data_approximation_germ_main f Y) : hermitian_complex_structure κ 2 := t.B * C (eval (t.z ∘ .inl) t.A)
def v (f : homogeneous_injective_system κ 2) (Y : Set (zero_counting_open_domain → κ)) (x : Fin 3 → Ω) (t : pair_data_approximation_germ_main f Y) : Ω := aeval x t.a / aeval x t.b
theorem coefficient_zero_on_inr (t : pair_data_approximation_germ_main f Y) : t.a ≠ 0 := mul_ne_zero t.analytic_apply_shift.1.1 (C_ne_zero.2 t.exponential_growth_bounds_4)
theorem a_anticommutes_with_b (t : pair_data_approximation_germ_main f Y) : t.a.IsHomogeneous t.A.totalDegree ∧ t.b.IsHomogeneous t.A.totalDegree ∧ t.b ≠ 0 :=
  ⟨t.analytic_apply_shift.1.2.mul (isHomogeneous_C _ _), by rw [t.deg]; exact t.pB.1.2.mul (isHomogeneous_C _ _),
    mul_ne_zero t.pB.1.1 (C_ne_zero.2 t.operators_norm_bounded_by_delta_seminorm)⟩
theorem ex (dense_from_local_complement : eval_separating_set Y) {A B : hermitian_complex_structure κ 2} (p : valuation_algebraic_dependence_2 f A) (q : valuation_algebraic_dependence_2 f B) (e : A.totalDegree = B.totalDegree) :
    ∃ t : pair_data_approximation_germ_main f Y, t.A = A ∧ t.B = B := by
  obtain ⟨z, term_one_x, total_scale⟩ := dense_from_local_complement _ (p.1.mul q.1)
  rw [map_mul] at total_scale
  exact ⟨⟨A, B, z, p, q, e, term_one_x, left_ne_zero_of_mul total_scale, right_ne_zero_of_mul total_scale⟩, rfl, rfl⟩
theorem lift_preserves [IsAlgClosed κ] (frobenius_composition : main_conjecture_approximation_germ_main) (dense_from_local_complement : eval_separating_set Y) {φ : Ω →ₐ[κ] Ω} (l : Lift f.F x φ) : good_matrix_predicate κ (v f Y x) φ := fun t => by
  obtain ⟨s, eA, eB⟩ := ex dense_from_local_complement (pull_preserves_relation_approximation_germ_main frobenius_composition t.analytic_apply_shift) (pull_preserves_relation_approximation_germ_main frobenius_composition t.pB) (by
    rw [(f.pull_preserves_irreducibility_and_degree t.analytic_apply_shift.1).2, (f.pull_preserves_irreducibility_and_degree t.pB.1).2, t.deg])
  refine ⟨s, eval (t.z ∘ .inl) t.B / eval (t.z ∘ .inl) t.A * (eval (s.z ∘ .inl) s.A / eval (s.z ∘ .inl) s.B), ?_⟩
  have s1 := (map_ne_zero (algebraMap κ Ω)).2 s.operators_norm_bounded_by_delta_seminorm
  have s2 := (map_ne_zero (algebraMap κ Ω)).2 s.exponential_growth_bounds_4
  have main_theorem_chain_2_main_implication_chains := (map_ne_zero (algebraMap κ Ω)).2 t.operators_norm_bounded_by_delta_seminorm
  have main_theorem_chain_3_main_implication_chains : aeval x s.B ≠ 0 := (map_ne_zero_iff _ l.ind).2 s.pB.1.1
  have hypotheses_implication_chain : φ (aeval x t.A) = aeval x s.A := (l.ev _).trans (congrArg (aeval x) eA.symm)
  have e6_weight_finset : φ (aeval x t.B) = aeval x s.B := (l.ev _).trans (congrArg (aeval x) eB.symm)
  simp only [v, a, b, map_div₀, map_mul, aeval_C, AlgHom.commutes, Algebra.smul_def, hypotheses_implication_chain, e6_weight_finset]
  field_simp
theorem is_unit_of_is_unit_submodule (hx : AlgebraicIndependent κ x) (many : n_fibering_set f) (dense_from_local_complement : eval_separating_set Y) : ∃ s : Fin 3 → pair_data_approximation_germ_main f Y,
    ∀ (n : Fin 3 → ℤ) (c : κ), ∏ i, v f Y x (s i) ^ n i = algebraMap κ Ω c → n = 0 := by
  obtain ⟨E, e1, e2⟩ := infinite_distinct_primes_with_property many
  have power_sum_product_bound : ∀ i n, valuation_algebraic_dependence_2 f (E i ^ n) ∧ (E i ^ n).totalDegree = (E i).totalDegree * n := fun i n =>
    have := complex_structure_matrix.is_nonzero_homogeneous_intro ((e1 i).2.1.2.pow n) (pow_ne_zero n (e1 i).1.ne_zero)
    ⟨⟨this.1, fun E' p q => (e1 i).2.2 E' p (p.dvd_of_dvd_pow q)⟩, this.2⟩
  choose s hA hB using fun i : Fin 3 => ex dense_from_local_complement (power_sum_product_bound (i.1 + 1) (E 0).totalDegree).1 (power_sum_product_bound 0 (E (i.1 + 1)).totalDegree).1
    (by rw [(power_sum_product_bound _ _).2, (power_sum_product_bound _ _).2, mul_comm])
  have d0 : (E 0).totalDegree ≠ 0 := fun z => (e1 0).1.2.1 (by
    have z0 := (e1 0).1.ne_zero
    obtain ⟨c, hc⟩ : ∃ c, E 0 = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 z⟩
    rw [hc] at z0 ⊢
    exact (C_ne_zero.1 z0).isUnit.map C)
  have le := neg_exponent_from_prime_divisibility hx (fun i => (s i).a) (fun i => (s i).b) (fun i => E (i.1 + 1)) (fun i => ⟨(s i).coefficient_zero_on_inr, (e1 _).1, by
      have : E (i.1 + 1) ∣ (s i).A := by rw [hA]; exact dvd_pow_self _ d0
      exact this.mul_right _⟩) fun i j => ⟨fun z => by
      have : E (i.1 + 1) ∣ (s j).A := ((s j).exponential_growth_bounds_4.isUnit.map C).dvd_mul_right.1 z
      rw [hA] at this
      exact Fin.ext (Nat.succ_injective (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))), fun z => by
      have : E (i.1 + 1) ∣ (s j).B := ((s j).operators_norm_bounded_by_delta_seminorm.isUnit.map C).dvd_mul_right.1 z
      rw [hB] at this
      exact Nat.succ_ne_zero _ (e2 _ _ ((e1 _).1.dvd_of_dvd_pow this))⟩
  refine ⟨s, fun n c e => funext fun i => le_antisymm (le n c e i) (neg_nonpos.1 (le (-n) c⁻¹ ?_ i))⟩
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀]
  exact congrArg Inv.inv e
theorem matrix_factorization_consequence (hx : AlgebraicIndependent κ x) {kt : Subfield κ} (dense_from_local_complement : eval_separating_set Y) (tt : spectral_decomposition_core f kt Y) : torus_embedding_data kt (v f Y x) := fun P Q p q => by
  obtain ⟨N, D, n, -, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := alg_indep_homogeneous_clear_denominators hx a b _ a_anticommutes_with_b P
  obtain ⟨N', D', n', box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold⟩ := alg_indep_homogeneous_clear_denominators hx a b _ a_anticommutes_with_b Q
  replace a_le_t_minus_invR_times_J_with_Q : aeval (v f Y x) P * aeval x D = aeval x N := a_le_t_minus_invR_times_J_with_Q
  replace complex_expression_le_bound : aeval (v f Y x) Q * aeval x D' = aeval x N' := complex_expression_le_bound
  obtain rfl : N = 0 := hx (by rw [← a_le_t_minus_invR_times_J_with_Q, p, zero_mul, map_zero])
  have d0 : aeval x D' ≠ 0 := (map_ne_zero_iff _ hx).2 card_le_two_pow_threshold
  have n0 : N' ≠ 0 := fun z => mul_ne_zero q d0 (by rw [complex_expression_le_bound, z, map_zero])
  obtain ⟨z, term_one_x, total_scale⟩ := dense_from_local_complement _ (complex_structure_matrix.is_nonzero_homogeneous_intro ((a2.mul box_scalar_multiple).mul box_power) (mul_ne_zero (mul_ne_zero a3 card_le_two_pow_threshold) n0)).1
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at total_scale
  refine ⟨_, fun t => ?_, (mul_eq_zero.1 ((iterated_double_bound_ackermann_five _ total_scale.1.1).trans (map_zero _))).resolve_right total_scale.1.1,
    left_ne_zero_of_mul ((bound_le_two_pow_threshold _ total_scale.1.2).trans_ne total_scale.2)⟩
  simp only [a, b, map_mul, eval_C]
  exact tt _ _ t.analytic_apply_shift t.pB t.deg z term_one_x _ t.mem
end pair_data_approximation_germ_main

theorem main_result_81 : implication_a_m_c_to_n := fun frobenius_composition log scaled_pair_construction_from_families κ _ _ _ f d2 kt Y hc many dense_from_local_complement tt => by
  obtain ⟨Ω, _, _, _, x, hx, alg⟩ := exists_alg_closed_extension_with_indep_trdeg2 κ
  obtain ⟨φ, -, hφ⟩ := frobenius_composition.2 κ Ω f d2 x hx alg
  have l1 := hφ 1
  rw [pow_one] at l1
  have l : Lift f.F x φ := by
    have sum_type_cardinality_bound := l1
    rw [show (f.pow 1).F = f.F from funext fun i => homogeneous_injective_system.pull_identity_morphism_pullback_composition _] at sum_type_cardinality_bound
    exact sum_type_cardinality_bound
  obtain ⟨W, third_moment_residual, fourth_moment_residual, kronecker_delta_index⟩ := exists_trdeg2_subfield_containing_ratios (κ := κ) (hx.ne_zero 0)
  have scalar_mul_filtration_step := pair_data_approximation_germ_main.lift_preserves frobenius_composition dense_from_local_complement l
  obtain ⟨s, ind⟩ := pair_data_approximation_germ_main.is_unit_of_is_unit_submodule hx many dense_from_local_complement
  have pt := pair_data_approximation_germ_main.matrix_factorization_consequence hx dense_from_local_complement tt
  have v0 : ∀ t, pair_data_approximation_germ_main.v f Y x t ≠ 0 := fun t =>
    div_ne_zero ((map_ne_zero_iff _ hx).2 t.coefficient_zero_on_inr) ((map_ne_zero_iff _ hx).2 t.a_anticommutes_with_b.2.2)
  have period_matrix_col1 : adjoin κ (Set.range (pair_data_approximation_germ_main.v f Y x)) ≤ W := adjoin_le_iff.2 (by
    rintro _ ⟨t, rfl⟩
    exact kronecker_delta_index _ _ _ t.a_anticommutes_with_b.1 t.a_anticommutes_with_b.2.1)
  generalize pair_data_approximation_germ_main.v f Y x = v at scalar_mul_filtration_step ind pt v0 period_matrix_col1
  have fin : ∀ u ∈ adjoin κ (Set.range v), Transcendental κ u → IsAlgebraic κ⟮u⟯ (φ u) → valuation_span_bounds f := fun u u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 =>
    scaled_pair_construction_from_families κ Ω f d2 1 x φ u one_pos ⟨l1, isAlgebraic_algebraMap (⟨u, third_moment_residual (period_matrix_col1 u1)⟩ : adjoin κ (ratio_in_field x)), primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ (third_moment_residual (period_matrix_col1 u1))
  by_cases c : ∀ r ∈ ratio_in_field x, IsAlgebraic (adjoin κ (Set.range v)) r
  · exact (log κ _ _ Ω kt f.d f.F x φ v hc ⟨d2, f.hom, f.factorial_from_nonvanishing⟩ l c pt scalar_mul_filtration_step
      ((trdeg_le_of_injective (inclusion period_matrix_col1) (inclusion_injective period_matrix_col1)).trans fourth_moment_residual) ⟨s, fun i => v0 _, ind⟩).imp_right
      fun ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, _⟩ => fin u u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2
  push Not at c
  obtain ⟨_, ⟨i, j, rfl⟩, c⟩ := c
  have u1 : v (s 0) ∈ adjoin κ (Set.range v) := subset_adjoin _ _ ⟨_, rfl⟩
  have primrec_snd_unpair : φ (v (s 0)) ∈ adjoin κ (Set.range v) := by
    obtain ⟨t, c, e⟩ := scalar_mul_filtration_step (s 0)
    rw [e]
    exact IntermediateField.smul_mem _ (subset_adjoin κ (Set.range v) (Set.mem_range_self t))
  have witt_vector_generator_root_height_bounds_3_2 : Transcendental κ (v (s 0)) := fun z => by
    obtain ⟨c, e⟩ := orbit_set_is_closed (algebraMap κ Ω) z.isIntegral
    simpa using congrFun (ind ![1, 0, 0] c (by simp [Fin.prod_univ_three, e])) 0
  generalize v (s 0) = u at u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2
  refine .inr (fin _ u1 witt_vector_generator_root_height_bounds_3_2 (by_contra fun n => ?_))
  have choice_alpha_exponential_bound : AlgebraicIndependent κ fun o : Option Unit => o.elim (φ u) fun _ => u :=
    opt (y := fun _ : Unit => u) ((algebraicIndependent_singleton_iff ()).2 witt_vector_generator_root_height_bounds_3_2) (by rwa [Set.range_const])
  have le : adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u) ≤ adjoin κ (Set.range v) :=
    adjoin_le_iff.2 (by rintro _ ⟨_ | _, rfl⟩; exacts [primrec_snd_unpair, u1])
  have r : x i / x j ∈ W := by simpa only [aeval_X] using kronecker_delta_index _ _ _ (isHomogeneous_X κ i) (isHomogeneous_X κ j)
  refine no_indep_triple_in_trdeg2_field W fourth_moment_residual _ (by simp) ?_ (opt (a := x i / x j) choice_alpha_exponential_bound fun q => c (IsAlgebraic.tower_top_of_subalgebra_le
    (A := (adjoin κ (Set.range fun o : Option Unit => o.elim (φ u) fun _ => u)).toSubalgebra)
    (B := (adjoin κ (Set.range v)).toSubalgebra) le q))
  rintro (_ | _ | _)
  exacts [r, period_matrix_col1 primrec_snd_unpair, period_matrix_col1 u1]

end
end height_chain_conjectures.approximation_germ_main
