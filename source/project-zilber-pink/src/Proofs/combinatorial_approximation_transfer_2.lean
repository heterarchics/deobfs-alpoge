import Proofs.approximation_transfer_bounds
import Proofs.zeta_separation_pair

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.triple_lift
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.U.minimal_idempotent_structure analytic_homogeneous_polynomial_framework pair_factorization_definitions U.main_hypotheses_bundle_automorphic_transfer_framework_2 MvPolynomial
attribute [local irreducible] A

theorem embed_to_r_vector {σ : Type} {P : MvPolynomial σ ℂ} {x y : ℕ} (p : analytic_path_structure x P) (l : x ≤ y) : analytic_path_structure y P := ⟨p.1.trans l, fun i => integral_element_ring_monotone (p.2 i) l⟩
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k r j N m c : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (gl_int D.n)}
theorem main_combinatorial_construction (g2 : axiom_of_approximation_type) (axiom_of_nonvanishing_instance : linear_independent_span_extension) (matrix_int_to_zmod : is_regular_zero) {F : ℕ → ℕ} (g : fast_growing_structure F) {R : ℕ} (b : growth_param_conditions R) {ι : Type} {_ : Fintype ι} {Z : vec_2 D.n ℝ → ι → ℂ}
    {η : vec_2 D.n ℝ → Fin m → ℂ} {r' l n : ℕ} {tiling_type : Fin r' → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {θ' : Fin n → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {witt_vector_root_data a ζ ζ₁}
    (d1 : complex_invariance ((sc_from_growth g b).tower_10_pow_100 20) (pair_in_scaled_fiber_product D.X η Z)) (ch : chart_data_structure D η tiling_type witt_vector_root_data 1 l a) (inv_gamma_mul_eq_one : structure_involution_properties D.X η fun y => cauchy_approximation a (η y)) (iterate_three_eq_compose : structure_involution_properties D.X Z witt_vector_root_data) (x : group_action_analytic_solution.chart_data_structure D)
    (li : AnalyticOnNhd ℂ (fun v => η (x.pt v)) x.Ω ∧ local_analytic_section_analytic_homogeneous_polynomial_framework x.Ω (fun v => η (x.pt v)) ∧ analytic_fiber_preservation x.Ω fun v => η (x.pt v))
    (d2 : complex_invariance ((sc_from_growth g b).tower_10_pow_100 20) (· ∈ differential_matrix_data D.X fun y => cauchy_approximation a (η y))) (n1 : m ≤ (sc_from_growth g b).tower_10_pow_100 20) (shift_two : Fintype.card ι ≤ (sc_from_growth g b).tower_10_pow_100 20)
    (degree_triple : l ≤ (sc_from_growth g b).tower_10_pow_100 20) (mG : zeta_separation_structure D.L D.y₀ tiling_type Γ ((sc_from_growth g b).tower_10_pow_100 20) ζ) (f : Fin n ≃ ι) (linear_bound_coefficient : zeta_separation_structure D.L D.y₀ θ' (D.tag_of M) ((sc_from_growth g b).tower_10_pow_100 20) ζ₁)
    (main_result_final : ∀ y ∈ D.X, span_membership_set D.L D.y₀ θ' {y} = differential_matrix_data {y} fun x => Z x ∘ f) : paired_relation_structure D.L D.y₀ tiling_type Γ M ((sc_from_growth g b).tower_10_pow_100 40) := by
  have e1 : A 1 ((sc_from_growth g b).tower_10_pow_100 20) ≤ (sc_from_growth g b).tower_10_pow_100 25 := (construct_submodule_family g b 20 1 le_rfl).trans (sc_from_growth g b).up
  have e2 : A 90 ((sc_from_growth g b).tower_10_pow_100 25) ≤ (sc_from_growth g b).tower_10_pow_100 35 := (construct_submodule_family g b 25 10 le_rfl).trans (sc_from_growth g b).up
  have g_inverse_lipschitz : A 9 ((sc_from_growth g b).tower_10_pow_100 35) ≤ (sc_from_growth g b).tower_10_pow_100 36 := (construct_submodule_family g b 35 1 le_rfl).trans (sc_from_growth g b).up
  have eventually_property_c_at_top : A 20 ((sc_from_growth g b).tower_10_pow_100 36) ≤ (sc_from_growth g b).tower_10_pow_100 39 := (construct_submodule_family g b 36 3 le_rfl).trans (sc_from_growth g b).up
  have bounded_height_and_index_main_implication : A 9 ((sc_from_growth g b).tower_10_pow_100 39) ≤ (sc_from_growth g b).tower_10_pow_100 40 := (construct_submodule_family g b 39 1 le_rfl).trans (sc_from_growth g b).up
  have : sc_reaches_class (sc_from_growth g b) m 20 := ⟨n1⟩
  have : sc_reaches_class (sc_from_growth g b) (Fintype.card ι) 20 := ⟨shift_two⟩
  have : sc_reaches_class (sc_from_growth g b) l 20 := ⟨degree_triple⟩
  have : sc_reaches_class (sc_from_growth g b) r' 20 := ⟨mG.card⟩
  obtain ⟨a', x1, c0_prime_bound⟩ := homogeneous_approximation_existence_combinatorial_approximation_transfer x li.1 li.2.1 li.2.2 ch.hom.1 ch.hom.2 inv_gamma_mul_eq_one ((sc_from_growth g b).f_preserves_bound 25) (count_in_set _ _ _) (count_in_set _ _ _) (count_in_set _ _ _)
    (P.approx_relation_monotone_approximation_and_algebraic_transfer (existence_of_commuting_projection ((sc_from_growth g b).f_preserves_bound 20) (count_in_set _ _ _) shift_two d1) e1) (P.approx_relation_monotone_approximation_and_algebraic_transfer d2 (sc_from_growth g b).up)
  have d3 := axiom_of_nonvanishing_instance _ ι (Fin r') D.X Z witt_vector_root_data _ ((sc_from_growth g b).f_preserves_bound 36) (count_in_set _ _ _) (P.approx_relation_monotone_approximation_and_algebraic_transfer (g2 D (Fin m) ι r' η tiling_type witt_vector_root_data 1 l a' Z _ ⟨ch.cone,
    ⟨one_pos, fun m => (x1 m).1⟩, fun y u => G.relation_trans_bounded_dependence_structure (ch.par y u) (c0_prime_bound y u), ch.inv⟩ ((sc_from_growth g b).f_preserves_bound 35) (count_in_set _ _ _) (fun m => embed_to_r_vector (x1 m).2 e2)
    (P.approx_relation_monotone_approximation_and_algebraic_transfer d1 (sc_from_growth g b).up)) g_inverse_lipschitz) iterate_three_eq_compose
  obtain ⟨ξ, integer_matrix_one, total_scale⟩ := matrix_int_to_zmod _ ((sc_from_growth g b).f_preserves_bound 39)
  refine ⟨n, θ', ξ, {P | (∀ i, analytic_path_structure ((sc_from_growth g b).tower_10_pow_100 39) (P i)) ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, cauchy_approximation P (t • witt_vector_root_data y) = t' • (Z y ∘ f)},
    pair_monotone_in_R (total_scale _ _ _ _ _ _ _ (pair_monotone_in_R mG (sc_from_growth g b).up)) bounded_height_and_index_main_implication, pair_iff_alternative_form.1 (pair_monotone_in_R (total_scale _ _ _ _ _ _ _ (pair_monotone_in_R linear_bound_coefficient (sc_from_growth g b).up)) bounded_height_and_index_main_implication),
    fun P h i => ⟨embed_to_r_vector (h.1 i) (sc_from_growth g b).up, fun d => integer_matrix_one _ ((h.1 i).2 d)⟩, fun y u x v => ?_⟩
  obtain ⟨z, rfl : z = y, t, t0, rfl⟩ := (ch.cone y u).le v
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := d3 _ ⟨z, u, t, t0, rfl⟩
  exact ⟨fun P h => (h.2 z u t t0).elim fun t' e => (eq_or_ne t' 0).imp (fun o => by rw [e, o, zero_smul]) fun o => (main_result_final z u).ge ⟨z, rfl, t', o, e⟩,
    P ∘ f, ⟨fun i => embed_to_r_vector (p1 _) eventually_property_c_at_top, fun y u t o => by
      obtain ⟨t', e⟩ := two_pow_le_ack_three y u t o
      exact ⟨t', funext fun i => congrFun e (f i)⟩⟩,
    fun h => p2 (funext (f.surjective.forall.2 fun i => congrFun h i))⟩
variable (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k)
include M0 block_matrix_type B wt
theorem divisor_monotone_value (t_is_divisible_by_p : separation_structure_from_polynomial_data) (re : ring_closure_property) (product_height : main_pair_conclusion_pair_factorization_definitions) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.tag_of M ≤ D.tag_of 1) (z : growth_param_conditions c) (l : r + 1 + 0 ≤ c) (l' : k ≤ c)
    (vanishing_on_invertible_R_matrices : complex_invariance c (· ∈ differential_matrix_data D.X θ)) : ∃ (n : ℕ) (f : Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin 0)) (θ' : Fin n → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) (ζ : ℂ),
      zeta_separation_structure D.L D.y₀ θ' (D.tag_of M) (A 20 (A 1 c)) ζ ∧ ∀ y ∈ D.X, span_membership_set D.L D.y₀ θ' {y} = differential_matrix_data {y} fun x => evaluate_over_D 𝒯 1 (θ x) Fin.elim0 ∘ f := by
  obtain ⟨c2, p2, one_le_two_pow_nat⟩ := pair_factorization_definitions.triple_lift.triv (D := D) (M := M) (k := k) (j := 1) (θ := θ) z
  have quarter_min : 65536 ≤ A 1 c := Nat.le_trans z (pair_factorization_definitions.triple_lift.lambda_slope c)
  obtain ⟨ζ, product_height⟩ := product_height (A 1 c) quarter_min
  obtain ⟨n, l₂, ⟨e⟩⟩ := pair_factorization_definitions.triple_lift.existence_of_bounded_fin_type (𝒯 := 𝒯) (j := 1) (m := 0) z l l'
  obtain ⟨θ', linear_bound_coefficient, main_result_final⟩ := @product_height D (D.tag_of M) le (k * (1 + 1)) _ (_) (fun y => evaluate_over_D 𝒯 1 (θ y) Fin.elim0) n e (Nat.mul_pos wt.1 two_pos) l₂
    (t_is_divisible_by_p D M k r θ 𝒯 M0 block_matrix_type B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 _ c one_pos z l vanishing_on_invertible_R_matrices p2 c2 one_le_two_pow_nat)
    (re D M k r θ 𝒯 M0 block_matrix_type B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 one_pos c2)
  exact ⟨n, e, θ', ζ, linear_bound_coefficient, main_result_final⟩
theorem block_to_move_alt (cons_vector_def : support_separation_property) (sh : axiom_of_the_zero_estimate) {F : ℕ → ℕ} {R R' : ℕ} (Q : irreducible_triple_structure.good_bound_structure_approximation_hypotheses_valuation_definitions F D R) (h : R ≤ R') (v : matrix_determinant_diophantine_approximation.filtration_pair D Γ R') (le : Γ ≤ D.tag_of M)
    (i0 : Γ.relIndex (D.tag_of M) ≠ 0) (z : growth_param_conditions c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.derivation_as_end D, ∃ (u : _ → Fin (Γ.relIndex (D.tag_of M)) → Fin m → ℂ), ∃ o,
      transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o ∧ analytic_set_structure D Γ (k * j) (u · o) :=
  sh D M (k * j) _ Γ le block_matrix_type i0 (fun n f => Q.dim R' h Γ _ n f v)
    (cons_vector_def D M k r θ 𝒯 M0 block_matrix_type B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (cons_vector_def : support_separation_property) (t_is_divisible_by_p : separation_structure_from_polynomial_data) (re : ring_closure_property) (product_height : main_pair_conclusion_pair_factorization_definitions) (sh : axiom_of_the_zero_estimate) (submatrix_2 : axiom_of_persistence) (auxiliary_conclusion_from_four_hypotheses : axiom_of_analyticity) (group_element_satisfies_property : axiom_of_algebraic_independence) (g1 : axiom_of_functionality) (g2 : axiom_of_approximation_type)
    (axiom_of_nonvanishing_instance : linear_independent_span_extension) (matrix_int_to_zmod : is_regular_zero) {F : ℕ → ℕ} (g : fast_growing_structure F) {R : ℕ} (b : growth_param_conditions R) (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.tag_of M ≤ D.tag_of a)
    (Q : irreducible_triple_structure.good_bound_structure_approximation_hypotheses_valuation_definitions F D ((sc_from_growth g b).tower_10_pow_100 1)) (fintype_index : witt_eval2_map_commute D.L D.y₀ Γ R) (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (sc_from_growth g b).tower_10_pow_100 2) (shift_two : k ≤ (sc_from_growth g b).tower_10_pow_100 2)
    (vanishing_on_invertible_R_matrices : complex_invariance ((sc_from_growth g b).tower_10_pow_100 9) (· ∈ differential_matrix_data D.X θ)) {s r' : ℕ} {Θ : Fin r' → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {ζ : ℂ} (hs : s ≤ R)
    (mG : zeta_separation_structure D.L D.y₀ Θ (Γ ⊓ D.tag_of M) s ζ) : paired_relation_structure D.L D.y₀ Θ (Γ ⊓ D.tag_of M) M ((sc_from_growth g b).tower_10_pow_100 40) := by
  have e0 : A 1 ((sc_from_growth g b).tower_10_pow_100 2) ≤ (sc_from_growth g b).tower_10_pow_100 3 := (construct_submodule_family g b 2 1 le_rfl).trans (sc_from_growth g b).up
  have e1 : A 20 ((sc_from_growth g b).tower_10_pow_100 12) ≤ (sc_from_growth g b).tower_10_pow_100 15 := (construct_submodule_family g b 12 3 le_rfl).trans (sc_from_growth g b).up
  have e2 : A 9 ((sc_from_growth g b).tower_10_pow_100 15) ≤ (sc_from_growth g b).tower_10_pow_100 20 := (construct_submodule_family g b 15 1 le_rfl).trans (sc_from_growth g b).up
  have g_inverse_lipschitz : A 1 ((sc_from_growth g b).tower_10_pow_100 15) ≤ (sc_from_growth g b).tower_10_pow_100 16 := (construct_submodule_family g b 15 1 le_rfl).trans (sc_from_growth g b).up
  have eventually_property_c_at_top : A 20 (A 1 ((sc_from_growth g b).tower_10_pow_100 15)) ≤ (sc_from_growth g b).tower_10_pow_100 20 := (construct_submodule_family g b 16 3 g_inverse_lipschitz).trans (sc_from_growth g b).up
  have mk_derivative_from_leibniz : complex_invariance ((sc_from_growth g b).tower_10_pow_100 15) (· ∈ differential_matrix_data D.X θ) := P.approx_relation_monotone_approximation_and_algebraic_transfer vanishing_on_invertible_R_matrices (sc_from_growth g b).up
  obtain ⟨T, t1, t2⟩ := fintype_index.2
  obtain ⟨i0, i_two_ge_one⟩ := property_R_monotone_with_params (Λ := D.tag_of M) fun γ u => t2 γ (((almost_complex_lattice_automorphic.L.field_property_instance D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 i_two_ge_one
  have v := matrix_determinant_diophantine_approximation.J.compatible_structure_canonical_family (D := D) almost_complex_lattice_automorphic.L.field_property_instance M0
  rw [inf_eq_left.2 (le 3 block_matrix_type)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.tag_of M) (D.tag_of M) (D.tag_of 3) inf_le_right (le 3 block_matrix_type)
  obtain ⟨j, successor_index_selector⟩ : ∃ j, j = s.factorial * A 1 ((sc_from_growth g b).tower_10_pow_100 2) := ⟨_, rfl⟩
  have ja : A 1 ((sc_from_growth g b).tower_10_pow_100 2) ≤ j := (Nat.le_mul_of_pos_left _ s.factorial_pos).trans successor_index_selector.ge
  have ring_int_embedding : 0 < j := (Nat.zero_le _).trans_lt ((pair_factorization_definitions.triple_lift.strict_inequality_A_1 _).trans_le ja)
  have : sc_reaches_class (sc_from_growth g b) s 0 := ⟨hs⟩
  have : sc_reaches_class (sc_from_growth g b) r' 0 := ⟨mG.card.trans hs⟩
  have : sc_reaches_class (sc_from_growth g b) M 0 := ⟨l⟩
  have : sc_reaches_class (sc_from_growth g b) D.n 0 := ⟨l'⟩
  have : sc_reaches_class (sc_from_growth g b) r 2 := ⟨n1⟩
  have : sc_reaches_class (sc_from_growth g b) k 2 := ⟨shift_two⟩
  have a0 : s.factorial * (sc_from_growth g b).tower_10_pow_100 3 ≤ (sc_from_growth g b).tower_10_pow_100 4 := count_in_set _ _ _
  have : sc_reaches_class (sc_from_growth g b) j 4 := ⟨successor_index_selector.le.trans ((Nat.mul_le_mul_left _ e0).trans a0)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (sc_from_growth g b).tower_10_pow_100 3 := count_in_set _ _ _
  obtain ⟨m, m1, u, q, matrix_map_subtype, index_three⟩ := block_to_move_alt M0 block_matrix_type B wt cons_vector_def sh Q (R' := (sc_from_growth g b).tower_10_pow_100 3) (sc_from_growth g b).up ⟨inf_le_right.trans (le 3 block_matrix_type),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (i_two_ge_one.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((sc_from_growth g b).f_preserves_bound 2) (count_in_set _ _ _) n1 shift_two ja
  generalize (Γ ⊓ D.tag_of M).relIndex (D.tag_of M) = N at u q matrix_map_subtype index_three i_two_ge_one
  have : sc_reaches_class (sc_from_growth g b) N 0 := ⟨i_two_ge_one.trans t1⟩
  have a2 : (sc_from_growth g b).tower_10_pow_100 4 * (k * j + 1) ^ D.n ≤ (sc_from_growth g b).tower_10_pow_100 9 := count_in_set _ _ _
  have : sc_reaches_class (sc_from_growth g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((sc_from_growth g b).bounded_succ_instance 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (sc_from_growth g b).tower_10_pow_100 12 := count_in_set _ _ _
  have a_le_t_minus_invR_times_J_with_Q : r + j + m ≤ (sc_from_growth g b).tower_10_pow_100 15 := count_in_set _ _ _
  have ackermann_bound_by_A : F ((sc_from_growth g b).tower_10_pow_100 1) ≤ (sc_from_growth g b).tower_10_pow_100 12 := ((sc_from_growth g b).bounded_succ_instance 1).ge.trans (sc_from_growth g b).up
  obtain ⟨Φ, u', q', p1, c1, matrix_compatibility_under_map, mul_e2_eq_self⟩ := submatrix_2 D M k r θ 𝒯 M0 block_matrix_type B wt j N m u _ q _ ((sc_from_growth g b).f_preserves_bound 12) a3
    (irreducible_triple_structure.bounded_group_generation_monotone_in_radius (Q.gen _ le_rfl M ⟨M0, block_matrix_type, count_in_set _ _ _⟩) ackermann_bound_by_A) (P.approx_relation_monotone_approximation_and_algebraic_transfer vanishing_on_invertible_R_matrices (sc_from_growth g b).up) matrix_map_subtype index_three
  have iterate_ack_four_le_ack_six : s + k * j ≤ (sc_from_growth g b).tower_10_pow_100 15 := count_in_set _ _ _
  have a7 : r + 1 ≤ (sc_from_growth g b).tower_10_pow_100 15 := count_in_set _ _ _
  obtain ⟨witt_vector_root_data, t, a, l1, ch, inv_gamma_mul_eq_one, d2, iterate_three_eq_compose⟩ := group_element_satisfies_property D M k r θ 𝒯 M0 block_matrix_type B wt one _ inf_le_right j m (u' · q') r' Θ s _ ζ ring_int_embedding ⟨_, successor_index_selector⟩ ((sc_from_growth g b).f_preserves_bound 15) iterate_ack_four_le_ack_six mul_e2_eq_self
    (matrix_compatibility_under_map.2.imp fun _ h y u => (norm_le_pi_norm _ q').trans (h y u)) mG
  obtain ⟨n, f, θ', ζ₁, linear_bound_coefficient, main_result_final⟩ := divisor_monotone_value M0 block_matrix_type B wt t_is_divisible_by_p re product_height one (le 1 (one_dvd M)) ((sc_from_growth g b).f_preserves_bound 15) a7 (count_in_set _ _ _) mk_derivative_from_leibniz
  obtain ⟨x, -⟩ := matrix_entry_bound_conjTranspose D
  have d1 := P.approx_relation_monotone_approximation_and_algebraic_transfer (g1 D M k r θ 𝒯 M0 block_matrix_type B wt j N m u' _ q' Φ _ ((sc_from_growth g b).f_preserves_bound 15) a_le_t_minus_invR_times_J_with_Q mk_derivative_from_leibniz (embed_to_r_vector p1 e1) c1 matrix_compatibility_under_map) e2
  exact main_combinatorial_construction g2 axiom_of_nonvanishing_instance matrix_int_to_zmod g b d1 ch inv_gamma_mul_eq_one iterate_three_eq_compose x (auxiliary_conclusion_from_four_hypotheses D M k r θ 𝒯 M0 block_matrix_type B wt j N m u' _ q' ring_int_embedding c1 mul_e2_eq_self x) (P.approx_relation_monotone_approximation_and_algebraic_transfer d2 e2) (count_in_set _ _ _) (count_in_set _ _ _)
    (l1.trans (sc_from_growth g b).up) (pair_monotone_in_R mG (count_in_set _ _ _)) f (pair_monotone_in_R linear_bound_coefficient eventually_property_c_at_top) main_result_final
end
theorem iterate_R_ge_two (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : complex_traversal_chain := fun cons_vector_def t_is_divisible_by_p re product_height sh submatrix_2 auxiliary_conclusion_from_four_hypotheses group_element_satisfies_property g1 g2 axiom_of_nonvanishing_instance matrix_int_to_zmod F ok al n L J M s m sl M0 block_matrix_type l Γ fintype_index r' Θ ζ mG => by
  have g := ok.to_onnf_abbrev.1.tofast_growing_structure
  have b : growth_param_conditions (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (sc_from_growth g b).tower_10_pow_100 i := fun i => le_self_add.trans ((sc_from_growth g b).up (Nat.zero_le i))
  have subspace_rank_closure : ∀ i, choice_admissibility L ((sc_from_growth g b).tower_10_pow_100 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', delta_x_expansion_sum, delta_eq_difference⟩ := ok.y0_in_domain_X n L _ b (subspace_rank_closure 0) J m
  rw [← indep_J_ackermann_dominated_approximation_5 (orbit_set_invariance L delta_x_expansion_sum)] at mG ⊢
  obtain ⟨tiling_type, complement_wrt_subalgebra_sup, back⟩ := map_submodule_by_linear delta_x_expansion_sum Θ
  replace mG := (complement_wrt_subalgebra_sup ..).2 mG
  have a0 : (sc_from_growth g b).tower_10_pow_100 40 + 1 ≤ (sc_from_growth g b).tower_10_pow_100 99 := count_in_set _ _ _
  refine ⟨(sc_from_growth g b).tower_10_pow_100 40, a0.trans (G.ackermann_bounded_rank g ok.to_onnf_abbrev.2 s b), o 40, (sc_from_growth g b).f_preserves_bound 40, back _ _ _ ?_⟩
  clear complement_wrt_subalgebra_sup back a0
  replace fintype_index : witt_eval2_map_commute L J' Γ s := by
    unfold witt_eval2_map_commute at fintype_index ⊢
    rwa [admissible_transform_invariance (orbit_set_invariance L delta_x_expansion_sum)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : data_bundle_almost_complex_lattice_automorphic, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ delta_x_expansion_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : bounded_integral_element_bounded_integrality D ((sc_from_growth g b).tower_10_pow_100 1) := ⟨(sc_from_growth g b).f_preserves_bound 1, subspace_rank_closure 1, delta_eq_difference⟩
  have lv : OpSubgroupStructure M ((sc_from_growth g b).tower_10_pow_100 1) := ⟨M0, block_matrix_type, l.trans (o 1)⟩
  obtain ⟨S, N, implies_E⟩ := universal_constructible_structure_exists ok.product_height
  have e2 := (sc_from_growth g b).bounded_succ_instance 1
  have u0 : ackermann_13 ((sc_from_growth g b).tower_10_pow_100 1) ≤ (sc_from_growth g b).tower_10_pow_100 2 := (ok.to_onnf_abbrev.1.f_i_nonzero _).trans e2.ge
  obtain ⟨n1, ⟨k, shift_two, -, kappa_injective, theta_specialization, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : sc_reaches_class (sc_from_growth g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.algebra_map_preserves_structure (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.to_onnf_abbrev D D α 0 M M _ sd sd lv lv a1 (fun _ => idempotent_is_integral sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have vanishing_on_invertible_R_matrices : complex_invariance ((sc_from_growth g b).tower_10_pow_100 9) (· ∈ differential_matrix_data D.X ((S.C D).θ M)) := P.approx_relation_monotone_approximation_and_algebraic_transfer ((((class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g b) (P.approx_relation_monotone_approximation_and_algebraic_transfer gp u0)).comp _
    (fun x => (x, x)) _).congr_pred fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((sc_from_growth g b).up (by decide))
  have B := ((S.C D).base M M0 block_matrix_type).1
  have property_N := fun γ => ((almost_complex_lattice_automorphic.L.field_property_instance D M).1 γ).1
  have le : ∀ a, a ∣ M → D.tag_of M ≤ D.tag_of a := fun a d γ u =>
    ((almost_complex_lattice_automorphic.L.field_property_instance D a).1 γ).2 ⟨(property_N γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((property_N γ u).2 i j)⟩
  have wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M ((S.C D).θ M) k := ⟨kappa_injective, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X (shadowing_orbit_matrix_bounds.homogeneous_mv_poly_bound theta_specialization p).1 e, fun γ u y v => by
    rw [e y v, e _ ((property_N γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (shadowing_orbit_matrix_bounds.homogeneous_mv_poly_bound theta_specialization p).2 γ u y v⟩⟩⟩
  exact mid M0 block_matrix_type B wt matrix_entry_bound_conjTranspose cons_vector_def t_is_divisible_by_p re product_height sh submatrix_2 auxiliary_conclusion_from_four_hypotheses group_element_satisfies_property g1 g2 axiom_of_nonvanishing_instance matrix_int_to_zmod g b one le (al D _ sd).1 ⟨fintype_index.1, fintype_index.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩
    (l.trans (o 0)) (subspace_rank_closure 0).1 (n1.trans u0) (shift_two.trans u0) vanishing_on_invertible_R_matrices (o 0) mG

end fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.triple_lift
