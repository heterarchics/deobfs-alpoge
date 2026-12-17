import Proofs.killing_form_commutativity
import Proofs.special_element_closure

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.matrix_degree_bounded (multiplier_structure transpose_2 admissible_moduli transcendental_witness has_good_index matrix_inverse_data multiplicative_submultiplicative chain_and_tails_property mellin_transform_zeta)
variable {T : structure_equiv_lift} {D D' E : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m m' : T.main_structure_graded_algebra_evaluation_complex} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}

theorem valuation_unit_scaling_power_series_valuation_galois (a : m.triplet_structure V x) {t : ℂˣ} (u : V.valuation (t.1 - 1) < 1) : m.congruent_mod_n V A (t • x) x := ⟨a.lift_mul_invariance (coprime_val_eq_one V u), a, fun f b => by
  have k : ∀ j : ℕ, V.valuation (t.1 ^ j - 1) < 1 := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ]; exact valuation_product_near_one_valuation_galois_descent V i u
  have e := graded_map_eval_spec f x 1
  rw [one_smul] at e
  rw [← e, ← graded_map_eval_spec, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [← mul_sub, map_mul, Units.val_one, one_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (ev_maps_into_valuation a.1 (coeff_in_bounded_ideal b j))) zero_le (k j)⟩
theorem relation_group_action_transfer (le : A ≤ m.Γ) (a : g ∈ m.Γ) {s s' : ℂˣ} (c : m.congruent_mod_n V A (s • g • x) (s' • x)) : m.congruent_mod_n V A (g • s' • x) (s' • x) := by
  rw [show s • g • x = (s * s'⁻¹) • g • s' • x by rw [T.mapped_G_satisfies_condition, mul_smul, inv_smul_smul]] at c
  obtain ⟨_, k, u⟩ := (membership_char_equivalence.1 c.2.1).2
  obtain ⟨i, r⟩ := support_function_set k
  have e := c.2.2 _ (m.integral_closure_top_le_B le (m.z_in_A_V_K V i))
  rw [ev_smul_eq_mul_valuation_integral_closure_galois (s * s'⁻¹), ev_rho_action_identity a, ← sub_one_mul, map_mul, u i r, mul_one] at e
  exact ⟨c.2.1.smul a, c.2.1, fun f b => by
    simpa only [sub_sub_sub_cancel_left] using Valuation.map_sub_lt _ (c.2.2 f b) ((valuation_unit_scaling_power_series_valuation_galois (c.2.1.smul a) e).2.2 f b)⟩
theorem conjugation_preserves_relation_power_series_valuation_galois (i : m.matroid_isomorphism V m' g) (matrix_conjugate : ∀ a ∈ A, g * a * g⁻¹ ∈ A') (c : m.congruent_mod_n V A x x') : m'.congruent_mod_n V A' (g • x) (g • x') :=
  ⟨(i.2 x).2 c.1, (i.2 x').2 c.2.1, fun f b => by
    have := c.2.2 (T.ρ g⁻¹ f) (m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun a r => by
      rw [← rho_mul_graded_algebra_evaluation_complex, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_graded_algebra_evaluation_complex, (m'.mem_B_iff_mem_Galois_and_integral.1 b).1 _ (matrix_conjugate a r)], (m.mem_B_iff_mem_Galois_and_integral.1 ((i.1 _).1 (by
        rw [rho_inv]; exact m'.mem_B_iff_mem_Galois_and_integral.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], (m'.mem_B_iff_mem_Galois_and_integral.1 b).2⟩))).2⟩)
    rwa [rho_ev_commute, rho_ev_commute, inv_inv] at this⟩
theorem unit_for {α : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ} {γ : gl_int D.n} (h : multiplier_structure D D' d α) (a : γ ∈ D.tag_of (M * d ^ 2)) :
    ∃ γ' ∈ D'.tag_of M, α * map_int_to_rat γ.1 = map_int_to_rat γ'.1 * α := by
  obtain ⟨β, k, matrix_right_inverse, matrix_left_inverse⟩ := scaled_hom_has_inverse h
  obtain ⟨A, eA⟩ := scaled_hom_integer_matrix_exists h
  obtain ⟨B, eB⟩ := scaled_hom_integer_matrix_exists k
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using unit_in_set_implies_coprime a
  have e0 : map_int_to_rat γ.1 = 1 + ((M : ℚ) * d ^ 2) • map_int_to_rat (of Z) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds i j)
    by_cases c : i = j <;> simp [c, one_apply] at this ⊢ <;> linear_combination this
  have e : map_int_to_rat (1 + (M : ℤ) • (A * (of Z * B))) = α * (map_int_to_rat γ.1 * β) := by
    rw [map_add_compat, map_preserves_one_power_series_valuation_galois, map_smul_compat_power_series_valuation_galois, Int.cast_natCast, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, eA, eB, e0]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, matrix_left_inverse, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  obtain ⟨γ', b, c⟩ := lift_to_set_member (M := M) (e ▸ scaled_hom_implies_lattice_hom (mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 k (set_member_has_divisor a).choose_spec).choose_spec h).choose_spec)
    fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl
  exact ⟨γ', b, by rw [c, e, Matrix.mul_assoc, Matrix.mul_assoc, matrix_right_inverse, Matrix.mul_one]⟩
theorem conjugation_from_matrix_factorization {α : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ} {β : algebraic_structure_data_centralizer_adjoin_approximation E.n D.n ℚ} {δ : algebraic_structure_data_centralizer_adjoin_approximation E.n D'.n ℚ} (h : β * o.mat g = δ * α) (k : multiplier_structure D' E d δ)
    (l : filtration_pair o α (M * d ^ 2) A) (l' : filtration_pair o β M A') : ∀ a ∈ A, g * a * g⁻¹ ∈ A' := fun a r => by
  obtain ⟨γ, b, e⟩ := (l a).1 r
  obtain ⟨γ', b', e'⟩ := unit_for k b
  refine (l' _).2 ⟨γ', b', ?_⟩
  rw [map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc δ, e, ← Matrix.mul_assoc δ, e', Matrix.mul_assoc _ δ,
    ← h, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
theorem trivial_consequence_F (c2 : F.main_rank_bound) : trivial_stabilizer_condition := fun _ _ a _ b => galois_descent_framework.special_element_closure_congruence.of_card_le_r c2 a b

theorem all_functions_satisfy_property : prop_hypothesis_chain_d := by
  classical
  intro property_N field_special_element_in_closure p_lifts_to_ring inverse_determinant_scalar sg fr ta bv h2 commutator_x k_leq_R_bound monomial_to_poly trace_zero_sl2_subalgebra valuation_prime_not_dvd dl S D D'
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ D D' : data_bundle_almost_complex_lattice_automorphic, holds_for_all_large_primes_def fun p V => ∀ h d α y, multiplier_structure D D' d α → polynomial_data_structure (S.C D) y → has_good_index (p := p) ⟨V, h⟩ (S.C D) y →
      has_good_index (p := p) ⟨V, h⟩ (S.C D') (transpose_2 α y) := fun D D' => by
    obtain ⟨Q, q, k⟩ := dl D' (S.C D')
    refine predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (valuation_prime_not_dvd D (S.C D)) (predicate_conjunction_power_series_valuation_galois k (constant_positive_in_set D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have two_pow_le_ack_three := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ theta_ratio_finset (S.C D) (3 * d ^ 2) y)) _ (transfer_property_under_alpha property_N monomial_to_poly e q (Finset.mem_insert_self _ _)
      (property_monotone_finset (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := existence_galois_fixed_sequence property_N two_pow_le_ack_three (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact relation_M_transitive (same_relation_implies_coprime_ratio p_lifts_to_ring n' n two_pow_le_ack_three) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, multiplier_structure D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : transcendental_witness p) {N}, hypothesis_structure_nonzero_weights m v.V p →
      N ∈ admissible_moduli D'.n p → 3 ∣ N → ∃ A, filtration_pair o α N A ∧ m.OpSubgroupStructure A ∧ m.frame_structure_pade_approximation_main v.V A ∧ ∀ x x', multiplicative_submultiplicative v C N 0 (scaled_y0 o α x) (scaled_y0 o α x') ↔
        ∃ s s' : ℂˣ, m.congruent_mod_n v.V A (s • x) (s' • x') := fun h is p v N h_mu_property al t =>
    let ⟨A, a, b, c⟩ := (commutator_x _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ h_mu_property A b (c p h_mu_property.1 al)
    ⟨A, a, b, e, k_leq_R_bound _ _ _ _ _ _ _ h is p v N A h_mu_property al.1 t a e⟩
  have t1 : holds_for_all_large_primes_def fun p V => ∀ h, ∀ M ∈ admissible_moduli D.n p, chain_and_tails_property (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, is⟩ := sub_fin_succ inverse_determinant_scalar (S.C D)
    obtain ⟨c1, -, abs_le_one_cases, -⟩ := commutator_x T D D o 1 _ m (from_membership D) is
    refine predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (sg T m o.can.1) (constant_positive_in_set D.n three_pos)) fun p V _ _ ⟨h_mu_property, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (from_membership D) is ⟨V, h⟩ h_mu_property a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.tag_of g).symm
    obtain ⟨A, l, n, etale_and_subring, k⟩ := lv (from_membership D) is ⟨V, h⟩ h_mu_property (set_closed_under_mul_representation_galois_scaled_hom a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, matrix_degree_bounded.le_pow_base_bound (map_int_to_rat γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p h_mu_property A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.tag_of g).1 a
      exact ⟨γ, b, sigma_mu_in_BX e x ▸ (k _ _).2 ⟨s, s', T.mapped_G_satisfies_condition g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := abs_le_one_cases _ _ (set_member_has_divisor a).choose_spec
      have b := (is.tag_of g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((sigma_mu_in_BX e x).symm ▸ sp)
      exact gamma_membership_divisibility_set l e ((fr T m V p h_mu_property A).1 n.op n.le etale_and_subring g b _ (relation_group_action_transfer n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : holds_for_all_large_primes_def fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → has_good_index (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, q, k⟩ := dl D (S.C D)
    exact predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois k (constant_positive_in_set D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := trace_zero_sl2_subalgebra D (S.C D) y p ⟨V, h⟩ (((field_special_element_in_closure D).2.1 y i).2 z) hp; a h s y (u Q b)
  have sum_bounded_by_next_growth : holds_for_all_large_primes_def fun p V => ∀ h d α, multiplier_structure D D' d α → (∀ y, has_good_index (p := p) ⟨V, h⟩ (S.C D) y → has_good_index (p := p) ⟨V, h⟩ (S.C D') (transpose_2 α y)) ∧
      ∀ M ∈ admissible_moduli D.n p, d ∈ admissible_moduli D.n p → ∀ y y', multiplicative_submultiplicative (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        multiplicative_submultiplicative (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (transpose_2 α y) (transpose_2 α y') := by
    by_cases ex : ∃ α d, multiplier_structure D D' d α
    swap
    · exact universal_implies_predicate fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : data_bundle_almost_complex_lattice_automorphic, algebraic_structure_data_centralizer_adjoin_approximation E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := inverse_determinant_scalar D 2 (fun i => (P i).1) (fun i => S.C _) (fun i => (P i).2) (fun _ => 3) two_pos
      (Fin.forall_fin_two.2 ⟨⟨from_membership D, three_pos, dvd_rfl⟩, h₀, three_pos, dvd_rfl⟩)
    obtain ⟨m, is⟩ : ∃ m, Is o 1 (S.C D) 3 m := k 0
    obtain ⟨m', is'⟩ : ∃ m, Is o α₀ (S.C D') 3 m := k 1
    clear k P
    obtain ⟨c1, c2, -⟩ := commutator_x T D D o 1 _ m (from_membership D) is
    obtain ⟨-, s2_computable, -⟩ := commutator_x T D D' o α₀ _ m' h₀ is'
    refine predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (sg T m o.can.1) (sg T m' o.can.1)) (predicate_conjunction_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (extract_witness_from_existential_bounded_field_degree_framework D D') (extract_witness_from_existential_bounded_field_degree_framework D' D)) (constant_positive_in_set D.n three_pos)))
      fun p V _ _ ⟨⟨h_mu_property, derivation_valuation_product_estimate⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := scaled_hom_has_inverse h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := scaled_hom_has_inverse k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (mul_integral_extension_automorphism_3 k k₀)
    have e1 : α₀ * o.mat g = α * (1 : sq_matrix D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : sq_matrix D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g h_mu_property fun x r a => ((s2_computable _).2.2.2 p ⟨V, h⟩).2 ((equiv_relation_under_group_action e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ derivation_valuation_product_estimate fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((equiv_relation_under_group_action e2 x).symm ▸ f' h d β _ k' ((s2_computable x).2.1 r)
      (((s2_computable x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.triplet_structure V (s • x)) ↔ ∃ s : ℂˣ, m'.triplet_structure V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.mapped_G_satisfies_condition g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.mapped_G_satisfies_condition, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact equiv_relation_under_group_action e1 x ▸ ((s2_computable _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (scaled_hom_implies_lattice_hom k).2.1
    obtain ⟨A, l, n1, etale_and_subring, i_two_ge_one⟩ := lv (from_membership D) is ⟨V, h⟩ h_mu_property (set_closed_under_mul_representation_galois_scaled_hom (set_closed_under_mul_representation_galois_scaled_hom a3 al) (set_closed_under_pow ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', shift_two, -, inv_gamma_mul_eq_one⟩ := lv h₀ is' ⟨V, h⟩ derivation_valuation_product_estimate (n ▸ set_closed_under_mul_representation_galois_scaled_hom a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', degree_triple, et', -⟩ := lv h₀ is' ⟨V, h⟩ derivation_valuation_product_estimate (n ▸ set_closed_under_mul_representation_galois_scaled_hom a3 (set_closed_under_pow ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (i_two_ge_one x x').1 sp
    rw [← equiv_relation_under_group_action e1, ← equiv_relation_under_group_action e1]
    refine (inv_gamma_mul_eq_one _ _).2 ⟨s, s', ?_⟩
    rw [← T.mapped_G_satisfies_condition, ← T.mapped_G_satisfies_condition]
    exact conjugation_preserves_relation_power_series_valuation_galois (h2 T m m' V p g A B o.can.1 h_mu_property derivation_valuation_product_estimate n1.le degree_triple.le etale_and_subring et' (fun a r => shift_two.le (conjugation_from_matrix_factorization e1 k l l' a r))
      (by simpa only [inv_inv] using conjugation_from_matrix_factorization e2 k' l'' is.tag_of) q) (conjugation_from_matrix_factorization e1 k l l') c
  obtain ⟨N, a, b⟩ := predicate_conjunction_power_series_valuation_galois t1 (predicate_conjunction_power_series_valuation_galois t2 sum_bounded_by_next_growth)
  refine ⟨N, a, fun p hp n v => ?_⟩
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := b p hp n v.V v.lt
  exact ⟨fun M al => ⟨bound_iterated v.lt M al, fun d ad α y y' k => (card_le_two_pow_T v.lt d α k).2 M al ad y y'⟩, fun d α y k => (card_le_two_pow_T v.lt d α k).1 y, k_leq_R_bound v.lt⟩

end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
