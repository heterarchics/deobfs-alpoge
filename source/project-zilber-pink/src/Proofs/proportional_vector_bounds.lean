import Proofs.ackermann_tower_properties
import Proofs.ackermann_valuation_transfer
import Proofs.bounded_lattice_approximation_2
import Proofs.congruence_subgroup_action

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.Z.field_extension_existence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.H fast_growing_bounds_algebraic.K
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
section
variable {b r r' r'' : ℕ} (B : growth_param_conditions b) (h : r ≤ b) (h' : r' ≤ b) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : complex_invariance b G)
include B h h' g
theorem D1_lt_d (c : Fin r') : complex_invariance (A 1 b) fun u : Fin r' → ℂ => ∃ v, G (v, u) ∧ u c = 1 := by
  have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨h⟩
  have : sc_reaches_class (iterated_ack_right_bound B) r' 0 := ⟨h'⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) g).comp
  exact valuation_bound_implies_coverage B
theorem two_pow_d_le_D (h'' : r'' ≤ b) {G' : (Fin r → ℂ) × (Fin r'' → ℂ) → Prop} (g' : complex_invariance b G') (i j : Fin r'') :
    complex_invariance (A 1 b) fun p : (Fin r' → ℂ) × ℂ => ∃ v w, G (v, p.1) ∧ G' (v, w) ∧ (w j = 0 → p.2 = 0) ∧ (¬ w j = 0 → p.2 * w j = w i) := by
  have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨h⟩
  have : sc_reaches_class (iterated_ack_right_bound B) r' 0 := ⟨h'⟩
  have : sc_reaches_class (iterated_ack_right_bound B) r'' 0 := ⟨h''⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) g).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) g').comp
  exact valuation_bound_implies_coverage B
theorem option_indexed_height_bound {G' : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (g' : complex_invariance b G') (c₀ : Fin r) (c : Fin r') (T : Finset (Fin r')) :
    invariant_under_equivalence valuation_subring_relation (A 1 b) fun O (_ : Unit) => ¬ ∃ u v w, G (v, u) ∧ G' (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧ u c = 1 ∧ (∀ i, u i ∈ O.1) ∧
      ¬ O.1.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O.1 ∧ O.1.valuation (w i - v i) < 1 := by
  have : sc_reaches_class (iterated_ack_right_bound B) r 0 := ⟨h⟩
  have : sc_reaches_class (iterated_ack_right_bound B) r' 0 := ⟨h'⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) g).matrix_map_subtype.comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound B) g').matrix_map_subtype.comp
  exact valuation_bound_implies_coverage B
end
variable {κ : Type} {x y z : κ → ℂ} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {b M a : ℕ} {𝒜 : Fin (a + 1) → sq_matrix D.n ℚ}
theorem scaled_y0 : valid_params_probabilistic_independence_bounds x z → valid_params_probabilistic_independence_bounds y z → valid_params_probabilistic_independence_bounds x y := fun ⟨s, p, e⟩ ⟨t, q, e'⟩ =>
  ⟨t⁻¹ * s, mul_ne_zero (inv_ne_zero q) p, by rw [mul_smul, ← e, e', inv_smul_smul₀ q]⟩
theorem probability_x (x : κ → ℂ) : valid_params_probabilistic_independence_bounds x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem prime_span_is_prime (h : valid_params_probabilistic_independence_bounds x y) (i j : κ) : y i / y j = x i / x j := by
  obtain ⟨s, p, rfl⟩ := h; exact mul_div_mul_left _ _ p
theorem sum_of_coefficients {c : κ} (n : x c ≠ 0) : valid_params_probabilistic_independence_bounds x fun i => x i / x c := ⟨_, inv_ne_zero n, funext fun _ => div_eq_inv_mul _ _⟩
theorem poly_q_is (h : valid_params_probabilistic_independence_bounds x y) {c : κ} (e : y c = 1) : x c ≠ 0 ∧ (fun i => x i / x c) = y :=
  ⟨let ⟨_, _, q⟩ := h; right_ne_zero_of_mul_eq_one ((congrFun q c).symm.trans e), funext fun i => by rw [← prime_span_is_prime h, e, div_one]⟩
theorem local_transfer (y : vec_2 D.n ℝ) : map_submodule_by_linear D 1 y = y := by simp [map_submodule_by_linear]
theorem gamma_compatibility (γ : gl_int D.n) (y : vec_2 D.n ℝ) : map_submodule_by_linear D (int_vec_to_rat γ) y = multiplicative_action_instance γ y := congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) y
variable (l : algebraic_independence_data_independence_tower C b M 𝒜)
include l
theorem m_divisible_by_three : 3 ∣ M := l.lv.1.2.1.elim fun _ h => (dvd_mul_right _ _).trans h.1
theorem g_at_base : complex_invariance b (theta_pair_proportional_vectors C M 3 1) := l.lv.2 ▸ l.relation_monotone_zero_level.1 0
theorem up {v u} (h : theta_pair_proportional_vectors C M 3 1 (v, u)) {p} (m : p ∈ D.X) (e : valid_params_probabilistic_independence_bounds (C.θ M p) v) : valid_params_probabilistic_independence_bounds (C.θ 3 p) u := by
  obtain ⟨q, n, s, t⟩ := h
  rw [local_transfer] at t
  exact scaled_y0 (((C.base 3 three_pos dvd_rfl).1.sep _ m _ n).2 ((((C.base M l.lv.1.1 (m_divisible_by_three l)).1.sep _ m _ n).1 (scaled_y0 e s)).imp fun _ =>
    And.imp_left fun k => transfer_structure_congruence.set_antitone_in_M (m_divisible_by_three l) k)) (scaled_y0 (probability_x _) t)
theorem scaling_factor_existence (B : growth_param_conditions b) {M' α} (s : C.r M' ≤ b) (g : complex_invariance b (theta_pair_proportional_vectors C M M' α)) {p} (m : p ∈ D.X) {c} (n : C.θ 3 p c ≠ 0) (i j) :
    triangular_group_structure ℂ (A 7 b) (proportional_entries_from (C.θ 3) c p) (proportional_entries_from (C.θ M') j (map_submodule_by_linear D α p) i) := by
  have := l.sz.1
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (gl_int D.n) := Units.val_injective.countable
  refine rank_le_dim ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance (Fin (C.r 3) → ℂ) ℂ _ (delta_pow_lower_bound B (bound_A_monotone 1 b)) (le_trans (by simp [to_lex_ordering, derivation_basis_structure.ι]; omega) (bound_A_monotone 1 b)) (P.iterate_R_ge_two (delta_pow_lower_bound B (bound_A_monotone 1 b)) (k := 1))
    _ (two_pow_d_le_D B (by omega) (by omega) (g_at_base l) s g i j) () _ _ ⟨_, _, ⟨p, m, probability_x _, (local_transfer p).symm ▸ sum_of_coefficients n⟩, ⟨p, m, probability_x _, probability_x _⟩, fun z => by simp [proportional_entries_from, z],
      div_mul_cancel₀ _⟩).2 ((Set.countable_range fun γ => proportional_entries_from (C.θ M') j (map_submodule_by_linear D α (multiplicative_action_instance γ p)) i).mono ?_)).1 ((tower_additivity 2 1 b).trans_le (ackermann_level_ordering (by omega) b))
  rintro t ⟨v, w, k, ⟨q, o, e, e'⟩, z, z'⟩
  obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ m _ o).1 (scaled_y0 (sum_of_coefficients n) (up l k o e))
  refine ⟨γ, (prime_span_is_prime e' i j).symm.trans ?_⟩
  by_cases y : w j = 0
  · exact (div_eq_zero_iff.2 (.inr y)).trans (z y).symm
  · exact (div_eq_iff y).2 (z' y).symm
omit l
theorem group_property_G : bounded_le_260_statement := fun D C b M a 𝒜 B l c => by
  have := l.sz.1
  refine ⟨tower_pred_monotone ?_ (ackermann_level_ordering (j := 1) (by omega) b), fun p m n c₀ => Sum.forall.2 ⟨fun i => ?_, fun j => scaling_factor_existence l B (by omega) (l.relation_monotone_zero_level.1 j.1) m n _ _⟩⟩
  · convert D1_lt_d B (by omega) (by omega) (g_at_base l) c using 3 with u
    exact ⟨fun ⟨p, m, n, e⟩ => e ▸ ⟨_, ⟨p, m, probability_x _, (local_transfer p).symm ▸ sum_of_coefficients n⟩, div_self n⟩, fun ⟨_, ⟨p, m, _, t⟩, e⟩ => ⟨p, m, poly_q_is (local_transfer p ▸ t) e⟩⟩
  · have := scaling_factor_existence l B (by omega) (l.relation_monotone_zero_level.2 1 (one_mem _)) m n i c₀
    rwa [gamma_compatibility, bounded_lattice_approximation.gl_rep_one] at this
theorem index_to_variable (N n : ℕ) (p0 : 0 < N) : ∃ p : ℕ, p.Prime ∧ n < p ∧ ∃ O : ValuationSubring ℂ, O.valuation p < 1 ∧ O.valuation N = 1 := by
  obtain ⟨p, k, q⟩ := Nat.exists_infinite_primes (N + n + 1)
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨⟨_, t, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    exact (Nat.prime_iff_prime_int.1 q).not_unit (.of_mul_eq_one t (Int.cast_injective (α := ℂ) (by simpa using congrArg Subtype.val e)))
  have v : O.valuation p < 1 := O.mem_nonunits_iff.1 (one_le_two_pow_nat ⟨p, Ideal.mem_span_singleton_self _, map_natCast _ p⟩)
  refine ⟨p, q, by omega, O, v, ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_of_not_lt fun t => ?_⟩
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_lt_prime p0.ne' (by omega) q)
  have i := fun (u : ℤ) (x : ℂ) (h : O.valuation x < 1) => (map_mul O.valuation (u : ℂ) x).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (intCast_mem O u)) zero_le h)
  exact (O.valuation.map_add_lt (i u _ v) (i w _ t)).ne (by rw [show (u * p + w * N : ℂ) = 1 by exact_mod_cast e, map_one])
theorem char_p_lifting (fr : odd_prime_quadratic_form_condition) : valuation_transfer_property_independence_tower := fun D C b M a 𝒜 B l p q k O o x m γ t c₀ nb n n' z => by_contra fun f => by
  have := l.sz.1
  obtain ⟨N, p0, fr⟩ := fr D C M l.lv.1.1 (m_divisible_by_three l)
  obtain ⟨j, ring_int_embedding⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨c, -, max_bound_bounded_arithmetic_instances_3_2⟩ := Finset.univ.exists_max_image (fun i => O.valuation (C.θ 3 x i)) ⟨j, Finset.mem_univ j⟩
  have c0 : C.θ 3 x c ≠ 0 := fun e => ring_int_embedding (by simpa [e] using max_bound_bounded_arithmetic_instances_3_2 j (Finset.mem_univ j))
  have c1 : ∀ i, C.θ 3 x i / C.θ 3 x c ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 i (Finset.mem_univ i)) zero_le
  refine nb ⟨c, c1, c0, fun T s => by_contra fun u => holds_free_lattice_evaluation.v_invariant_under_proj _ (fun O _ => ¬ ∃ u v w, theta_pair_proportional_vectors C M 3 1 (v, u) ∧ theta_pair_proportional_vectors C M M (int_vec_to_rat γ) (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧
    u c = 1 ∧ (∀ i, u i ∈ O) ∧ ¬ O.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O ∧ O.valuation (w i - v i) < 1) (delta_pow_lower_bound B (bound_A_monotone 1 b)) (option_indexed_height_bound B (by omega) (by omega) (g_at_base l) (l.relation_monotone_zero_level.2 γ t) c₀ c T)
    (fun n => ?_) p q ((ackermann_level_ordering (by omega) b).trans_lt k) O o ⟨_, _, _, ⟨x, m, sum_of_coefficients n, (local_transfer x).symm ▸ sum_of_coefficients c0⟩, ⟨x, m, sum_of_coefficients n, (gamma_compatibility γ x).symm ▸ sum_of_coefficients n'⟩,
      div_self n, div_self n', div_self c0, c1, u, z⟩⟩
  obtain ⟨p, q, k, O, o, o'⟩ := index_to_variable N n p0
  refine ⟨p, q, k, O, o, fun ⟨u, v, w, g', ⟨x, m, e, e'⟩, v1, w_of_EE_identity, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, z⟩ => ?_⟩
  rw [gamma_compatibility] at e'
  have g := up l g' m e
  obtain ⟨n, rfl⟩ := poly_q_is e v1
  obtain ⟨n', rfl⟩ := poly_q_is e' w_of_EE_identity
  refine f (fr x m γ t O c₀ o' (fun ⟨d, d1, d2, d3⟩ => triple_product_of_t_minus_one_is_zero (lt_of_le_of_lt ?_ (d3 T s))) n n' z)
  simp only [map_prod, ← prime_span_is_prime g, map_div₀]
  have d0 : u d ≠ 0 := let ⟨_, s, e⟩ := g; (congrFun e d).trans_ne (mul_ne_zero s d2)
  exact Finset.prod_le_prod' fun i _ => (le_div_iff₀ (O.valuation.pos_iff.2 d0)).2 (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (double_submodule_via_product d)))
end fast_growing_bounds_algebraic.Z.field_extension_existence
