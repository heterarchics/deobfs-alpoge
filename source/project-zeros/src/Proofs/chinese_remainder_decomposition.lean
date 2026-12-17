module

public import Proofs.crt_dmodule_decomposition

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace spectral_character_approximation.chinese_remainder_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem repr_nat_mul (N : ℕ) (y : 𝓞 L) (j : D) : b.repr ((N : 𝓞 L) * y) j = (N : ℤ) * b.repr y j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem equiv_map_composition (G : field_data_structure_field_valuation_galois b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (a : vec_mod_q D ((G.q₀ : ℕ) ^ G.n)) (h : vec_mod_q D M') :
    crt_dmodule_decomposition.chinese_remainder_decomposition_equiv G M' hM (a, h) =
      basis_repr_to_zmod b (G.M 0) (lift_vec_to_O b a + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * lift_vec_to_O b h) := by
  funext j
  rw [crt_dmodule_decomposition.chinese_remainder_decomposition_equiv, crt_zmod_equivalence.finprod_crt_equiv_apply]
  have e : ((G.q₀ : ℕ) ^ G.n : 𝓞 L) = (((G.q₀ : ℕ) ^ G.n : ℕ) : 𝓞 L) := by push_cast; rfl
  simp only [basis_repr_to_zmod, e, map_add, Finsupp.add_apply, repr_nat_mul, basis_repr_rounding]
  push_cast
  rfl

theorem equiv_symm_zmod_cast (G : field_data_structure_field_valuation_galois b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (y : vec_mod_q D (G.M 0)) (j : D) :
    ((crt_dmodule_decomposition.chinese_remainder_decomposition_equiv G M' hM).symm y).1 j =
      ZMod.castHom (hM ▸ dvd_mul_right _ _ : (G.q₀ : ℕ) ^ G.n ∣ G.M 0) _ (y j) := by
  set p := (crt_dmodule_decomposition.chinese_remainder_decomposition_equiv G M' hM).symm y
  have hy : y = crt_dmodule_decomposition.chinese_remainder_decomposition_equiv G M' hM p := (Equiv.apply_symm_apply _ y).symm
  rw [hy, crt_dmodule_decomposition.chinese_remainder_decomposition_equiv, crt_zmod_equivalence.finprod_crt_equiv_apply, map_natCast, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem uniform_pi_factorization (G : field_data_structure_field_valuation_galois b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    ∃ B : ℕ, (G.q₀ : ℕ) ^ G.n ∣ B ∧ G.reversed_polynomial_eval = (B : 𝓞 L) := by
  refine ⟨∑ k ∈ Finset.range G.n, G.s ^ k * (G.q₀ : ℕ) ^ (G.n - k), Finset.dvd_sum fun k hk => ?_, ?_⟩
  · have hk : k ≤ G.n := (Finset.mem_range.1 hk).le
    have h1 : (G.q₀ : ℕ) ^ k ∣ G.s ^ k := by
      rw [field_data_structure_field_valuation_galois.s, ← pow_mul]
      exact Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left k (by have := G.e_at_least_one; omega))
    have h2 : (G.q₀ : ℕ) ^ G.n = (G.q₀ : ℕ) ^ k * (G.q₀ : ℕ) ^ (G.n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [h2]
    exact mul_dvd_mul_right h1 _
  · unfold field_data_structure_field_valuation_galois.reversed_polynomial_eval field_data_structure_field_valuation_galois.weighted_sum_motive
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hπ, Finset.prod_const, Nat.card_Ico]

theorem equiv_symm_top_independent (G : field_data_structure_field_valuation_galois b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M']
    [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : product_finite_type) :
    ((crt_dmodule_decomposition.chinese_remainder_decomposition_equiv G M' hM).symm (basis_representation_round_trip.top G j ω)).1 =
      ((crt_dmodule_decomposition.chinese_remainder_decomposition_equiv G M' hM).symm (basis_representation_round_trip.top G 0 ω)).1 := by
  obtain ⟨B, hB, hbe⟩ := uniform_pi_factorization G hπ
  have hS : (G.q₀ : ℕ) ^ G.n ∣ G.S :=
    Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left G.n (by have := G.e_at_least_one; omega))
  have key : ∀ i : ℕ, ∀ d : D, ((crt_dmodule_decomposition.chinese_remainder_decomposition_equiv G M' hM).symm (basis_representation_round_trip.top G i ω)).1 d =
      ((b.repr (basis_representation_round_trip.lam G ω) d : ℤ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
    intro i d
    rw [equiv_symm_zmod_cast]
    simp only [basis_representation_round_trip.top, basis_repr_to_zmod, map_intCast, hbe, map_add, Finsupp.add_apply, repr_nat_mul]
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 hB, (ZMod.natCast_eq_zero_iff _ _).2 hS]
    ring
  funext d
  rw [key j d, key 0 d]

theorem lift_family_surjective (G : field_data_structure_field_valuation_galois b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    ∃ (g : ℕ → equiv_relabeling_as_monodromy_matrix) (E : product_finite_type → vec_mod_q D ((G.q₀ : ℕ) ^ G.n)) (H : Fin 2 → product_finite_type → vec_mod_q D M'),
      (∀ j < G.N, (∀ k < G.n, loc_action (g j) (G.X k) = fun ω => add_basis_repr_to_zmod b (G.X k ω) (G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω))) ∧
        loc_action (g j) G.Z = G.polynomial_closure j) ∧
      uniform_random_variable (fun ω => (E ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, probability_x (fun ω => loc_action (g j.1) (fun ω => basis_repr_to_zmod b (G.M 0) (G.lambda_at_least_100 0 ω)) ω ≠
        basis_repr_to_zmod b (G.M 0) (lift_vec_to_O b (E ω) + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * lift_vec_to_O b (H j ω))) ≤
        2 * G.n * Fintype.card D / G.u := by
  classical
  have hg : ∀ j : ℕ, ∃ g : equiv_relabeling_as_monodromy_matrix, j < G.N →
      (∀ k < G.n, loc_action g (G.X k) = fun ω => add_basis_repr_to_zmod b (G.X k ω) (G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω))) ∧
        loc_action g G.Z = G.polynomial_closure j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := basis_representation_round_trip.field_generator_existence G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  refine ⟨g, crt_dmodule_decomposition.q0_component_projection G M' hM, fun j => crt_dmodule_decomposition.prime_component_projection G M' hM j.1,
    fun j hj => hg j hj, crt_dmodule_decomposition.satisfies_crt_lift_independence_preservation G hπ hN hn M' hM, ?_⟩
  intro j
  have hj : j.1 < G.N := by rw [hN]; exact j.2
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  have hd : (1 : ℝ) ≤ Fintype.card D := by
    have : Nonempty D := b.index_nonempty
    exact_mod_cast Fintype.card_pos
  calc probability_x (fun ω => loc_action (g j.1) (fun ω => basis_repr_to_zmod b (G.M 0) (G.lambda_at_least_100 0 ω)) ω ≠
        basis_repr_to_zmod b (G.M 0) (lift_vec_to_O b (crt_dmodule_decomposition.q0_component_projection G M' hM ω) +
          ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * lift_vec_to_O b (crt_dmodule_decomposition.prime_component_projection G M' hM j.1 ω)))
      ≤ probability_x (fun ω => ∃ k ∈ Finset.range G.n, lift_vec_to_O b (add_basis_repr_to_zmod b (G.X k ω) (G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j.1 ω))) ≠
          lift_vec_to_O b (G.X k ω) + G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j.1 ω)) := by
        refine modular_update_probability.entropy_monotone_in_event fun ω kernel_nonzero_2 => ?_
        by_contra hno
        push_neg at hno
        apply kernel_nonzero_2
        have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * lift_vec_to_O b (G.X k ((g j.1).1.symm ω)) =
            (G.s : 𝓞 L) ^ k * lift_vec_to_O b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j.1 ω) := by
          intro k hk
          have h1 : G.X k ((g j.1).1.symm ω) = add_basis_repr_to_zmod b (G.X k ω) (G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j.1 ω)) :=
            congrFun ((hg j.1 hj).1 k (Finset.mem_range.1 hk)) ω
          rw [h1, hno k hk]
          ring
        have one_point_weighted_sum_probabilistic_independence_bounds : G.Z ((g j.1).1.symm ω) = G.polynomial_closure j.1 ω := congrFun (hg j.1 hj).2 ω
        have hsum : basis_representation_round_trip.lam G ((g j.1).1.symm ω) + (G.S : 𝓞 L) * lift_vec_to_O b (G.Z ((g j.1).1.symm ω)) =
            basis_representation_round_trip.lam G ω + G.reversed_polynomial_eval * lift_vec_to_O b (G.sign_order_encard_bounds j.1 ω) + (G.S : 𝓞 L) * lift_vec_to_O b (G.polynomial_closure j.1 ω) := by
          unfold basis_representation_round_trip.lam
          rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, one_point_weighted_sum_probabilistic_independence_bounds]
          unfold field_data_structure_field_valuation_galois.reversed_polynomial_eval
          rw [Finset.sum_mul]
        show basis_repr_to_zmod b (G.M 0) (G.lambda_at_least_100 0 ((g j.1).1.symm ω)) = _
        rw [basis_representation_round_trip.g_function_zero_case G, coeff_reduction_divisor, hsum, ← equiv_map_composition G M' hM]
        have hp : (crt_dmodule_decomposition.q0_component_projection G M' hM ω, crt_dmodule_decomposition.prime_component_projection G M' hM j.1 ω) =
            (crt_dmodule_decomposition.chinese_remainder_decomposition_equiv G M' hM).symm (basis_representation_round_trip.top G j.1 ω) :=
          Prod.ext (equiv_symm_top_independent G hπ M' hM j.1 ω).symm rfl
        rw [hp, Equiv.apply_symm_apply]
        rfl
    _ ≤ ∑ k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
        (basis_representation_round_trip.outer_measure_subadditivity_finite_independence_outer_measure _ _).trans
          (Finset.sum_le_sum fun k hk => basis_representation_round_trip.measure_nonadditivity_bound G hj (Finset.mem_range.1 hk))
    _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * G.n * Fintype.card D / G.u := by
        rw [div_le_div_iff_of_pos_right hu]
        have : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
        nlinarith

end spectral_character_approximation.chinese_remainder_decomposition

end
