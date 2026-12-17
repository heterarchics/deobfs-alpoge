import Proofs.minkowski_approximation

section

open scoped NNReal
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds
open bounded_height_framework.E.diophantine_sieve_construction (inv_sq nat_ceil_pow good_set_existence)
open entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments (sequence_finset)

theorem existence_of_sieve_sequences {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ} (h : good_covering_condition_algebraic_number_theory_minkowski 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, probabilistic_independence_bounds.shift_join η l ⊆ module_map_teichmuller.support_interval p)
    (card : Λ.card * probabilistic_independence_bounds.eval_option_pl_u η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, probabilistic_independence_bounds.hi_embedding η l ≤ lam) :
    ∃ (ζ' : greedy_basis_inductive W n) (ξ : morphism_family_type W n),
      approx_congruence_structure_approximation_sandwich_bounds_2 η Λ lam ζ' (pairing_map 𝒥) ∧ full_conditions_bundle ζ' ξ (energy_sum η Λ) lam := by
  obtain ⟨ζ', ξ, weighted_sum_is_homomorphism, cont, of_target⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨weighted_sum_is_homomorphism, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((of_target E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem full_conditions_bundle.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : greedy_basis_inductive W n} {ξ index_map_x : morphism_family_type W n} (h : full_conditions_bundle ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @index_map_x = @ξ) : full_conditions_bundle ζ' index_map_x κ lam := by
  subst hζ hξ
  exact h

theorem main_sieve_construction_algebraic_number_theory_minkowski {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * inv_sq t < 1 - θ)
    (range : t ^ b ≤ J) (left_kernel_of_one_minus_eps : 2 ≤ J)
    (construct_jacket_instance : bounded_height_framework.schanuel_constants_2.sieving_main_condition d (fun p _ _ _ 𝒥 => good_covering_condition_algebraic_number_theory_minkowski (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, morphism_family_type (p := P) (A.res P) n),
      good_set_existence d b C J t (sequence_finset θ (inv_sq t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        approx_congruence_structure_approximation_sandwich_bounds_2 (inv_sq t) (sequence_finset θ (inv_sq t) (t ^ b)) (nat_ceil_pow b t) (ζ' P) (ζ P) ∧
        full_conditions_bundle (ζ' P) (ξ P) (energy_sum (inv_sq t) (sequence_finset θ (inv_sq t) (t ^ b))) (nat_ceil_pow b t) := by
  set Λ := sequence_finset θ (inv_sq t) (t ^ b)
  obtain ⟨hη, eta_bound⟩ := bounded_height_framework.E.diophantine_sieve_construction.inv_sq_bounds ht
  have hL : 0 < t ^ b := by positivity
  have hmem := growth_sequence_moments.finset_element_bounds h0 h1 hη eta_bound hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := construct_jacket_instance Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (growth_sequence_moments.set_elements_strictly_increasing h0 hη eta_bound hL)
  have ideal_restriction_norm_bound : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have h_pow_bound_8 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let step_function_bounded_support_probabilistic_independence_bounds (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ cont_proof hcont using fun (P : Nat.Primes) (h : step_function_bounded_support_probabilistic_independence_bounds P) =>
    existence_of_sieve_sequences (hKN P h.1 h.2).2 hη.le (theta_eta_set_nonempty h0 h1 hη eta_bound hL small)
      (theta_eta_set_subset h0 h1 hη eta_bound ideal_restriction_norm_bound (h_pow_bound_8.trans h.1)) (theta_eta_set_card_bound h0 h1 hη eta_bound)
      (lam := nat_ceil_pow b t) fun l hl => (hmem l hl).2.trans bounded_height_framework.E.diophantine_sieve_construction.le_nat_ceil_pow
  refine ⟨fun P => if h : step_function_bounded_support_probabilistic_independence_bounds P then pairing_map (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : step_function_bounded_support_probabilistic_independence_bounds P then ζ' P h else fun _ _ => 0,
    fun P => if h : step_function_bounded_support_probabilistic_independence_bounds P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (growth_sequence_moments.set_cardinality_bound h0 h1 hη eta_bound).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [inv_sq, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (cont_proof P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end

section

open scoped NNReal
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E
open bounded_height_framework.E.diophantine_sieve_construction (inv_sq nat_ceil_pow)

private theorem weight_t_lower_bound_20 {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : diophantine_sieve_construction.sieve_data_bundle d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.h_growth_conditions.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]

private theorem weight_t_pow_le_J {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : diophantine_sieve_construction.sieve_data_bundle d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.h_growth_conditions.b_lower_bound
  exact (pow_le_pow_right₀ (by linarith [weight_t_lower_bound_20 W]) (by omega)).trans W.h_growth_conditions.growth_bound_ineq

private theorem prime_set_cardinality_bound_algebraic_number_theory_minkowski {n : ℕ} {t J : ℝ} (ht : 0 < t) (left_kernel_of_one_minus_eps : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * growth_sequence_moments.prime_count_in_range J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (growth_sequence_moments.prime_count_in_range J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * growth_sequence_moments.prime_count_in_range J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have h_sum_bound_19 : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h_smooth_scale_invariant : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [h_smooth_scale_invariant]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (growth_sequence_moments.prime_count_in_range J))
  have conjecture_main_2 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_pow_ineq_2 : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) h_sum_bound_19
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * growth_sequence_moments.prime_count_in_range J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (growth_sequence_moments.prime_count_in_range J : ℝ) / 50 + J ^ 5 := by linarith

private theorem weight_error_term_bound {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : diophantine_sieve_construction.sieve_data_bundle d n) :
    0 ≤ W.def_sieve_inequality_chain_bounds_2 ∧ W.def_sieve_inequality_chain_bounds_2 ≤ ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.h_growth_conditions
  have hb := hB.b_lower_bound
  have t_lower_bound_3 := weight_t_lower_bound_20 W
  have height_of_finite_family_nonneg : 0 ≤ W.t := by linarith
  have height_eq_one_when_in_ring : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have h_a_le_l : W.def_sieve_inequality_chain_bounds_2 = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold diophantine_sieve_construction.sieve_data_bundle.def_sieve_inequality_chain_bounds_2
    ring
  rw [h_a_le_l]
  refine ⟨by positivity, ?_⟩
  have h_t_pow_bound : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg height_of_finite_family_nonneg 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)
  have h_eight_t_cubed_le_j : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg height_of_finite_family_nonneg 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := weight_t_pow_le_J W (by norm_num)
  exact diophantine_sieve_construction.sieve_data_bundle.polynomial_inequality_bound_sieve_inequality_chain_bounds_2 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ height_eq_one_when_in_ring h_t_pow_bound
    (pow_nonneg height_of_finite_family_nonneg _) hB.t_pow_c_le_j h_eight_t_cubed_le_j hc₀ hB.t_lower_bound.2.2 diophantine_sieve_construction.le_nat_ceil_pow

theorem weight_construction_existence (intro_hypothesis_3 : prime_set_cardinality_bound_approximation_framework) (h_one_le_pow_6 : diophantine_sieve_construction.prop_solution_bound) (range_bdd_above : diophantine_sieve_construction.prop_coefficient_inequality)
    (morphism_evaluation_at_points : diophantine_sieve_construction.prop_zeta_properties) (hK : diophantine_sieve_construction.prop_diophantine_sieve_construction)
    {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : diophantine_sieve_construction.sieve_data_bundle d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : chain_threshold_structure d n, large_params_struct S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ prime_interval_from_J W.J ∧ S.κ' = module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ∧ S.lam = (nat_ceil_pow W.b W.t : ℝ≥0) := by
  have hB := W.h_growth_conditions
  have hb := hB.b_lower_bound
  have t_lower_bound_3 := weight_t_lower_bound_20 W
  have height_of_finite_family_nonneg : 0 ≤ W.t := by linarith
  have h_t_pos : 0 < W.t := by linarith
  have h_pos : 0 < W.J := by linarith [hB.U36_one_plus_U_bound]
  have hJ1 : 1 ≤ W.J := by linarith [hB.U36_one_plus_U_bound]
  have h_sq_lower : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) t_lower_bound_3 4
    have := weight_t_pow_le_J W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have t_sq_le_j : W.t ^ 2 ≤ 2 * W.J := by linarith [weight_t_pow_le_J W (i := 2) (by norm_num)]
  have h_t_cubed_le_j : W.t ^ 3 ≤ W.J := weight_t_pow_le_J W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y W.floor_t_pow_b_plus_5 ∧
        d.D y ≤ (1 + W.three_div_sqrt_t) * ((j : ℕ) + 1) * diophantine_sieve_construction.sum_lo_sq_times W.t W.Λ * z + W.def_sieve_inequality_chain_bounds_2 ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * growth_sequence_moments.prime_count_in_range W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ prime_interval_from_J W.J, P ∉ B → ∃ E,
          good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (fun _ : Unit => probabilistic_independence_bounds.shifted_exp_index z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.fiber_map_x P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.def_sieve_inequality_chain_bounds_3 := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := h_one_le_pow_6 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := h_one_le_pow_6 W j (W.t ^ 2) le_rfl t_sq_le_j
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B h_choose_4 using hlift
  set option_condition : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have ht_result : (option_condition.card : ℝ) ≤ (growth_sequence_moments.prime_count_in_range W.J : ℝ) / 50 + W.J ^ 5 :=
    prime_set_cardinality_bound_algebraic_number_theory_minkowski h_t_pos h_pos h_t_cubed_le_j hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := h_choose_4 z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, h_ball_bound⟩ := intro_hypothesis_3 W.J h_sq_lower option_condition ht_result
  have hsub : prime_interval_from_J W.J \ option_condition ⊆ prime_interval_from_J W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := prime_interval_from_J W.J \ option_condition
    pmin := ⌈W.J ^ 10⌉₊
    linear_poly_t := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, nonvanishing_log_representation⟩ := h_ball_bound P (hsub hP)
      exact ⟨hceil, nonvanishing_log_representation.trans (by linarith [hB.log2_le_level])⟩
    lam := (nat_ceil_pow W.b W.t : ℝ≥0)
    κ := diophantine_sieve_construction.sum_lo_sq_times W.t W.Λ
    κ₁ := diophantine_sieve_construction.sum_lo_times W.t W.Λ
    κ' := module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ
    kappa_nonneg := le_trans (by positivity) hKW.1
    teichmuller_lift_zero_teichmuller_lift_aggregation := W.def_sieve_inequality_chain_bounds_4
    ζ := W.ζ
    ζ' := W.ζ'
    weighted_sum_is_homomorphism := fun P hP => (morphism_evaluation_at_points W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := morphism_evaluation_at_points W P (hsub hP)
      exact hunit
    exact := fun P hP => (morphism_evaluation_at_points W P (hsub hP)).2.1
    of_target := fun P hP => by
      obtain ⟨-, -, box_extension_bound, -⟩ := morphism_evaluation_at_points W P (hsub hP)
      exact box_extension_bound
    threshold_function := W.weighted_sum_bound_smooth_number_sieve_bounds
    tuple_x := fun P hP => (range_bdd_above W).1 P (hsub hP)
    sizes := 𝔖
    sizes_nonneg := fun z hz => le_trans (pow_nonneg height_of_finite_family_nonneg 2) (h𝔖 z hz).1
    threshold_natural := W.floor_t_pow_b_plus_5
    hL := W.three_div_sqrt_t
    false_paired_element_from_galois := W.def_sieve_inequality_chain_bounds_2
    eL := W.def_sieve_inequality_chain_bounds_3
    threshold_value := W.J⁻¹ ^ 4
    lift := y
    h_chain_threshold := by
      intro z hz j
      obtain ⟨hfin, almost_every, total_coeff_degree, -, box_extension_bound⟩ := h_choose_4 z j (h𝔖 z hz)
      refine ⟨hfin, almost_every, total_coeff_degree,
        fun P hP => box_extension_bound P (hsub hP) fun theta_in_nonunits => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, theta_in_nonunits⟩⟩
    quadratic_fourier_condition := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    hensel_lift_main := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    h_eta_pos_3 := pow_pos (inv_pos.2 h_pos) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      shift_join := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := h_ball_bound P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      linear_poly_t := rfl
      c₀ := hB.t_lower_bound.2.2
      lam := NNReal.coe_natCast _
      sum_lo_sq_times := ?_
      teichmuller_lift_zero_teichmuller_lift_aggregation := ?_
      threshold_function := ?_
      threshold_natural := Nat.floor_le (pow_nonneg height_of_finite_family_nonneg _)
      hL := rfl
      false_paired_element_from_galois := ?_
      eL := ?_
      threshold_value := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      quadratic_fourier_condition := rfl
      hensel_lift_main := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold diophantine_sieve_construction.sieve_data_bundle.def_sieve_inequality_chain_bounds_4 inv_sq
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (range_bdd_above W).2
  · exact weight_error_term_bound W
  · unfold diophantine_sieve_construction.sieve_data_bundle.def_sieve_inequality_chain_bounds_3
    have w_lower_bound : 5 ≤ W.b := by omega
    refine diophantine_sieve_construction.sieve_data_bundle.polynomial_inequality_bound_sieve_inequality_chain_bounds_3 W.t _ (W.b - 5) t_lower_bound_3 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel w_lower_bound]
    exact diophantine_sieve_construction.le_nat_ceil_pow

end bounded_height_framework.algebraic_number_theory_minkowski

end
