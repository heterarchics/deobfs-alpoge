module

public import Proofs.minkowski_frobenius_defs
public import Proofs.combinatorial_variance_structure
public import Proofs.local_approximation
public import Proofs.entropy_modular_bounds
public import Proofs.height_tuple_existence
import Proofs.pi_measure_box_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
open normed_smul_metric_space

theorem is_local_probabilistic_independence_bounds_2 (z : ℝ) : Loc (probabilistic_independence_bounds.shifted_exp_index z 0) := ⟨_, probabilistic_independence_bounds.depends_on_finite_set_probabilistic_independence_bounds_2 z 0⟩

theorem normalized_eval_nonpositive_for_nonneg_z {z : ℝ} (hz : 0 ≤ z) : total_variation_distance (well_typed_assignment.map (probabilistic_independence_bounds.shifted_exp_index z 0)) (eventually_height_and_prime_bounds_3 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := probabilistic_independence_bounds.satisfies_probabilistic_independence_bounds_5 (J := 0) le_rfl hz 0
  refine ciSup_le fun S => ?_
  have dep : DependsOn (fun ω => probabilistic_independence_bounds.shifted_exp_index z 0 ω ∈ S) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' e => by
    simp only [probabilistic_independence_bounds.depends_on_iff_ker_containment.2 hI e]
  have card : ((pi_measure_box.box z).card : ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [pi_measure_box.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter : (pi_measure_box.box z : Set ℤ) ∩ S = ((pi_measure_box.box z).filter (· ∈ S) : Finset ℤ) := by
    ext x
    simp
  rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 (is_local_probabilistic_independence_bounds_2 z)) MeasurableSet.of_discrete, pi_measure_box.uniform_on_box_eq_pi_measure_box_2,
    uniform_on_finite_set_real_measure_measure_minkowski_constructions_2 (Finset.finite_toSet _), inter, Set.ncard_coe_finset, Set.ncard_coe_finset, card]
  have := h S
  rw [← probabilistic_independence_bounds.depends_on_measure_eq_finite_sum dep] at this
  simpa [probability_x, pi_measure_box.box, Set.preimage] using this

theorem exists_zmod_family_bound (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → product_finite_type → ZMod q, (uniform_random_variable fun ω α => E α ω) ∧
    (0 ≤ z → (probability_x fun ω => ∃ α, E α ω ≠ (probabilistic_independence_bounds.shifted_exp_index z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := uniform_on_integer_interval_is_probability (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := entropy_asymptotic_bounds.exists_mod_mismatch_lower_bound (q := q) (Z := fun _ : Unit => probabilistic_independence_bounds.shifted_exp_index z 0) fun _ => is_local_probabilistic_independence_bounds_2 z
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [entropy_asymptotic_bounds.entropy_invariance_under_unit_map (Z := fun ω => probabilistic_independence_bounds.shifted_exp_index z 0 ω % (q : ℤ)) ((is_local_probabilistic_independence_bounds_2 z).comp (· % (q : ℤ)))]
  refine (total_variation_triangle _ ((eventually_height_and_prime_bounds_3 z).map (· % (q : ℤ))) _).trans ?_
  linarith [entropy_asymptotic_bounds.data_processing_inequality_discrete (is_local_probabilistic_independence_bounds_2 z) (· % (q : ℤ)) (eventually_height_and_prime_bounds_3 z), normalized_eval_nonpositive_for_nonneg_z hz, kl_remainder_projection_bound z hq]

abbrev inverse_log_squared (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem sieve_in_unit_interval {J : ℝ} (h : 3 ≤ Real.log J) : 0 < inverse_log_squared J ∧ inverse_log_squared J < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [inverse_log_squared, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev prime_count_in_range (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev prime_condition_type (A : adelic_structure) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n (inverse_log_squared J) Λ

variable {A : adelic_structure} (d : entropy_structure A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : prime_condition_type A n J Λ)

open Classical in
def good_element_condition_growth_sequence_moments (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : product_finite_type → ℤ) (y : A.M.F) (option_condition : Finset ℕ) : Prop :=
  A.finite_step_range_condition y ∧ y.step_mean = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * probabilistic_independence_bounds.lo (inverse_log_squared J) l * probabilistic_independence_bounds.eval_option_pl_u (inverse_log_squared J) * z + Real.log J ^ C ∧
    (option_condition.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * prime_count_in_range J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ option_condition → ∀ (E : product_finite_type → ZMod ((p : ℕ) ^ n)) (I : Finset pair_index_type_entropy_decomposition_determinant), uniform_random_variable E →
      tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker E) I → tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker L) I → probabilistic_independence_bounds.approx_probability I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.res_functorial_map p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev node_ceil_bound (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, probabilistic_independence_bounds.lo (inverse_log_squared J) l ^ 2 * probabilistic_independence_bounds.eval_option_pl_u (inverse_log_squared J)
abbrev sum_lo_times_log_ratio_endpoints (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, probabilistic_independence_bounds.lo (inverse_log_squared J) l * probabilistic_independence_bounds.eval_option_pl_u (inverse_log_squared J)

structure good_set_existence (b C : ℕ) (J : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n) : Prop where
  cubic_growth_dominance : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ probabilistic_independence_bounds.hi_embedding (inverse_log_squared J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  construct_jacket_instance : ∃ 𝒥 : prime_condition_type A n J Λ, (∀ P h h', (𝒥 P h h').variance_and_distance_property ∧ @ζ P = @pairing_map _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : product_finite_type → ℤ), C * Real.log J ≤ z → z ≤ 2 * J → probabilistic_independence_bounds.distribution_approximation J z L →
      ∃ y option_condition, good_element_condition_growth_sequence_moments d 𝒥 C l j z L y option_condition

structure approximation_solution_properties (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : product_finite_type → ℤ) (y : A.M.F) (option_condition : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.step_mean| ≤ 4 * Real.log J ^ 2
  sc9_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  card_bound_2 : (option_condition.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * prime_count_in_range J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ option_condition →
    ∀ E : Unit → product_finite_type → ZMod ((P : ℕ) ^ n), (uniform_random_variable fun ω α => E α ω) →
    (probability_x fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.res_functorial_map P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) + √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : product_finite_type → ℤ} {y : A.M.F} {option_condition : Finset ℕ}

theorem good_element_condition_growth_sequence_moments.exists_bounded (h : good_element_condition_growth_sequence_moments d 𝒥 C l j z L y option_condition) : y.bounded_support_step (Real.log J + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem good_element_condition_growth_sequence_moments.submodule_transfer_map (h : good_element_condition_growth_sequence_moments d 𝒥 C l j z L y option_condition) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ option_condition)
    {E : Unit → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun ω α => E α ω)
    (hat : (probability_x fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.res_functorial_map P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5 := by
  have h_k_exists : uniform_random_variable (E ()) := (probabilistic_independence_bounds.indep_pi_family_iff.1 hE).1 ()
  obtain ⟨I, hI⟩ := h_k_exists.1.shifted_pair hL
  have lifted_point_value : DependsOn (E ()) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg Prod.fst (hI e)
  have lie_algebra_map_abbrev : DependsOn L (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => by simp only [lifted_point_value e, lie_algebra_map_abbrev e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I h_k_exists (probabilistic_independence_bounds.depends_on_iff_ker_containment.1 lifted_point_value) (probabilistic_independence_bounds.depends_on_iff_ker_containment.1 lie_algebra_map_abbrev) ?_
  rw [← probabilistic_independence_bounds.depends_on_measure_eq_finite_sum dep]
  exact (entropy_asymptotic_bounds.prob_mono_modular_update_probability fun ω hω => ⟨(), hω⟩).trans hat

open Classical in
theorem single_decomposition_growth_sequence_moments_2 (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) * (probabilistic_independence_bounds.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (probabilistic_independence_bounds.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, j'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e : j' = j <;> simp [e]

theorem big_o_one_tenth_implies_le_linear {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have u : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t ^ b * (t + 2) by positivity)).le
  have box_set : 2 * (t + 4) ≤ t ^ 3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N : ℝ) * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ 2 * t ^ 2 * (t ^ b * (t + 4)) := by
        gcongr
        linarith
    _ = t ^ b * t ^ 2 * (2 * (t + 4)) := by ring
    _ ≤ t ^ b * t ^ 2 * t ^ 3 := by gcongr
    _ = t ^ (b + 5) := by ring

theorem good_set_existence.existence_of_good_approximation_growth_sequence_moments {c : ℝ} (hA : d.good_curve_structure c) {b : ℕ} {ζ} (h : good_set_existence d b C J Λ ζ) (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : probabilistic_independence_bounds.distribution_approximation J z L) : ∃ y option_condition err,
      (A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊Real.log J ^ (b + 5)⌋₊) ∧ approximation_solution_properties d c b C J (node_ceil_bound J Λ) ζ j z L y option_condition err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, eta_bound⟩ := sieve_in_unit_interval ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ probabilistic_independence_bounds.lo (inverse_log_squared J) l ∧ probabilistic_independence_bounds.lo (inverse_log_squared J) l ≤ Real.log J ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.implies_loc
  choose y₀ lift_exists_2 lift using fun l => h l j z L hz hz' size
  choose y₁ fin approximation_step_frobenius_approximation_convergence ht₁ of_target using fun l : Λ =>
    approximate_point_existence_growth_sequence_moments d (lift l).1 (lift l).exists_bounded (probabilistic_independence_bounds.lo (inverse_log_squared J) l).toNNReal
  have coe : ∀ l : Λ, ((probabilistic_independence_bounds.lo (inverse_log_squared J) l).toNNReal : ℝ) = probabilistic_independence_bounds.lo (inverse_log_squared J) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at approximation_step_frobenius_approximation_convergence ht₁
  set t := Real.log J
  have t₀ : 0 < t := by linarith
  have h_card_bound_25 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have pseudo_rank_sum : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right h_card_bound_25 hm))
  have range := big_o_one_tenth_implies_le_linear ht b h_card_bound_25
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, core_W_prime_M_F, sum⟩ := good_tuple_existence d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (approximation_step_frobenius_approximation_convergence l).weight_dominate (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion lift_exists_2, err, ⟨sum.fin, core_W_prime_M_F.weight_dominate range⟩, ?_, sum.sc9_nonneg, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).step_mean| ≤ 2 := fun l => by
      have := (step_function_structure_entropy_decomposition_determinant.abs_coord_le_dist (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation A) _ _).trans (of_target l)
      rwa [step_function_structure_entropy_decomposition_determinant.mass_smul, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).step_mean) Finset.univ, pseudo_rank_sum zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (probabilistic_independence_bounds.lo (inverse_log_squared J) l ^ 2 * probabilistic_independence_bounds.eval_option_pl_u (inverse_log_squared J)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := pseudo_rank_sum (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => probabilistic_independence_bounds.lo (inverse_log_squared J) l ^ 2 * probabilistic_independence_bounds.eval_option_pl_u (inverse_log_squared J)] at all
    have error_term_def : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion lift_exists_2).card : ℝ) ≤ ∑ l, ((lift_exists_2 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((pseudo_rank_sum (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).construction_scalar_mul E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (probabilistic_independence_bounds.lo (inverse_log_squared J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).construction_additive E u v hE
    have one : ∀ l : Λ, dist (A.res_functorial_map P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((probabilistic_independence_bounds.lo (inverse_log_squared J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans ((one_mul _).trans_le (of_target l))
      have red := (lift l).submodule_transfer_map hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).construction_scalar_mul E _ _ hE]
      rw [adelic_structure.proj_smul_x] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have negative_inner_sum : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.sc9_nonneg P
      gcongr
    rw [(hζ P h₁ h₂).2, pairing_map, single_decomposition_growth_sequence_moments_2]
    linarith [pseudo_rank_sum (by positivity) one]

end entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
