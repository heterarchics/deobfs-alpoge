module

public import Proofs.shifted_exp_prime_count
public import Proofs.sandwich_approximation_bounds
public import Proofs.schanuel_approximation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace bounded_height_framework.E.diophantine_sieve_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

abbrev inv_sq (t : ℝ) : ℝ := t⁻¹ ^ 2
theorem inv_sq_bounds {t : ℝ} (h : 3 ≤ t) : 0 < inv_sq t ∧ inv_sq t < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [inv_sq, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev nat_ceil_pow (b : ℕ) (t : ℝ) : ℕ := ⌈t ^ b⌉₊
theorem le_nat_ceil_pow {b : ℕ} {t : ℝ} : t ^ b ≤ nat_ceil_pow b t := Nat.le_ceil _
abbrev prime_condition_type (A : adelic_structure) (n : ℕ) (J t : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n (inv_sq t) Λ

variable {A : adelic_structure} (d : entropy_structure A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : prime_condition_type A n J t Λ)

open Classical in
def reduction_compatibility_descent_data_morphisms_pole_submodules (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : product_finite_type → ℤ) (y : A.M.F) (option_condition : Finset ℕ) : Prop :=
  A.finite_step_range_condition y ∧ y.step_mean = 0 ∧ y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √t) * (j + 1) * probabilistic_independence_bounds.lo (inv_sq t) l * probabilistic_independence_bounds.eval_option_pl_u (inv_sq t) * z + t ^ C ∧
    (option_condition.card : ℝ) ≤ t⁻¹ ^ 5 * prime_count_in_range J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ option_condition → ∀ (E : product_finite_type → ZMod ((p : ℕ) ^ n)) (I : Finset pair_index_type_entropy_decomposition_determinant), uniform_random_variable E →
      tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker E) I → tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker L) I → probabilistic_independence_bounds.approx_probability I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.res_functorial_map p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5

abbrev sum_lo_sq_times (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, probabilistic_independence_bounds.lo (inv_sq t) l ^ 2 * probabilistic_independence_bounds.eval_option_pl_u (inv_sq t)
abbrev sum_lo_times (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, probabilistic_independence_bounds.lo (inv_sq t) l * probabilistic_independence_bounds.eval_option_pl_u (inv_sq t)

structure good_set_existence (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n) : Prop where
  cubic_growth_dominance : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ probabilistic_independence_bounds.hi_embedding (inv_sq t) l ≤ t ^ b
  card : (Λ.card : ℝ) ≤ 2 * t ^ 2
  construct_jacket_instance : ∃ 𝒥 : prime_condition_type A n J t Λ, (∀ P h h', (𝒥 P h h').variance_and_distance_property ∧ @ζ P = @pairing_map _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : product_finite_type → ℤ), C * t ≤ z → z ≤ 2 * J → probabilistic_independence_bounds.distribution_approximation J z L →
      ∃ y option_condition, reduction_compatibility_descent_data_morphisms_pole_submodules d 𝒥 C l j z L y option_condition

structure height_reduction_structure (c : ℝ) (b C : ℕ) (J t κ : ℝ) (ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : product_finite_type → ℤ) (y : A.M.F) (option_condition : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.step_mean| ≤ 4 * t ^ 2
  sc9_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √t) * (j + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2)
  card_bound_3 : (option_condition.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * prime_count_in_range J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ option_condition →
    ∀ E : Unit → product_finite_type → ZMod ((P : ℕ) ^ n), (uniform_random_variable fun ω α => E α ω) →
    (probability_x fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.res_functorial_map P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : product_finite_type → ℤ} {y : A.M.F} {option_condition : Finset ℕ}

theorem reduction_compatibility_descent_data_morphisms_pole_submodules.exists_bounded (h : reduction_compatibility_descent_data_morphisms_pole_submodules d 𝒥 C l j z L y option_condition) : y.bounded_support_step (t + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem reduction_compatibility_descent_data_morphisms_pole_submodules.lift_to_residue_field (h : reduction_compatibility_descent_data_morphisms_pole_submodules d 𝒥 C l j z L y option_condition) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ option_condition)
    {E : Unit → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun ω α => E α ω)
    (hat : (probability_x fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.res_functorial_map P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * t⁻¹ ^ 5 := by
  have h_k_exists_2 : uniform_random_variable (E ()) := (probabilistic_independence_bounds.indep_pi_family_iff.1 hE).1 ()
  obtain ⟨I, hI⟩ := h_k_exists_2.1.computable_pair_computable_function_closure_5_2 hL
  have lifted_point_value : DependsOn (E ()) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg Prod.fst (hI e)
  have lie_algebra_map_abbrev : DependsOn L (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => by simp only [lifted_point_value e, lie_algebra_map_abbrev e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I h_k_exists_2 (probabilistic_independence_bounds.depends_on_iff_ker_containment.1 lifted_point_value) (probabilistic_independence_bounds.depends_on_iff_ker_containment.1 lie_algebra_map_abbrev) ?_
  rw [← probabilistic_independence_bounds.depends_on_measure_eq_finite_sum dep]
  exact (entropy_asymptotic_bounds.prob_mono_modular_update_probability fun ω hω => ⟨(), hω⟩).trans hat

theorem good_set_existence.construct_height_reduction {c : ℝ} (hA : d.good_curve_structure c) {b : ℕ} {ζ} (h : good_set_existence d b C J t Λ ζ) (j : Fin n)
    (hz : C * t ≤ z) (hz' : z ≤ 2 * J) (size : probabilistic_independence_bounds.distribution_approximation J z L) : ∃ y option_condition err,
      (A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊t ^ (b + 5)⌋₊) ∧ height_reduction_structure d c b C J t (sum_lo_sq_times t Λ) ζ j z L y option_condition err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, eta_bound⟩ := inv_sq_bounds ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ probabilistic_independence_bounds.lo (inv_sq t) l ∧ probabilistic_independence_bounds.lo (inv_sq t) l ≤ t ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.implies_loc
  choose y₀ lift_exists_3 lift using fun l => h l j z L hz hz' size
  choose y₁ fin approximation_step_frobenius_approximation_convergence ht₁ of_target using fun l : Λ =>
    approximate_point_existence_growth_sequence_moments d (lift l).1 (lift l).exists_bounded (probabilistic_independence_bounds.lo (inv_sq t) l).toNNReal
  have coe : ∀ l : Λ, ((probabilistic_independence_bounds.lo (inv_sq t) l).toNNReal : ℝ) = probabilistic_independence_bounds.lo (inv_sq t) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at approximation_step_frobenius_approximation_convergence ht₁
  have t₀ : 0 < t := by linarith
  have h_card_bound_47 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have pseudo_rank_sum : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right h_card_bound_47 hm))
  have range := big_o_one_tenth_implies_le_linear ht b h_card_bound_47
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, core_W_prime_M_F, sum⟩ := good_tuple_existence d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (approximation_step_frobenius_approximation_convergence l).weight_dominate (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion lift_exists_3, err, ⟨sum.fin, core_W_prime_M_F.weight_dominate range⟩, ?_, sum.sc9_nonneg, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).step_mean| ≤ 2 := fun l => by
      have := (step_function_structure_entropy_decomposition_determinant.abs_coord_le_dist (asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation A) _ _).trans (of_target l)
      rwa [step_function_structure_entropy_decomposition_determinant.mass_smul, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).step_mean) Finset.univ, pseudo_rank_sum zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (probabilistic_independence_bounds.lo (inv_sq t) l ^ 2 * probabilistic_independence_bounds.eval_option_pl_u (inv_sq t)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := pseudo_rank_sum (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => probabilistic_independence_bounds.lo (inv_sq t) l ^ 2 * probabilistic_independence_bounds.eval_option_pl_u (inv_sq t)] at all
    have aux_bound_g_n : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion lift_exists_3).card : ℝ) ≤ ∑ l, ((lift_exists_3 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((pseudo_rank_sum (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).construction_scalar_mul E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (probabilistic_independence_bounds.lo (inv_sq t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).construction_additive E u v hE
    have one : ∀ l : Λ, dist (A.res_functorial_map P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((probabilistic_independence_bounds.lo (inv_sq t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans ((one_mul _).trans_le (of_target l))
      have red := (lift l).lift_to_residue_field hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).construction_scalar_mul E _ _ hE]
      rw [adelic_structure.proj_smul_x] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have difference_poly : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.sc9_nonneg P
      gcongr
    rw [(hζ P h₁ h₂).2, pairing_map, single_decomposition_growth_sequence_moments_2]
    linarith [pseudo_rank_sum (by positivity) one]

open entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds in
theorem main_existence_theorem_diophantine_sieve_construction {b : ℕ} {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t)
    (small : 3 * inv_sq t < 1 - θ) (range : t ^ b ≤ J) (left_kernel_of_one_minus_eps : 2 ≤ J)
    (construct_jacket_instance : bounded_height_framework.schanuel_constants_2.house_bound_automorphism d (fun p _ _ _ 𝒥 => approximation_bound_property_module_map_teichmuller (p := p) 𝒥) n 10 2 b C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n, good_set_existence d b C J t (sequence_finset θ (inv_sq t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        approx_congruence_structure_approximation_sandwich_bounds_2 (inv_sq t) (sequence_finset θ (inv_sq t) (t ^ b)) (nat_ceil_pow b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, eta_bound⟩ := inv_sq_bounds ht
  have hL : 0 < t ^ b := by positivity
  have mem := finset_element_bounds h0 h1 hη eta_bound hL
  have pos : ∀ l ∈ sequence_finset θ (inv_sq t) (t ^ b), 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := construct_jacket_instance (sequence_finset θ (inv_sq t) (t ^ b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (set_elements_strictly_increasing h0 hη eta_bound hL)
  have low : 27 ≤ t ^ b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have high : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  choose ζ' coproduct_filter_object using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_approx_congruence_approximation_sandwich_bounds_2 (hKN P h.1 h.2).2 hη.le (theta_eta_set_nonempty h0 h1 hη eta_bound hL small)
      (theta_eta_set_subset h0 h1 hη eta_bound low (high.trans h.1)) (theta_eta_set_card_bound h0 h1 hη eta_bound) (lam := (nat_ceil_pow b t))
      fun l hl => (mem l hl).2.trans le_nat_ceil_pow
  refine ⟨fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then pairing_map (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (set_cardinality_bound h0 h1 hη eta_bound).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · rw [inv_sq, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (coproduct_filter_object P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩

end bounded_height_framework.E.diophantine_sieve_construction
