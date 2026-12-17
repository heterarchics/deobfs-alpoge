module

public import Proofs.minkowski_frobenius_defs
public import Proofs.combinatorial_variance_bound
public import Proofs.zmod_approximation_equidistribution
public import Proofs.modular_entropy_bounds
public import Proofs.height_control_approximation
import Proofs.pi_measure_product_laws

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
open normed_smul_metric_space

theorem is_local_probabilistic_independence_bounds_2 (z : ℝ) : Loc (probabilistic_independence_bounds.shifted_index_map z 0) := by
  exact ⟨_, probabilistic_independence_bounds.depends_on_finite_set_probabilistic_independence_bounds_3 z 0⟩
theorem map_bound_nonpositive {z : ℝ} (hz : 0 ≤ z) : trace_sequence (e7_structure.map (probabilistic_independence_bounds.shifted_index_map z 0)) (uniform_measure_on_symmetric_interval z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := probabilistic_independence_bounds.satisfies_approximation (J := 0) le_rfl hz 0
  have hm := loc_implies_measurable_measure_minkowski_constructions_3 (is_local_probabilistic_independence_bounds_2 z)
  refine prokhorov_bound_from_set_inequality fun A => ?_
  have e := h A
  have c : (↑(pi_measure_box.box z) ∩ A : Set ℤ) = ↑((pi_measure_box.box z).filter (· ∈ A)) :=
    by ext; simp
  rw [inv_zero, zero_pow (by norm_num), abs_nonpos_iff, sub_eq_zero,
    ← probabilistic_independence_bounds.prob_eq_finite_sum (I := I) (A := fun ω => probabilistic_independence_bounds.shifted_index_map z 0 ω ∈ A)
      fun x y hxy => by beta_reduce; rw [probabilistic_independence_bounds.depends_on_iff_ker_partition.2 hI hxy]] at e
  rw [map_measureReal_apply hm (.of_discrete), add_zero, pi_measure_box.uniform_on_box_eq_pi_measure_box_3,
    uniform_on_finite_set_real_measure_measure_minkowski_constructions_3 (Finset.finite_toSet _), c, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine e.le.trans_eq ?_
  congr 1
  have := Int.floor_nonneg.2 (Real.exp_pos z).le
  rw [pi_measure_box.box, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast; ring
theorem exists_small_disagreement_set (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → saturation_set → ZMod q,
    (proper_analytic_action_data fun ω α => E α ω) ∧
    (0 ≤ z → (probability_x fun ω => ∃ α, E α ω ≠ (probabilistic_independence_bounds.shifted_index_map z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  obtain ⟨E, hE, hpr⟩ := entropy_asymptotic_bounds.existence_of_good_zmod_approximation (σ := Unit) (q := q) fun _ => is_local_probabilistic_independence_bounds_2 z
  refine ⟨E, hE, fun hz => hpr.trans ?_⟩
  have hq : 1 ≤ q := NeZero.one_le
  have := uniform_mod_is_probability (u := q) (by exact_mod_cast hq)
  have hm := loc_implies_measurable_measure_minkowski_constructions_3 (is_local_probabilistic_independence_bounds_2 z)
  have e : (e7_structure.map fun ω (_ : Unit) => probabilistic_independence_bounds.shifted_index_map z 0 ω) =
      (e7_structure.map (probabilistic_independence_bounds.shifted_index_map z 0)).map fun x (_ : Unit) => x :=
    (Measure.map_map (Measurable.of_eval fun _ => measurable_id) hm).symm
  have law : trace_sequence (e7_structure.map fun ω (_ : Unit) => probabilistic_independence_bounds.shifted_index_map z 0 ω)
      (Measure.pi fun _ => uniform_measure_on_symmetric_interval z) ≤ 0 := by
    rw [e, ← pi_measure_box.map_unit_eq_pi_unit]
    exact (total_variation_map_leq _ _ _).trans (map_bound_nonpositive hz)
  have := kl_pi_modular_bound (fun _ : Unit => z) (fun _ => q) fun _ => hq
  simp only [Fintype.sum_unique] at this
  linarith [entropy_asymptotic_bounds.modular_entropy_subadditivity (σ := Unit) (fun _ => is_local_probabilistic_independence_bounds_2 z) (fun _ => (q : ℤ))
    (fun _ => by exact_mod_cast hq)
    (Measure.pi fun _ => uniform_measure_on_symmetric_interval z), transport_mod_uniform_bound z hq]

abbrev inv_sq (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem inv_sq_bounds {J : ℝ} (h : 3 ≤ Real.log J) : 0 < inv_sq J ∧ inv_sq J < 1 / 4 := by
  have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h
  have h0 := inv_pos.2 (by linarith : (0 : ℝ) < Real.log J)
  exact ⟨pow_pos h0 2, by nlinarith⟩
abbrev prime_count_in_range (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev prime_range_condition (A : matroid_structure_entropy_decomposition_determinant_3) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 (p := p) (A.res p) n
    (inv_sq J) Λ

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : prime_range_condition A n J Λ)

open Classical in
def reduction_compatibility_descent_data_morphisms_pole_submodules (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : saturation_set → ℤ) (y : A.M.F) (option_condition : Finset ℕ) : Prop :=
  A.finite_step_range_condition y ∧ y.step_mean = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * probabilistic_independence_bounds.lo (inv_sq J) l * probabilistic_independence_bounds.log_ratio_expr (inv_sq J) * z +
      Real.log J ^ C ∧
    (option_condition.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * prime_count_in_range J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ option_condition → ∀ (E : saturation_set → ZMod ((p : ℕ) ^ n)) (I : Finset pair_index_type_entropy_decomposition_determinant), proper_analytic_action_data E →
      tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker E) I → tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker L) I → probabilistic_independence_bounds.approx_probability I (fun ω => E ω ≠ L ω) ≤
        J⁻¹ ^ 4 →
      dist (A.field_map p y) ((𝒥 p h h').comb (fun _ : Unit => E)
          fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev entropy_bound_function (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, probabilistic_independence_bounds.lo (inv_sq J) l ^ 2 * probabilistic_independence_bounds.log_ratio_expr (inv_sq J)
abbrev sum_lo_times (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, probabilistic_independence_bounds.lo (inv_sq J) l * probabilistic_independence_bounds.log_ratio_expr (inv_sq J)

structure sieve_data_structure_growth_sequence_moments (b C : ℕ) (J : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n) : Prop where
  cubic_growth_bound : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ probabilistic_independence_bounds.hi_expand (inv_sq J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  derivation_orbit_set : ∃ 𝒥 : prime_range_condition A n J Λ, (∀ P h h', (𝒥 P h h').variance_bound_property ∧ @ζ P = @scaled_indicator _ _ _ _ _ _ _
    (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : saturation_set → ℤ),
      C * Real.log J ≤ z → z ≤ 2 * J → probabilistic_independence_bounds.equidistribution_bound_probabilistic_independence_bounds J z L →
      ∃ y option_condition, reduction_compatibility_descent_data_morphisms_pole_submodules d 𝒥 C l j z L y option_condition

structure height_reduction_structure (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : saturation_set → ℤ) (y : A.M.F) (option_condition : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.step_mean| ≤ 4 * Real.log J ^ 2
  sc9_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  card_bound_3 : (option_condition.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * prime_count_in_range J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ option_condition →
    ∀ E : Unit → saturation_set → ZMod ((P : ℕ) ^ n), (proper_analytic_action_data fun ω α => E α ω) →
    (probability_x fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.field_map P y)
      (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) +
        √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : saturation_set → ℤ} {y : A.M.F} {option_condition : Finset ℕ}

theorem reduction_compatibility_descent_data_morphisms_pole_submodules.scaled_component_has (h : reduction_compatibility_descent_data_morphisms_pole_submodules d 𝒥 C l j z L y option_condition) : y.bounded_support_step (Real.log J + 2) := by
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← h.2.2.2.1]; exact y.anti ha
  · rw [← h.2.2.1]; exact y.anti ha.le
open Classical in
theorem reduction_compatibility_descent_data_morphisms_pole_submodules.truncated_composition_in_kernel (h : reduction_compatibility_descent_data_morphisms_pole_submodules d 𝒥 C l j z L y option_condition) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ option_condition)
    {E : Unit → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
    (hat : (probability_x fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.field_map P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
      2 * (Real.log J)⁻¹ ^ 5 := by
  have fourier_parity : proper_analytic_action_data (E ()) := probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config hE (Equiv.funUnique Unit _)
  obtain ⟨I, hI, hI'⟩ := probabilistic_independence_bounds.independent_family_measure.two_loc_share_finite_set fourier_parity.1 hL
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I fourier_parity (probabilistic_independence_bounds.depends_on_iff_ker_partition.1 hI)
    (probabilistic_independence_bounds.depends_on_iff_ker_partition.1 hI') ?_
  rw [← probabilistic_independence_bounds.prob_eq_finite_sum (A := fun ω => E () ω ≠ (L ω : ZMod _))
    (I := I) fun x y hxy => by beta_reduce; rw [hI hxy, hI' hxy]]
  exact (entropy_asymptotic_bounds.density_monotone_equidistribution_zeta_properties_3 fun ω hω => ⟨(), hω⟩).trans hat
open Classical in
theorem single_decomposition_growth_sequence_moments_3 (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) *
      (probabilistic_independence_bounds.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (probabilistic_independence_bounds.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then
        (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, i⟩
  simp [Pi.single_apply, Finset.sum_apply, ite_and]
theorem S_cubed_plus_one_le_T_pow_c {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := by linarith
  have hb : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have h3 : 2 * t + 8 ≤ t ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht)) height_of_finite_family_nonneg]
  apply Nat.le_floor
  push_cast
  rw [pow_add]
  nlinarith [mul_le_mul hN (add_le_add_right (Nat.ceil_lt_add_one
      (mul_nonneg (pow_nonneg height_of_finite_family_nonneg b) (by linarith : (0 : ℝ) ≤ t + 2))).le 1) (by positivity)
        (by positivity),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg t) (zero_le_one.trans hb)),
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 hb)]
theorem sieve_data_structure_growth_sequence_moments.exists_refined_good_vector {c : ℝ} (hA : d.good_curve_structure c) {b : ℕ} {ζ} (h : sieve_data_structure_growth_sequence_moments d b C J Λ ζ)
    (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : probabilistic_independence_bounds.equidistribution_bound_probabilistic_independence_bounds J z L) : ∃ y option_condition err,
      (A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊Real.log J ^ (b + 5)⌋₊) ∧ height_reduction_structure d c b C J (entropy_bound_function J Λ) ζ j z L y
        option_condition err := by
  obtain ⟨𝒥, jacket_instance, lifts⟩ := h.derivation_orbit_set
  choose y option_condition hy using fun l : Λ => lifts l j z L hz hz' size
  have t0 : (0 : ℝ) < Real.log J := by linarith [h.cubic_growth_bound]
  have hη := inv_sq_bounds h.cubic_growth_bound
  have c0 := mul_nonneg zero_le_two hA.nonneg
  have field_extension_rational_function_closure : 0 ≤ 2 * (Real.log J)⁻¹ ^ 5 := mul_nonneg zero_le_two (pow_nonneg (inv_nonneg.2 t0.le) 5)
  have lam : ∀ l : Λ, 0 ≤ probabilistic_independence_bounds.lo (inv_sq J) l ∧ probabilistic_independence_bounds.lo (inv_sq J) l ≤ Real.log J ^ b :=
    fun l =>
    ⟨mul_nonneg (h.mem l l.2).1.le (by linarith [hη.2]),
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hη.1]) (h.mem l l.2).1.le) (h.mem l l.2).2⟩
  set t : Λ → ℝ≥0 := fun l => (probabilistic_independence_bounds.lo (inv_sq J) l).toNNReal
  have ht : ∀ l, (t l : ℝ) = probabilistic_independence_bounds.lo (inv_sq J) l := fun l => Real.coe_toNNReal _ (lam l).1
  choose y' h_exists_3 h_triple_obtain hy_third_component growth_moments_bound using fun l => approximation_with_height_control d (hy l).1 (hy l).scaled_component_has (t l)
  have hcard : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * Real.log J ^ 2 := by simpa using h.card
  have hs := S_cubed_plus_one_le_T_pow_c h.cubic_growth_bound b hcard
  have hρ := Nat.floor_le (pow_nonneg t0.le (b + 5))
  obtain ⟨Y, err, box_nat, hY⟩ := existence_of_structured_height_bound d y' hA
    (Nat.le_floor (by push_cast; exact one_le_pow₀ (by linarith [h.cubic_growth_bound]))) h_exists_3
      (fun l => (h_triple_obtain l).mono
      (Nat.add_le_add_right (Nat.ceil_mono (by
        rw [ht]; exact mul_le_mul_of_nonneg_right (lam l).2 (by linarith))) 1)) Finset.univ hs
  refine ⟨Y, Finset.univ.biUnion option_condition, err, ⟨hY.fin, box_nat.mono hs⟩, ?_, hY.sc9_nonneg, fun T => ?_,
    ?_, ?_⟩
  ·
    have e : ∀ l, |(y' l).step_mean| ≤ 2 := fun l => by
      simpa [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, (hy l).2.1] using
        (step_function_structure_entropy_decomposition_determinant.abs_val_le_dist (asymptotic_bounds_and_scaling.sub_unit_trivial A) (y' l) (t l • y l)).trans (growth_moments_bound l)
    have := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => e l)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    rw [hY.mean]; linarith
  ·
    have hD : ∀ l : Λ, d.D (y' l) ≤ (1 + 3 / √(Real.log J)) * (j + 1) *
        (probabilistic_independence_bounds.lo (inv_sq J) l ^ 2 * probabilistic_independence_bounds.log_ratio_expr (inv_sq J)) * z + Real.log J ^ b * Real.log J ^ C :=
      fun l => by
        have := (hy_third_component l).trans (mul_le_mul_of_nonneg_left (hy l).2.2.2.2.1 (t l).2)
        rw [ht] at this
        linarith [mul_le_mul_of_nonneg_right (lam l).2 (pow_nonneg t0.le C)]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hD l
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => probabilistic_independence_bounds.lo (inv_sq J) l ^ 2 * probabilistic_independence_bounds.log_ratio_expr (inv_sq J)] at s
    rw [entropy_bound_function]
    linarith [hY.height T, mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg t0.le b) (pow_nonneg t0.le C)),
      mul_le_mul hcard (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hρ 2) c0)
        (mul_nonneg c0 (sq_nonneg _)) (by positivity)]
  ·
    have e : Real.log J ^ 2 * ((Real.log J)⁻¹ ^ 5 * prime_count_in_range J) = (Real.log J)⁻¹ ^ 3 * prime_count_in_range J := by
      rw [← mul_assoc, show 5 = 2 + 3 from rfl, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ t0.ne',
        one_pow, one_mul]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => (hy l).2.2.2.2.2.1
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have := (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le (s := Finset.univ) (t := option_condition))
    push_cast at this
    linarith [mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg (inv_nonneg.2 t0.le) 5) (Nat.cast_nonneg (prime_count_in_range J)))]
  ·
    intro P h₁ h₂ hP E hE hat
    have hl : ∀ l : Λ, dist (A.field_map P (y' l)) ((𝒥 P h₁ h₂).comb E (t l • fun q : Unit × Λ × Fin n =>
        if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤ 2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) :=
          fun l => by
      have e := mul_le_mul_of_nonneg_left ((hy l).truncated_composition_in_kernel size.unit_avoidance_subset h₁ h₂
        (fun h => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h⟩)) hE hat) (t l).coe_nonneg
      rw [← normed_smul_metric_space.dist_smul_nnreal] at e
      have e' : dist (A.field_map P (y' l)) (t l • A.field_map P (y l)) ≤ 2 := by
        rw [← matroid_structure_entropy_decomposition_determinant_3.proj_smul_x]
        exact ((matroid_structure_entropy_decomposition_determinant_3.map_is_lipschitz_one_lattice_configuration_box_element (P := P)).dist_le_mul _ _).trans (by simpa using growth_moments_bound l)
      rw [(𝒥 P h₁ h₂).transform_smul_linear E _ _ hE]
      have := (dist_triangle _ _ _).trans (add_le_add e' e)
      rw [ht] at this
      linarith [mul_le_mul_of_nonneg_right (lam l).2 field_extension_rational_function_closure]
    rw [(jacket_instance P h₁ h₂).2]; unfold scaled_indicator; rw [single_decomposition_growth_sequence_moments_3]
    refine (hY.red P ((𝒥 P h₁ h₂).comb E) _ (by simpa using (𝒥 P h₁ h₂).transform_smul_linear E 0 0 hE)
      fun u v => (𝒥 P h₁ h₂).additive_cone_pairing_decomposition E u v hE).trans ((add_le_add
        (Finset.sum_le_sum fun l _ => hl l)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 8)) (hY.sc9_nonneg P)))
            (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_right hcard (add_nonneg (add_nonneg zero_le_two
      (mul_nonneg (pow_nonneg t0.le b) field_extension_rational_function_closure)) (Real.sqrt_nonneg _))
end entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
