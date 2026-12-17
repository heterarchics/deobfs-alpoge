module
public import Proofs.cone_relation_decomposition
public import Proofs.moment_double_factorial
public import Proofs.cone_condition_distance
public import Proofs.equidistribution_mod_p

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

def cone_lower_sequence (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0
  | 0 => a 0
  | m + 1 => fun μ => min (a (m + 1) μ) ((a (m + 1) μ + c m μ) / 2)

def cone_upper_sequence (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => max (c m μ) ((a (m + 1) μ + c m μ) / 2)

def cone_energy_sum (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m))

private theorem cone_lower_preserves_bound (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop n c) : decreasing_truncated_sequence_prop (n + 1) (cone_lower_sequence a c) := by
  obtain ⟨admissible_from_relation, ⟨A, hA⟩, twisted_section, complex_norm_bound⟩ := ha
  obtain ⟨map_ofReal_formula, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact admissible_from_relation 0
    | succ m => exact (admissible_from_relation (m + 1)).min (((admissible_from_relation (m + 1)).add (map_ofReal_formula m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (twisted_section 0 μ)
    | succ m =>
      exact min_le_min (twisted_section (m + 1) μ) (by gcongr; exacts [twisted_section (m + 1) μ, ac m μ])
  · cases m with
    | zero => omega
    | succ m =>
      funext μ
      simp [cone_lower_sequence, complex_norm_bound (m + 1) hm]

private theorem cone_upper_preserves_bound (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop n c) : decreasing_truncated_sequence_prop (n + 1) (cone_upper_sequence a c) := by
  obtain ⟨admissible_from_relation, ⟨A, hA⟩, twisted_section, complex_norm_bound⟩ := ha
  obtain ⟨map_ofReal_formula, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (map_ofReal_formula m).max (((admissible_from_relation (m + 1)).add (map_ofReal_formula m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [twisted_section (m + 1) μ, ac m μ])
  · funext μ
    simp [cone_upper_sequence, zc m (by omega), complex_norm_bound (m + 1) (by omega)]

private theorem cone_lower_le_upper (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : cone_lower_sequence a c (m + 1) μ ≤ cone_upper_sequence a c m μ :=
  (min_le_right _ _).trans (le_max_right _ _)

variable {E₁ E₂ : saturation_set → ZMod (p ^ (n + 1))}

private theorem cone_midpoint_energy_identity (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop n c) :
    defect_log p (n + 1) a (cone_lower_sequence a c) + defect_log p (n + 1) c (cone_upper_sequence a c) = cone_energy_sum p n a c / 2 := by
  have key : ∀ m, l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1))) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_lower_sequence a c (m + 1))) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m)) / 4 ∧
      l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_upper_sequence a c m)) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m)) / 4 := by
    intro m
    constructor
    · simp only [l2_distance_squared, inner_product_module_map_teichmuller]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ support_interval p
      · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem h, Pi.sub_apply, cone_lower_sequence]
        rw [cone_monotonicity_and_distance_bounds.min_minus_x_squared_identity]
        ring
      · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, h]
    · simp only [l2_distance_squared, inner_product_module_map_teichmuller]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ support_interval p
      · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem h, Pi.sub_apply, cone_upper_sequence]
        rw [cone_monotonicity_and_distance_bounds.max_minus_y_squared_identity]
        ring
      · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, h]
  have h0 : l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a 0)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_lower_sequence a c 0)) = 0 := by
    simp [cone_lower_sequence, l2_distance_squared]
  have hn : l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c n)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_upper_sequence a c n)) = 0 := by
    have h1 : c n = 0 := hc.2.2.2 n le_rfl
    have h2 : a (n + 1) = 0 := ha.2.2.2 (n + 1) le_rfl
    have h3 : cone_upper_sequence a c n = 0 := by
      funext μ
      simp [cone_upper_sequence, h1, h2]
    simp [l2_distance_squared, h1, h3, additive_combinatorics_sieve.predicate_monotone_in_radius_v2]
  unfold defect_log cone_energy_sum
  rw [Finset.sum_range_succ', Finset.sum_range_succ, h0, hn, add_zero, add_zero, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(key m).1, (key m).2]
  ring

private theorem cone_convolution_shift_invariance (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop n c) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mollifier_function_construction S (n + 1) (cone_lower_sequence a c) (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂
        mollifier_function_construction S (n + 1) (cone_upper_sequence a c) E₂ =
      mollifier_function_construction S (n + 1) (cone_lower_sequence a c) E₁ ⊞₂ mollifier_function_construction S (n + 1) (cone_upper_sequence a c) E₂ := by
  have h := cone_shift_invariance_cone_evaluation_decomposition S (cone_lower_preserves_bound ha hc) (cone_upper_preserves_bound ha hc) 1
    (fun m μ _ => by simpa using cone_lower_le_upper a c m μ) β (κ : ZMod (p ^ (n + 1))) hE
  simpa using h

private theorem cone_midpoint_distance_squared (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop n c) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    dist (mollifier_function_construction S (n + 1) a E₁ ⊞₂ mollifier_function_construction S (n + 1) c E₂)
        (mollifier_function_construction S (n + 1) (cone_lower_sequence a c) E₁ ⊞₂ mollifier_function_construction S (n + 1) (cone_upper_sequence a c) E₂) ^ 2 = cone_energy_sum p n a c / 2 ∧
      dist (mollifier_function_construction S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ mollifier_function_construction S (n + 1) c E₂)
        (mollifier_function_construction S (n + 1) (cone_lower_sequence a c) E₁ ⊞₂ mollifier_function_construction S (n + 1) (cone_upper_sequence a c) E₂) ^ 2 = cone_energy_sum p n a c / 2 := by
  have hc1 := cone_monotonicity_and_distance_bounds.cone_condition_monotone_in_n hc (Nat.le_succ n)
  have hA := cone_lower_preserves_bound ha hc
  have hC := cone_upper_preserves_bound ha hc
  constructor
  · rw [cone_monotonicity_and_distance_bounds.dist_sum_bound_under_cone S ha hA hc1 hC hE, cone_midpoint_energy_identity ha hc]
  · rw [← cone_convolution_shift_invariance S ha hc hE β κ,
      cone_monotonicity_and_distance_bounds.dist_sum_bound_under_cone S ha hA hc1 hC (cone_pairing_decomposition.independence_add_right hE β _), cone_midpoint_energy_identity ha hc]

private theorem cone_distance_lower_bound (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop n c) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * cone_energy_sum p n a c ≤
      dist (mollifier_function_construction S (n + 1) a E₁ ⊞₂ mollifier_function_construction S (n + 1) c E₂)
        (mollifier_function_construction S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ mollifier_function_construction S (n + 1) c E₂) ^ 2 := by
  unfold cone_energy_sum
  exact additive_combinatorics_sieve.convolution_product_pairing.dist_lower_bound_sum S ha hc hE β κ

theorem cone_midpoint_identity_cone_evaluation_decomposition_2 (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop n c) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mid (mollifier_function_construction S (n + 1) a E₁ ⊞₂ mollifier_function_construction S (n + 1) c E₂)
        (mollifier_function_construction S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ mollifier_function_construction S (n + 1) c E₂) =
      mollifier_function_construction S (n + 1) (cone_lower_sequence a c) E₁ ⊞₂ mollifier_function_construction S (n + 1) (cone_upper_sequence a c) E₂ := by
  have h := cone_midpoint_distance_squared S ha hc hE β κ
  exact cone_monotonicity_and_distance_bounds.midpoint_from_equal_dist h.1 h.2 (cone_distance_lower_bound S ha hc hE β κ)

private def lift_zmod_cone_evaluation_decomposition (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : ZMod (p ^ (n + 1)) :=
  ((f.val + p ^ n * t.val : ℕ) : ZMod (p ^ (n + 1)))

private theorem lift_zmod_val_bound (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : f.val + p ^ n * t.val < p ^ (n + 1) := by
  have hf : f.val < p ^ n := ZMod.val_lt f
  have ht : t.val < p := ZMod.val_lt t
  calc f.val + p ^ n * t.val < p ^ n + p ^ n * t.val := by omega
    _ = p ^ n * (t.val + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ ht
    _ = p ^ (n + 1) := (pow_succ p n).symm

private theorem lift_zmod_val_eq (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) :
    (lift_zmod_cone_evaluation_decomposition n f t).val = f.val + p ^ n * t.val :=
  ZMod.val_cast_of_lt (lift_zmod_val_bound n f t)

private theorem lift_zmod_injective (n : ℕ) {f f' : ZMod (p ^ n)} {t t' : ZMod p} (h : lift_zmod_cone_evaluation_decomposition n f t = lift_zmod_cone_evaluation_decomposition n f' t') :
    f = f' ∧ t = t' := by
  have boolean_component_weight := congrArg ZMod.val h
  rw [lift_zmod_val_eq, lift_zmod_val_eq] at boolean_component_weight
  have hf : f.val < p ^ n := ZMod.val_lt f
  have hf' : f'.val < p ^ n := ZMod.val_lt f'
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h1 : f.val = f'.val := by
    have := congrArg (· % p ^ n) boolean_component_weight
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at this
    exact this
  have h2 : t.val = t'.val := by
    have := congrArg (· / p ^ n) boolean_component_weight
    simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hf', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem lift_zmod_projection (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : truncated_composition_in_kernel p n (lift_zmod_cone_evaluation_decomposition n f t) = f := by
  unfold truncated_composition_in_kernel
  rw [lift_zmod_val_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private def cone_lift_pair (n : ℕ) (x : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ZMod p)) :
    ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) :=
  (lift_zmod_cone_evaluation_decomposition n x.1.1 x.2.1, lift_zmod_cone_evaluation_decomposition n x.1.2 x.2.2)

private theorem cone_lift_pair_bijective (n : ℕ) : Function.Bijective (cone_lift_pair (p := p) n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
  · obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := x
    obtain ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ := y
    simp only [cone_lift_pair, Prod.mk.injEq] at h
    obtain ⟨e₁, e₂⟩ := lift_zmod_injective n h.1
    obtain ⟨e₃, e₄⟩ := lift_zmod_injective n h.2
    subst e₁ e₂ e₃ e₄
    rfl
  · simp only [Fintype.card_prod, ZMod.card]
    ring

private theorem zmod_lift_decomposition {F₁ F₂ : saturation_set → ZMod (p ^ n)} (hF : proper_analytic_action_data (pair_height_add F₁ F₂)) :
    ∃ E₁ E₂ : saturation_set → ZMod (p ^ (n + 1)), proper_analytic_action_data (pair_height_add E₁ E₂) ∧ truncated_composition_in_kernel p n ∘ E₁ = F₁ ∧ truncated_composition_in_kernel p n ∘ E₂ = F₂ := by
  obtain ⟨T, hT, hi⟩ := integer_module_rank_bound (ZMod p × ZMod p) hF.1
  have hX : proper_analytic_action_data (pair_height_add (pair_height_add F₁ F₂) T) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hF, hT, hi.symm⟩
  have hU := independent_family_measure.equiv_preserves_valid_config hX (Equiv.ofBijective _ (cone_lift_pair_bijective (p := p) n))
  refine ⟨fun ω => lift_zmod_cone_evaluation_decomposition n (F₁ ω) (T ω).1, fun ω => lift_zmod_cone_evaluation_decomposition n (F₂ ω) (T ω).2, hU, ?_, ?_⟩
  · funext ω
    exact lift_zmod_projection n _ _
  · funext ω
    exact lift_zmod_projection n _ _

private theorem cone_lower_sequence_closed_under_predicate (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) : decreasing_truncated_sequence_prop n (cone_lower_sequence a c) := by
  obtain ⟨admissible_from_relation, ⟨A, hA⟩, twisted_section, complex_norm_bound⟩ := ha
  obtain ⟨map_ofReal_formula, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact admissible_from_relation 0
    | succ m => exact (admissible_from_relation (m + 1)).min (((admissible_from_relation (m + 1)).add (map_ofReal_formula m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (twisted_section 0 μ)
    | succ m =>
      exact min_le_min (twisted_section (m + 1) μ) (by gcongr; exacts [twisted_section (m + 1) μ, ac m μ])
  · cases m with
    | zero => exact complex_norm_bound 0 hm
    | succ m =>
      funext μ
      simp [cone_lower_sequence, complex_norm_bound (m + 1) hm]

private theorem cone_upper_sequence_closed_under_predicate (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) : decreasing_truncated_sequence_prop n (cone_upper_sequence a c) := by
  obtain ⟨admissible_from_relation, ⟨A, hA⟩, twisted_section, complex_norm_bound⟩ := ha
  obtain ⟨map_ofReal_formula, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (map_ofReal_formula m).max (((admissible_from_relation (m + 1)).add (map_ofReal_formula m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [twisted_section (m + 1) μ, ac m μ])
  · funext μ
    simp [cone_upper_sequence, zc m hm, complex_norm_bound (m + 1) (by omega)]

private theorem cone_sum_invariance_under_lift {x : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) {L : saturation_set → ZMod (p ^ (n + 1))} (hL : proper_analytic_action_data L)
    {F : saturation_set → ZMod (p ^ n)} (hF : truncated_composition_in_kernel p n ∘ L = F) : mollifier_function_construction S (n + 1) x L = mollifier_function_construction S n x F := by
  rw [(cone_level_compatibility S hx (Nat.le_succ n) hL).2, hF]

theorem cone_midpoint_identity_cone_evaluation_decomposition_3 {F₁ F₂ : saturation_set → ZMod (p ^ n)} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hF : proper_analytic_action_data (pair_height_add F₁ F₂))
    (β κ : (ZMod (p ^ n))ˣ) :
    mid (mollifier_function_construction S n a F₁ ⊞₂ mollifier_function_construction S n c F₂)
        (mollifier_function_construction S n a (fun ω => β * F₁ ω + (p : ZMod (p ^ n)) * κ * F₂ ω) ⊞₂ mollifier_function_construction S n c F₂) =
      mollifier_function_construction S n (cone_lower_sequence a c) F₁ ⊞₂ mollifier_function_construction S n (cone_upper_sequence a c) F₂ := by
  obtain ⟨E₁, E₂, hE, h₁, h₂⟩ := zmod_lift_decomposition hF
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  obtain ⟨β', hβ⟩ := ZMod.unitsMap_surjective hd β
  obtain ⟨κ', hκ⟩ := ZMod.unitsMap_surjective hd κ
  have hr : ∀ y : ZMod (p ^ (n + 1)), truncated_composition_in_kernel p n y = ZMod.castHom hd (ZMod (p ^ n)) y :=
    fun y => equals_cast_hom (Nat.le_succ n) y
  have hβ' : truncated_composition_in_kernel p n (β' : ZMod (p ^ (n + 1))) = β := by
    rw [hr, ← hβ, ZMod.unitsMap_val]; rfl
  have hκ' : truncated_composition_in_kernel p n (κ' : ZMod (p ^ (n + 1))) = κ := by
    rw [hr, ← hκ, ZMod.unitsMap_val]; rfl
  have hp' : truncated_composition_in_kernel p n ((p : ℕ) : ZMod (p ^ (n + 1))) = ((p : ℕ) : ZMod (p ^ n)) := by
    rw [hr, map_natCast]
  have h_approx_cond_3 : truncated_composition_in_kernel p n ∘ (fun ω => (β' : ZMod (p ^ (n + 1))) * E₁ ω + (p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))) * E₂ ω) =
      fun ω => (β : ZMod (p ^ n)) * F₁ ω + (p : ZMod (p ^ n)) * (κ : ZMod (p ^ n)) * F₂ ω := by
    funext ω
    have e₁ : truncated_composition_in_kernel p n (E₁ ω) = F₁ ω := congrFun h₁ ω
    have e₂ : truncated_composition_in_kernel p n (E₂ ω) = F₂ ω := congrFun h₂ ω
    simp only [Function.comp_apply]
    rw [reduction_additive (Nat.le_succ n), residue_map_multiplicative_valuation_subring_residue_4 (Nat.le_succ n), residue_map_multiplicative_valuation_subring_residue_4 (Nat.le_succ n), residue_map_multiplicative_valuation_subring_residue_4 (Nat.le_succ n),
      hβ', hκ', hp', e₁, e₂]
  have hA := cone_lower_sequence_closed_under_predicate ha hc
  have hC := cone_upper_sequence_closed_under_predicate ha hc
  have hs := (cone_pairing_decomposition.independence_add_right hE β' ((p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))))).prod_fst_x
  have h := cone_midpoint_identity_cone_evaluation_decomposition_2 S (cone_monotonicity_and_distance_bounds.cone_condition_monotone_in_n ha (Nat.le_succ n)) hc hE β' κ'
  rw [cone_sum_invariance_under_lift S ha hE.prod_fst_x h₁, cone_sum_invariance_under_lift S hc hE.snd h₂, cone_sum_invariance_under_lift S hA hE.prod_fst_x h₁,
    cone_sum_invariance_under_lift S hC hE.snd h₂] at h
  rw [cone_sum_invariance_under_lift S ha (by simpa only [mul_assoc] using hs) h_approx_cond_3] at h
  exact h

end additive_combinatorics_sieve.Cone
