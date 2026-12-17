module
public import Proofs.cone_relation_decomposition
public import Proofs.cone_evaluation_decomposition
public import Proofs.measure_interpolation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.cone_cross_term_sum_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space additive_combinatorics_sieve.Cone additive_combinatorics_sieve.Cone.Order

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0}


theorem telescoping_sum_partial {f : ℕ → ℝ} {k N : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.range N, (if k ≤ j then f j - f (j + 1) else 0) = f k - f N := by
  have h : ∀ j, (if k ≤ j then f j - f (j + 1) else 0) = f (max k j) - f (max k (j + 1)) := by
    intro j
    split_ifs with hj
    · rw [max_eq_right hj, max_eq_right (by omega)]
    · rw [max_eq_left (by omega), max_eq_left (by omega)]
      ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_range_sub' (fun j => f (max k j)) N]
  simp [max_eq_right hk]

theorem double_sum_min_identity_cone_cross_term_sum_identities {u v : ℕ → ℝ≥0} (hu : Antitone u) (boolean_component_weight : Antitone v) {N : ℕ}
    (h_is_unit_4 : u N = 0) (h_weight_cond : v N = 0) {k k' : ℕ} (hk : k ≤ N) (hk' : k' ≤ N) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.cone_interval_gap_telescoping.cone_interval_gap (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) =
      min (u k) (v k') := by
  have inner : ∀ j, ((∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.cone_interval_gap_telescoping.cone_interval_gap (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) : ℝ≥0) : ℝ) =
      if k ≤ j then ((min (u j) (v k') : ℝ≥0) : ℝ) - ((min (u (j + 1)) (v k') : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [NNReal.coe_sum]
    split_ifs with hj
    · have log_height_bound : ∀ j', (((if k ≤ j ∧ k' ≤ j' then Order.cone_interval_gap_telescoping.cone_interval_gap (u (j + 1)) (u j) (v (j' + 1)) (v j')
            else 0 : ℝ≥0)) : ℝ) =
          if k' ≤ j' then ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ) -
            ((min (u j) (v (j' + 1)) - u (j + 1) : ℝ≥0) : ℝ) else 0 := by
        intro j'
        by_cases hj' : k' ≤ j'
        · simp only [hj, hj', and_self, ↓reduceIte]
          exact Order.cone_interval_gap_telescoping.cone_interval_gap_decomposition (boolean_component_weight (Nat.le_succ j'))
        · simp [hj']
      rw [Finset.sum_congr rfl fun j' _ => log_height_bound j',
        telescoping_sum_partial (f := fun j' => ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ)) hk', h_weight_cond]
      have h1 : (u (j + 1) : ℝ) ≤ u j := NNReal.coe_le_coe.2 (hu (Nat.le_succ j))
      have h2 := (v k').2
      have h3 := (u (j + 1)).2
      simp only [NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_zero]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · exact Finset.sum_eq_zero fun j' _ => by simp [hj]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j _ => inner j,
    telescoping_sum_partial (f := fun j => ((min (u j) (v k') : ℝ≥0) : ℝ)) hk, h_is_unit_4]
  simp

theorem double_sum_min_truncation (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {k k' : ℕ} (hk : k ≤ n + 1)
    (hk' : k' ≤ n + 1) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if k ≤ j ∧ k' ≤ j' then cone_cross_term p a c j j' μ else 0) =
      min (cone_element_selector p a c k μ) (cone_element_selector p c a k' μ) :=
  double_sum_min_identity_cone_cross_term_sum_identities (evaluation_antitone_in_index ha μ) (evaluation_antitone_in_index hc μ) (evaluation_vanishes_beyond_n ha μ) (evaluation_vanishes_beyond_n hc μ) hk hk'

theorem double_sum_strict_min (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then cone_cross_term p a c j j' μ else 0) = min (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ) := by
  rcases le_or_gt i n with hi | hi
  · have h := double_sum_min_truncation (p := p) ha hc (k := i + 1) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff] at h
    rw [h]
    simp [cone_element_selector]
  · rw [ha.2.2.2 i hi.le, hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [cone_eval_on_support])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ (i < j ∧ i < j') from fun h => by omega, ↓reduceIte]

theorem single_sum_strict_j (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then cone_cross_term p a c j j' μ else 0) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := double_sum_min_truncation (p := p) ha hc (k := i + 1) (k' := 0) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, and_true] at h
    rw [h, min_eq_left ((evaluation_antitone_in_index ha μ (Nat.zero_le _)).trans (evaluation_zero_symmetric (a := a) (c := c) μ).le)]
    simp [cone_element_selector]
  · rw [ha.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [cone_eval_on_support])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ i < j from fun h => by omega, ↓reduceIte]

theorem single_sum_strict_jprime (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then cone_cross_term p a c j j' μ else 0) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := double_sum_min_truncation (p := p) ha hc (k := 0) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, true_and] at h
    rw [h, min_eq_right ((evaluation_antitone_in_index hc μ (Nat.zero_le _)).trans (evaluation_zero_symmetric (a := a) (c := c) μ).ge)]
    simp [cone_element_selector]
  · rw [hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' hj' => ?_).trans (by simp [cone_eval_on_support])
    simp only [Finset.mem_range] at hj'
    simp only [show ¬ i < j' from fun h => by omega, ↓reduceIte]




theorem nonneg_cone_cross_term_sum_identities (γ γ' : ℝ → ℝ≥0) : 0 ≤ inner_product_module_map_teichmuller p γ γ' := by
  unfold inner_product_module_map_teichmuller
  exact integral_nonneg fun μ => by positivity

theorem zero_left_cone_cross_term_sum_identities (γ : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p 0 γ = 0 := by
  rw [norm_interpolation_bounds.pairing_symmetric_measure_interpolation_bounds, norm_interpolation_bounds.measure_zero_of_zero_argument]

theorem support_identity_cone_cross_term_sum_identities {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ open_interval_one_to_p p, γ μ = 0) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ = γ := by
  funext μ
  rw [cone_eval_on_support]
  split_ifs with hμ
  · rfl
  · exact (h μ hμ).symm

theorem integrable_of_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (B : ℝ≥0) (hB : ∀ μ, f μ ≤ B) :
    approximation_transfer_3 p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) := by
  refine ⟨⟨measurable_p_norm hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [cone_eval_on_support, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (le_each_member f μ).trans (hB μ)

theorem seq_term_integrable (ha : decreasing_truncated_sequence_prop n a) (i : ℕ) : approximation_transfer_3 p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  exact integrable_of_bounded (ha.1 i) B (hB i)

theorem seq_diff_integrable (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e) (i : ℕ) :
    approximation_transfer_3 p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i)) := by
  obtain ⟨B, hB⟩ := hb.2.1
  exact integrable_of_bounded ((hb.1 i).sub (he.1 i)) B fun μ => tsub_le_self.trans (hB i μ)

theorem additive_cone_cross_term_sum_identities (f g : ℝ → ℝ≥0) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f + g) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g := by
  funext μ
  simp only [Pi.add_apply, cone_eval_on_support]
  split_ifs <;> simp

theorem subtraction_rule {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ open_interval_one_to_p p, g μ ≤ f μ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f - g) := by
  funext μ
  simp only [Pi.add_apply, Pi.sub_apply, cone_eval_on_support]
  split_ifs with hμ
  · exact (add_tsub_cancel_of_le (h μ hμ)).symm
  · simp

theorem right_additive {δ γ γ' : ℝ → ℝ≥0} (hδ : approximation_transfer_3 p δ) (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') :
    inner_product_module_map_teichmuller p δ (γ + γ') = inner_product_module_map_teichmuller p δ γ + inner_product_module_map_teichmuller p δ γ' :=
  p_functional_additive_in_second_arg hγ.1 hγ'.1 hδ.1

theorem partial_sum_formula_cone_cross_term_sum_identities {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (k : ℕ) (f : ℕ → ℝ → ℝ≥0) :
    cross_sum_p_adic p n (truncate_at_j k γ) f = ∑ i ∈ Finset.range n, if i < k then inner_product_module_map_teichmuller p γ (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i)) else 0 := by
  unfold cross_sum_p_adic
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [truncate_at_j]
  split_ifs
  · rw [support_identity_cone_cross_term_sum_identities hγ.2]
  · rw [show additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (0 : ℝ → ℝ≥0) = 0 from support_identity_cone_cross_term_sum_identities fun _ _ => rfl, zero_left_cone_cross_term_sum_identities]

theorem left_additive {δ γ γ' : ℝ → ℝ≥0} (hδ : approximation_transfer_3 p δ) (hγ : approximation_transfer_3 p γ) (hγ' : approximation_transfer_3 p γ') :
    inner_product_module_map_teichmuller p (γ + γ') δ = inner_product_module_map_teichmuller p γ δ + inner_product_module_map_teichmuller p γ' δ := by
  rw [norm_interpolation_bounds.pairing_symmetric_measure_interpolation_bounds, right_additive hδ hγ hγ', norm_interpolation_bounds.pairing_symmetric_measure_interpolation_bounds, norm_interpolation_bounds.pairing_symmetric_measure_interpolation_bounds δ]

theorem rearrangement_inequality {x y : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) (hy : decreasing_truncated_sequence_prop n y) (hb : decreasing_truncated_sequence_prop n b)
    (he : decreasing_truncated_sequence_prop n e) (hyx : ∀ i, ∀ μ ∈ open_interval_one_to_p p, y i μ ≤ x i μ) (h_remainder_12 : ∀ i, ∀ μ ∈ open_interval_one_to_p p, e i μ ≤ b i μ) :
    cross_sum_p_adic p n x e + cross_sum_p_adic p n y b ≤ cross_sum_p_adic p n x b + cross_sum_p_adic p n y e := by
  unfold cross_sum_p_adic
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have indexed_family_pullback_along_sigma := seq_term_integrable (p := p) hy i
  have pE := seq_term_integrable (p := p) he i
  have apply_endomorphism_to_poly_coefficients := seq_diff_integrable (p := p) hb he i
  have ideal_comap_inl := seq_diff_integrable (p := p) hx hy i
  have h_seq_integrable := seq_term_integrable (p := p) hx i
  have hxe : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (x i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (y i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (x i - y i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) := by
    rw [subtraction_rule (hyx i), left_additive pE indexed_family_pullback_along_sigma ideal_comap_inl]
  have hxd : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (x i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i)) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (y i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (x i - y i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i)) := by
    rw [subtraction_rule (hyx i), left_additive apply_endomorphism_to_poly_coefficients indexed_family_pullback_along_sigma ideal_comap_inl]
  have hxb : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (x i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i)) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (x i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (x i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i)) := by
    rw [subtraction_rule (h_remainder_12 i), right_additive h_seq_integrable pE apply_endomorphism_to_poly_coefficients]
  have hyb : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (y i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i)) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (y i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (y i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i)) := by
    rw [subtraction_rule (h_remainder_12 i), right_additive indexed_family_pullback_along_sigma pE apply_endomorphism_to_poly_coefficients]
  have := nonneg_cone_cross_term_sum_identities (p := p) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (x i - y i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i))
  linarith

theorem pairwise_meet_sum_decomposition (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (hca : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ) (h_remainder_12 : ∀ i, ∀ μ ∈ open_interval_one_to_p p, e i μ ≤ b i μ) :
    cross_sum_p_adic p n a e + cross_sum_p_adic p n c b =
      cross_sum_p_adic p n (a + c) e + ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m ⊓ c m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b m - e m)) := by
  unfold cross_sum_p_adic
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have analytic_apply_shift := seq_term_integrable (p := p) ha i
  have weierstrass_rhs_toK := seq_term_integrable (p := p) hc i
  have pE := seq_term_integrable (p := p) he i
  have apply_endomorphism_to_poly_coefficients := seq_diff_integrable (p := p) hb he i
  have exists_orthogonal_nilpotent_element : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i ⊓ c i) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) := by
    funext μ
    simp only [cone_eval_on_support, Pi.inf_apply]
    split_ifs with hμ
    · exact inf_eq_right.2 (hca i μ hμ)
    · rfl
  have hac : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((a + c) i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) := by
    rw [Pi.add_apply, additive_cone_cross_term_sum_identities, left_additive pE analytic_apply_shift weierstrass_rhs_toK]
  have hcb : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i)) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i)) := by
    rw [subtraction_rule (h_remainder_12 i), right_additive weierstrass_rhs_toK pE apply_endomorphism_to_poly_coefficients]
  rw [exists_orthogonal_nilpotent_element, hac, hcb]
  ring

theorem conditional_indicator_preserves_property {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (P : Prop) [Decidable P] :
    approximation_transfer_3 p (fun μ => if P then γ μ else 0) := by
  by_cases h : P
  · simpa [h] using hγ
  · simp only [h, ite_false]
    exact approximation_transfer_3.zero_2 (p := p)

theorem conditional_pairing_splits (δ γ : ℝ → ℝ≥0) (P : Prop) [Decidable P] :
    inner_product_module_map_teichmuller p δ (fun μ => if P then γ μ else 0) = if P then inner_product_module_map_teichmuller p δ γ else 0 := by
  by_cases h : P
  · simp [h]
  · simp only [h, ite_false]
    exact norm_interpolation_bounds.measure_zero_of_zero_argument δ

theorem pairing_distributes_over_double_sum {δ : ℝ → ℝ≥0} (hδ : approximation_transfer_3 p δ) (s t : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0)
    (hg : ∀ j j', approximation_transfer_3 p (g j j')) :
    ∑ j ∈ s, ∑ j' ∈ t, inner_product_module_map_teichmuller p δ (g j j') = inner_product_module_map_teichmuller p δ (fun μ => ∑ j ∈ s, ∑ j' ∈ t, g j j' μ) := by
  rw [← Finset.sum_product' (f := fun j j' => inner_product_module_map_teichmuller p δ (g j j')),
    ← norm_interpolation_bounds.measure_additive_over_finset_sum hδ (fun x _ => hg x.1 x.2)]
  congr 1
  funext μ
  rw [Finset.sum_apply, ← Finset.sum_product' (f := fun j j' => g j j' μ)]

theorem double_sum_meet_decomposition (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (h_remainder_12 : ∀ i, ∀ μ ∈ open_interval_one_to_p p, e i μ ≤ b i μ)
    (hI1 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then cone_cross_term p a c j j' μ else 0) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ)
    (hI2 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then cone_cross_term p a c j j' μ else 0) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ)
    (I_cubed_eq_neg_I : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then cone_cross_term p a c j j' μ else 0) = min (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) μ)) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (cross_sum_p_adic p n (truncate_at_j (max j j') (cone_cross_term p a c j j')) e + cross_sum_p_adic p n (truncate_at_j (min j j') (cone_cross_term p a c j j')) b) =
      cross_sum_p_adic p n (a + c) e + ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m ⊓ c m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b m - e m)) := by
  have hγ : ∀ j j', approximation_transfer_3 p (cone_cross_term p a c j j') := cross_term_satisfies_property ha hc
  have key : ∀ j j', cross_sum_p_adic p n (truncate_at_j (max j j') (cone_cross_term p a c j j')) e +
      cross_sum_p_adic p n (truncate_at_j (min j j') (cone_cross_term p a c j j')) b =
      ∑ i ∈ Finset.range n, (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) (fun μ => if i < j then cone_cross_term p a c j j' μ else 0) +
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) (fun μ => if i < j' then cone_cross_term p a c j j' μ else 0) +
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i)) (fun μ => if i < j ∧ i < j' then cone_cross_term p a c j j' μ else 0)) := by
    intro j j'
    rw [partial_sum_formula_cone_cross_term_sum_identities (hγ j j'), partial_sum_formula_cone_cross_term_sum_identities (hγ j j'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conditional_pairing_splits, conditional_pairing_splits, conditional_pairing_splits]
    have hB : inner_product_module_map_teichmuller p (cone_cross_term p a c j j') (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i)) = inner_product_module_map_teichmuller p (cone_cross_term p a c j j') (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)) +
        inner_product_module_map_teichmuller p (cone_cross_term p a c j j') (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i)) := by
      rw [subtraction_rule (h_remainder_12 i), right_additive (hγ j j') (seq_term_integrable he i) (seq_diff_integrable hb he i)]
    rw [hB, norm_interpolation_bounds.pairing_symmetric_measure_interpolation_bounds (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)), norm_interpolation_bounds.pairing_symmetric_measure_interpolation_bounds (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i))]
    simp only [lt_max_iff, lt_min_iff]
    by_cases h1 : i < j <;> by_cases h2 : i < j' <;> (simp [h1, h2]; try ring)
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => key j j']
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  unfold cross_sum_p_adic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib]
  have pE := seq_term_integrable (p := p) he i
  have apply_endomorphism_to_poly_coefficients := seq_diff_integrable (p := p) hb he i
  have s1 := pairing_distributes_over_double_sum pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j then cone_cross_term p a c j j' μ else 0) (fun j j' => conditional_indicator_preserves_property (hγ j j') _)
  have s2 := pairing_distributes_over_double_sum pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j' then cone_cross_term p a c j j' μ else 0) (fun j j' => conditional_indicator_preserves_property (hγ j j') _)
  have main_theorem_chain_2_main_implication_chains := pairing_distributes_over_double_sum apply_endomorphism_to_poly_coefficients (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j ∧ i < j' then cone_cross_term p a c j j' μ else 0) (fun j j' => conditional_indicator_preserves_property (hγ j j') _)
  beta_reduce at s1 s2 main_theorem_chain_2_main_implication_chains
  rw [s1, s2, main_theorem_chain_2_main_implication_chains, show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then cone_cross_term p a c j j' μ else 0)) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) from funext (hI1 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then cone_cross_term p a c j j' μ else 0)) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) from funext (hI2 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then cone_cross_term p a c j j' μ else 0)) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i ⊓ c i) from ?_]
  · rw [Pi.add_apply, additive_cone_cross_term_sum_identities, left_additive pE (seq_term_integrable ha i) (seq_term_integrable hc i), norm_interpolation_bounds.pairing_symmetric_measure_interpolation_bounds (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)),
      norm_interpolation_bounds.pairing_symmetric_measure_interpolation_bounds (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e i)), norm_interpolation_bounds.pairing_symmetric_measure_interpolation_bounds (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i - e i))]
  · funext μ
    rw [I_cubed_eq_neg_I i μ]
    simp only [cone_eval_on_support, Pi.inf_apply]
    split_ifs <;> simp


end additive_combinatorics_sieve.cone_cross_term_sum_identities
