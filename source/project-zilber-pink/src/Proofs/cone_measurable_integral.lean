module
public import Proofs.p_adic_cone_construction
public import Proofs.filtration_complement_element
public import Proofs.finset_sum_cone_lemmas
public import Proofs.zmod_gauss_sum_reduction
public import Proofs.p_adic_grid_approximation
public import Proofs.smooth_integral_distance
public import Proofs.convex_finsum_properties
public import Proofs.entropy_dependence_restriction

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

theorem cone_set_is_measurable : MeasurableSet (support_interval p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (property_of_base_function (p := p)).1.1

theorem bounded_lift_in_cone {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : polynomial_function_family p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨hf.indicator cone_set_is_measurable, ⟨B, ?_⟩⟩, fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self (support_interval p) f μ).trans (hB μ)

abbrev product_distribution_via_fin (a : ℕ → ℝ → ℝ≥0) (p m : ℕ) : ℝ → ℝ≥0 := additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m - a (m + 1))

theorem cone_difference_is_integrable (ha : decreasing_truncated_sequence_prop n a) (m : ℕ) : polynomial_function_family p (product_distribution_via_fin a p m) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact bounded_lift_in_cone ((hm m).sub (hm (m + 1))) ⟨B, fun μ => tsub_le_self.trans (hB m μ)⟩

theorem cone_vanishing_at_index (ha : decreasing_truncated_sequence_prop n a) (m : ℕ) : polynomial_function_family p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact bounded_lift_in_cone (hm m) ⟨B, hB m⟩

theorem cone_sum_decomposition_cone_evaluation_decomposition : mollifier_function_construction S n a E = span_of_finset_pairwise (Finset.range n) fun m => S.G (product_distribution_via_fin a p m) n (m + 1) E := rfl

theorem cone_set_nonempty : convex_cone_with_addition {x | Cone (S.def_dense_subspace_set n E) x} :=
  ⟨Cone.zero, fun c _ hx => Cone.smul c hx, fun _ hx _ hy => Cone.box hx hy⟩

theorem cone_G_element (ha : decreasing_truncated_sequence_prop n a) {m : ℕ} (hm : m < n) : Cone (S.def_dense_subspace_set n E) (S.G (product_distribution_via_fin a p m) n (m + 1) E) :=
  Cone.gen (Or.inl ⟨_, _, cone_difference_is_integrable ha m, hm, rfl⟩)

theorem cone_total_sum_member (ha : decreasing_truncated_sequence_prop n a) : Cone (S.def_dense_subspace_set n E) (mollifier_function_construction S n a E) := by
  rw [cone_sum_decomposition_cone_evaluation_decomposition]
  exact (cone_set_nonempty S).span_of_finset_pairwise fun m hm => cone_G_element S ha (Finset.mem_range.1 hm)

abbrev cone_set_cone_evaluation_decomposition (S : zeta_measure_structure D) (n : ℕ) (E : saturation_set → ZMod (p ^ n)) : Set W.M.F := {x | Cone (S.def_dense_subspace_set n E) x}

theorem additive_cone_evaluation_decomposition (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (m : ℕ) : product_distribution_via_fin (a + b) p m = product_distribution_via_fin a p m + product_distribution_via_fin b p m := by
  funext μ
  simp only [product_distribution_via_fin, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Pi.add_apply]
  by_cases h : μ ∈ support_interval p
  · simp only [Set.indicator_of_mem h, Pi.sub_apply, Pi.add_apply]
    exact (tsub_add_tsub_comm (ha.2.2.1 m μ) (hb.2.2.1 m μ)).symm
  · simp [Set.indicator_of_notMem h]

theorem smul_cone_evaluation_decomposition (t : ℝ≥0) (m : ℕ) : product_distribution_via_fin (t • a) p m = t • product_distribution_via_fin a p m := by
  funext μ
  simp only [product_distribution_via_fin, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases h : μ ∈ support_interval p
  · simp [Set.indicator_of_mem h, mul_tsub]
  · simp [Set.indicator_of_notMem h]

theorem cone_G_zero (j : ℕ) (hj : j ≤ n) (hE : proper_analytic_action_data E) : S.G 0 n j E = 0 := by
  have h := S.g_homogeneous_in_gamma (polynomial_function_family.integrable_zero_2 (p := p)) 0 hj hE
  simpa using h

theorem telescoping_sum_identity_cone_evaluation_decomposition (X : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (X i - X n) = ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * (X m - X (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ i ∈ Finset.range n, (X i - X (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) + n * (X n - X (n + 1)) := by
      rw [Finset.sum_congr rfl fun i _ => (show X i - X (n + 1) = (X i - X n) + (X n - X (n + 1)) by ring),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h, ih]
    push_cast
    ring

theorem double_sum_product_identity (X Y : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n,
        (((min m m' : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y m' - Y (m' + 1))) =
      ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ m ∈ Finset.range n, (((min m n : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y n - Y (n + 1))) =
        (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) := by
      rw [telescoping_sum_identity_cone_evaluation_decomposition, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_left (Finset.mem_range.1 hm).le]
      ring
    have h2 : ∑ m' ∈ Finset.range n, (((min n m' : ℕ) : ℝ) + 1) * ((X n - X (n + 1)) * (Y m' - Y (m' + 1))) =
        (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) := by
      rw [telescoping_sum_identity_cone_evaluation_decomposition, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_right (Finset.mem_range.1 hm).le]
      ring
    have h3 : ∑ i ∈ Finset.range n, (X i - X (n + 1)) * (Y i - Y (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) + (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) +
          (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) + n * ((X n - X (n + 1)) * (Y n - Y (n + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [show (n : ℝ) * ((X n - X (n + 1)) * (Y n - Y (n + 1))) =
        ∑ _i ∈ Finset.range n, ((X n - X (n + 1)) * (Y n - Y (n + 1))) by simp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    conv_lhs => simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ, h3]
    rw [ih, h1, h2, min_self]
    push_cast
    ring

theorem rep_mul_integrable {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) (inverse_measure_on_Ico p) := by
  have := measurable_bdd_above_on_Ico.smooth_function_integrable (m := inverse_measure_on_Ico p) orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p_adic_measure_complement_zero (h.mul h')
  simpa using this

theorem cone_function_integrable {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) : Integrable (fun μ => (γ μ : ℝ)) (inverse_measure_on_Ico p) :=
  measurable_bdd_above_on_Ico.smooth_function_integrable (m := inverse_measure_on_Ico p) orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p_adic_measure_complement_zero h

theorem as_difference (ha : decreasing_truncated_sequence_prop n a) (m : ℕ) (μ : ℝ) :
    (product_distribution_via_fin a p m μ : ℝ) = (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m) μ : ℝ) - additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1)) μ := by
  simp only [product_distribution_via_fin, additive_combinatorics_sieve.predicate_monotone_in_radius_v2]
  by_cases h : μ ∈ support_interval p
  · simp [Set.indicator_of_mem h, NNReal.coe_sub (ha.2.2.1 m μ)]
  · simp [Set.indicator_of_notMem h]

theorem at_n_vanishes (ha : decreasing_truncated_sequence_prop n a) (μ : ℝ) : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a n) μ = 0 := by
  simp [ha.2.2.2 n le_rfl, additive_combinatorics_sieve.predicate_monotone_in_radius_v2]

theorem bounded_measurable_gives_cone_condition {γ : ℝ → ℝ≥0} {j : ℕ} (h_card_sum_2 : Measurable γ) (h_gamma_le_b : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B)
    (hj : j ≤ n) : decreasing_truncated_sequence_prop n (truncate_at_j j γ) := by
  obtain ⟨B, hB⟩ := h_gamma_le_b
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold truncate_at_j; split_ifs
    · exact h_card_sum_2
    · exact measurable_const
  · unfold truncate_at_j; split_ifs
    · exact hB μ
    · exact bot_le
  · unfold truncate_at_j; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · exact bot_le
    · exact le_rfl
  · unfold truncate_at_j; rw [if_neg (by omega)]

theorem cone_coefficient_orthogonality (γ : ℝ → ℝ≥0) (k m : ℕ) :
    product_distribution_via_fin (truncate_at_j (k + 1) γ) p m = if m = k then additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p γ else 0 := by
  funext μ
  simp only [product_distribution_via_fin, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, truncate_at_j]
  by_cases main_conjunction_third_group_holds : m = k
  · subst main_conjunction_third_group_holds; simp
  · rcases Nat.lt_or_gt_of_ne main_conjunction_third_group_holds with h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg main_conjunction_third_group_holds]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg main_conjunction_third_group_holds]; simp

end additive_combinatorics_sieve.Cone
