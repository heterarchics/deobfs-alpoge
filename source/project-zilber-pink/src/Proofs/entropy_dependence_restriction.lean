module

public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

variable {Γ Δ Θ : Type}

namespace independent_family_measure

theorem probability_depends_on_restriction {Z : saturation_set → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (P : Γ → Prop) : probability_x (fun ω => P (Z ω)) = holomorphic_function.probability_x fun x : dependent_fin_family_type I => P (Z (extend_2 I x)) :=
  prob_eq_finite_sum fun _ _ hxy ↦ by simp only [h hxy]

theorem entropy_depends_on_restriction {Z : saturation_set → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    H Z = holomorphic_function.H fun x : dependent_fin_family_type I => Z (extend_2 I x) := by
  classical
  unfold H holomorphic_function.H
  rw [finsum_congr fun c ↦ congrArg Real.negMulLog (probability_depends_on_restriction h (· = c))]
  exact finsum_eq_sum_of_support_subset _ fun _ hc ↦ by_contra fun _ ↦ hc (by simp_all [holomorphic_function.probability_x])

theorem depends_on_pair_independent_family_measure_3 {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {S : Set pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z S)
    (h' : DependsOn Z' S) : DependsOn (pair_height_add Z Z') S :=
  fun _ _ hxy ↦ Prod.ext (h hxy) (h' hxy)

end independent_family_measure

open independent_family_measure

theorem entropy_equals_kernel_entropy {Z : saturation_set → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    H Z = matrix_eq_entrywise I (Setoid.ker Z) := by
  rw [entropy_depends_on_restriction h, eq_quotient_mk]
  exact holomorphic_function.entropy_eq_under_bijection fun _ _ ↦ Quotient.eq

theorem entropy_nonneg_of_random_variable (Z : saturation_set → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ ↦ Real.negMulLog_nonneg (density_nonneg_equidistribution_zeta_properties_3 _) (probability_at_most_one _)

theorem proper_analytic_action_data.H [Fintype Γ] {E : saturation_set → Γ} (h : proper_analytic_action_data E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨⟨I, hI⟩, hu⟩ := h
  rw [entropy_depends_on_restriction hI]
  exact holomorphic_function.entropy_eq_log_card_uniform fun a ↦ (probability_depends_on_restriction hI (· = a)).symm.trans (hu a)

theorem entropy_deterministic_map {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Loc Z) (h' : measurable_wrt Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_depends_on_restriction hI, entropy_depends_on_restriction fun x y hxy ↦ h' x y (hI hxy)]
  exact holomorphic_function.entropy_monotone_under_factor_finite_probability_entropy fun _ _ hxy ↦ h' _ _ hxy

private theorem local_implies_common_finite_dependence {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZ' : Loc Z') :
    ∃ K : Finset pair_index_type_entropy_decomposition_determinant, DependsOn Z (K : Set pair_index_type_entropy_decomposition_determinant) ∧ DependsOn Z' (K : Set pair_index_type_entropy_decomposition_determinant) :=
  let ⟨I, hI⟩ := one_point_weighted_sum_probabilistic_independence_bounds; let ⟨J, left_kernel_of_one_minus_eps⟩ := hZ'
  ⟨I ∪ J, hI.mono (by simp), left_kernel_of_one_minus_eps.mono (by simp)⟩

theorem entropy_pair_subadditivity {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Loc Z) (h' : Loc Z') :
    H (pair_height_add Z Z') ≤ H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := local_implies_common_finite_dependence h h'
  rw [entropy_depends_on_restriction (depends_on_pair_independent_family_measure_3 hK hK'), entropy_depends_on_restriction hK, entropy_depends_on_restriction hK']
  exact holomorphic_function.entropy_pair_subadditivity _ _

theorem Indep.H {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Indep Z Z') : H (pair_height_add Z Z') = H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := local_implies_common_finite_dependence h.1 h.2.1
  have hP := depends_on_pair_independent_family_measure_3 hK hK'
  rw [entropy_depends_on_restriction hP, entropy_depends_on_restriction hK, entropy_depends_on_restriction hK']
  refine holomorphic_function.entropy_pair_additivity_independent fun a b => ?_
  rw [← probability_depends_on_restriction hK (· = a), ← probability_depends_on_restriction hK' (· = b), ← h.2.2 a b]
  exact (probability_depends_on_restriction hP fun p => p.1 = a ∧ p.2 = b).symm

theorem entropy_difference_bound_probabilistic_independence_bounds {Z Z' : saturation_set → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) : H (pair_height_add Z Z') - H Z' ≤
      Real.binEntropy (probability_x fun ω => Z ω ≠ Z' ω) + (probability_x fun ω => Z ω ≠ Z' ω) * Real.log N := by
  classical
  obtain ⟨K, hK, hK'⟩ := local_implies_common_finite_dependence h h'
  set s : Finset Γ := Finset.univ.image fun x => Z (extend_2 K x)
  have hR : Set.range (fun x => Z (extend_2 K x)) = Set.range Z :=
    (Set.range_subset_iff.2 fun x => Set.mem_range_self _).antisymm
      (Set.range_subset_iff.2 fun ω => ⟨coordinate_projection_probabilistic_independence_bounds K ω, depends_on_preserved_under hK ω⟩)
  have hcard : s.card ≤ N := by
    rwa [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hR]
  have nonvanishing_log_representation : Real.log s.card ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h, Real.log_natCast_nonneg]
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcard)
  have hF := holomorphic_function.fano_inequality (fun x => Z (extend_2 K x)) (fun x => Z' (extend_2 K x)) id s
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hP := depends_on_pair_independent_family_measure_3 hK hK'
  simp only [holomorphic_function.conditional_entropy_finite_probability_entropy, id] at hF
  rw [entropy_depends_on_restriction hP, entropy_depends_on_restriction hK', probability_depends_on_restriction hP fun p => p.1 ≠ p.2]
  linarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation
    (holomorphic_function.density_nonneg_equidistribution_zeta_properties_3 fun x => Z (extend_2 K x) ≠ Z' (extend_2 K x))]

theorem entropy_bound_by_cardinality [Fintype Γ] {Z : saturation_set → Γ} (h : Loc Z) (c₀ : Γ) :
    H Z ≤ Real.binEntropy (probability_x fun ω => Z ω ≠ c₀) +
      (probability_x fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨K, hK⟩ := h
  have hF := holomorphic_function.mutual_info_fano_fintype (fun x => Z (extend_2 K x)) (fun _ => ()) fun _ => c₀
  have h0 := holomorphic_function.entropy_upper_bound_log_card fun _ : dependent_fin_family_type K => ()
  simp [holomorphic_function.conditional_entropy_finite_probability_entropy] at hF h0
  rw [entropy_depends_on_restriction hK, probability_depends_on_restriction hK fun c => c ≠ c₀]
  linarith [holomorphic_function.entropy_monotone_under_factor_finite_probability_entropy (Y := fun x => Z (extend_2 K x)) (Z := fun x => (Z (extend_2 K x), ()))
    fun _ _ => congrArg Prod.fst]

end entropy_decomposition_determinant.probabilistic_independence_bounds
