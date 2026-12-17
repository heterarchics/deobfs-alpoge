import Proofs.tower_equidistribution_conjectures
import Proofs.zeta_tower_measure_lift
import Proofs.gaussian_tail_independence
import Proofs.p_m_module_generator
import Proofs.zeta_energy_indicator
import Proofs.lattice_valuation_preservation
import Proofs.step_function_infimum

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2 entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.gaussian_flat_zeta

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → product_finite_type → ZMod (p ^ n)}

section cone_truncation_and_extension
variable (d : filtered_measure_data ζ κ j E)

private theorem teichmuller_repr_base_case (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    map_field_element (d.b.log_cubed_bound β) ((d.b.X β).ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) i)) = ζ E (indicator_pair_gaussian_flat_zeta_2 n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [zero_eq_bot_module_map_teichmuller, (d.b.X β).f_is_additive.bot, indicator_pair_zero_index, zeta_E_zero h d.pair_AD_satisfies, map_field_element, finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [zeta_E_indicator_reduction h d.pair_AD_satisfies _ ⟨i, lt⟩, submodule_transfer_map] using
      d.b.h_index_le_j β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem teichmuller_repr_shifted_case (β : σ) {i : ℕ} (hi : i ≤ j β) :
    map_field_element (d.b.log_cubed_bound β) ((d.b.X β).ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 1) (i + 1))) = ζ E (indicator_pair_gaussian_flat_zeta_2 n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.pair_element_is_X β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (zeta_E_indicator_reduction h d.pair_AD_satisfies (β, true) ⟨i, _⟩).symm

private theorem teichmuller_lift_up (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.mapped_generator β z).up = map_field_element (d.b.log_cubed_bound β) ((d.b.X β).ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 + z • single_finsupp_probabilistic_independence_bounds 1) (j β + 1))) :=
  congrArg (map_field_element (d.b.log_cubed_bound β)) ((d.b.X β).element_up_equals_zeta z)

private theorem teichmuller_lift_zero_power_of_two_bounds (β : σ) :
    (d.mapped_generator β 0).up = map_field_element (d.b.log_cubed_bound β) ((d.b.X β).ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (j β + 1))) := by
  rw [teichmuller_lift_up, _root_.zero_smul, add_zero]

private def teichmuller_pair_def : σ × Bool → entropy_decomposition_determinant.module_map_teichmuller.filtration_pair W.M
  | (β, false) => d.mapped_generator β 0
  | (β, true) => d.mapped_secondary_generator β

private theorem teichmuller_pair_up_identity : ∀ q, (teichmuller_pair_def d q).up = ζ E (indicator_pair_gaussian_flat_zeta_2 n q (j q.1 + 1))
  | (β, false) => (teichmuller_lift_zero_power_of_two_bounds d β).trans (teichmuller_repr_base_case d β le_rfl)
  | (β, true) => teichmuller_repr_shifted_case d β le_rfl

private def product_measure_construction_power_of_two_bounds : measure_cell_structure (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.C.reindex_T (flat σ) (flat σ).measurable

private theorem exists_Lp_embedding_with_inner_product : ∃ f : σ × Bool → Lp ℝ 2 (product_measure_construction_power_of_two_bounds d).ν,
    (∀ q, f q =ᵐ[(product_measure_construction_power_of_two_bounds d).ν] fun x => x q) ∧
      ∀ q, (product_measure_construction_power_of_two_bounds d).tag_of (f q) = ζ E (indicator_pair_gaussian_flat_zeta_2 n q (j q.1 + 1)) := by
  have cells : ∀ q a, (product_measure_construction_power_of_two_bounds d).cell {x | a ≤ x q} = (teichmuller_pair_def d q).up.step a ∧
      (product_measure_construction_power_of_two_bounds d).cell {x | a ≤ -x q} = (teichmuller_pair_def d q).eval_composed_with_w_nonzero.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.product_measure_property_witt_vector_measure.cell_step_eq β a, d.product_measure_property_witt_vector_measure.cell_partition β a⟩
    · exact ⟨d.product_measure_property_witt_vector_measure.cell_characterization β a, d.product_measure_property_witt_vector_measure.cell_eq_step β a⟩
  choose f hf tag_of _ using step_function_structure_entropy_decomposition_determinant.nonzero_fibonacci_coefficient (product_measure_construction_power_of_two_bounds d) cells
  exact ⟨f, hf, fun q => (tag_of q).trans (teichmuller_pair_up_identity d q)⟩

include d in
private theorem convolution_bound (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    sub_equiv_mapped_inductive (b • ζ E w ⊞₂ box_finset_sum Finset.univ fun q => a q • ζ E (indicator_pair_gaussian_flat_zeta_2 n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.pair_AD_satisfies, ← zeta_E_finite_additive h d.pair_AD_satisfies, ← h.add E _ _ d.pair_AD_satisfies]
  exact d.ex.normal E _ d.pair_AD_satisfies

include d in
private theorem orthogonality_of_zeta_elements (q q' : σ × Bool) :
    inner_product_form (ζ E (indicator_pair_gaussian_flat_zeta_2 n q (j q.1 + 1))) (ζ E (indicator_pair_gaussian_flat_zeta_2 n q' (j q'.1 + 1))) =
      if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [zeta_E_indicator_pair h d.pair_AD_satisfies _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private def combined_weight_definition (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  indicator_pair_gaussian_flat_zeta_2 n (β, false) (j β) + indicator_pair_gaussian_flat_zeta_2 n (β, true) 1 + indicator_pair_gaussian_flat_zeta_2 n (β, false) (j β + 1)

private theorem transformed_process_equals_zeta (β : σ) : d.combined_zeta_measure β ⊞₂ (d.mapped_generator β 0).up = ζ E (combined_weight_definition n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [filtered_measure_data.combined_zeta_measure, map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, combined_weight_definition, h.add E _ _ d.pair_AD_satisfies, h.add E _ _ d.pair_AD_satisfies,
    ← teichmuller_repr_base_case d β (j β).le_succ, ← teichmuller_repr_shifted_case d β (Nat.zero_le _),
    ← teichmuller_repr_base_case d β le_rfl, teichmuller_lift_zero_power_of_two_bounds]

private theorem mirror_add (β : σ) (a : ℝ) :
    (product_measure_construction_power_of_two_bounds d).is_orthogonal_at_level ((ζ E (combined_weight_definition n j β)).step a) := fun F hF => by
  obtain ⟨f, -, tag_of⟩ := exists_Lp_embedding_with_inner_product d
  rw [← transformed_process_equals_zeta d, show (d.mapped_generator β 0).up = _ from teichmuller_pair_up_identity d (β, false), ← tag_of]
  exact ((product_measure_construction_power_of_two_bounds d).free_convolution_additivity (fun b G hG => d.step_preserves_measure_bound β b _ ((flat σ).measurable hG)) _
    0).2 a F hF

private def coefficient_vector_definition (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem weighted_sum_expansion_power_of_two_bounds (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, coefficient_vector_definition j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [coefficient_vector_definition, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem inner_product_with_combined_weight (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    inner_product_form (ζ E (indicator_pair_gaussian_flat_zeta_2 n q i)) (ζ E (combined_weight_definition n j β)) =
      (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
        (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
        if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [combined_weight_definition, zeta_E_additive_right h d.pair_AD_satisfies, zeta_E_additive_right h d.pair_AD_satisfies, zeta_E_indicator_pair h d.pair_AD_satisfies _ _ hi (d.lt β).le,
    zeta_E_indicator_pair h d.pair_AD_satisfies _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), zeta_E_indicator_pair h d.pair_AD_satisfies _ _ hi (d.lt β)]

include d in
private theorem inner_product_j_plus_one_with_combined (β : σ) (q : σ × Bool) :
    inner_product_form (ζ E (indicator_pair_gaussian_flat_zeta_2 n q (j q.1 + 1))) (ζ E (combined_weight_definition n j β)) =
      coefficient_vector_definition j β q * ((j q.1 + 1) * κ) := by
  rw [inner_product_with_combined_weight d β q (d.lt _), coefficient_vector_definition, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem squared_norm_combined_weight (β : σ) : norm_from_origin (ζ E (combined_weight_definition n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← inner_self_eq_norm_sq_normed_cone_structure_2]
  nth_rw 2 [combined_weight_definition]
  rw [zeta_E_additive_right h d.pair_AD_satisfies, zeta_E_additive_right h d.pair_AD_satisfies]
  simp only [dist_symm_normed_cone_structure (ζ E (combined_weight_definition n j β))]
  rw [inner_product_with_combined_weight d β _ (d.lt β).le, inner_product_with_combined_weight d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    inner_product_with_combined_weight d β _ (d.lt β)]
  simp
  ring

private theorem weighted_sum_of_squares (β : σ) :
    ∑ q, coefficient_vector_definition j β q ^ 2 * ((j q.1 + 1) * κ) =
      (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, weighted_sum_expansion_power_of_two_bounds]
  simp [coefficient_vector_definition]
  field_simp
  ring

private theorem step_function_integrability_decomposition (β : σ) (c : ℝ) :
    d.C.is_orthogonal_at_level ((d.combined_zeta_measure β ⊞₂ (d.mapped_generator β 0).up).step c) := fun F hF => by
  have h := mirror_add d β c ((flat σ).symm ⁻¹' F) ((flat σ).symm.measurable hF)
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.C.cell (flat σ ⁻¹' _) ⊔ _ ⊓ d.C.cell (flat σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back, ← transformed_process_equals_zeta d] at h

private theorem cell_step_inequality (β : σ) (c c' : ℝ) :
    d.C.cell {ω | c ≤ (ω β).1} ⊓ (filtered_measure ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c' ≤
      (d.combined_zeta_measure β ⊞₂ (d.mapped_generator β 0).up).step (c + c') := by
  rw [d.transform_single_left, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, d.product_measure_property_witt_vector_measure.cell_step_eq, ← d.convolution_shift_identity_witt_vector_measure]
  exact step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step _ _ c c'

private theorem n_power_exp_bound (β : σ) (A : Set (growth_parameters σ)) (c s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    log_cubed_bound (d.C.cell A ⊓ (d.combined_zeta_measure β ⊞₂ (d.mapped_generator β 0).up).step c) ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, tag_of⟩ := exists_Lp_embedding_with_inner_product d
  obtain ⟨μ, _, fst, coupling_measure, law⟩ :=
    existence_of_coupling_measure_module_map_teichmuller (product_measure_construction_power_of_two_bounds d) hf tag_of (mirror_add d β) (convolution_bound d _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have normalize_to_unit_interval : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := gaussian_tail_on_set μ (v := fun q => (j q.1 + 1) * κ) (r := coefficient_vector_definition j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [weighted_sum_of_squares]; nlinarith [normalize_to_unit_interval.1]) (by positivity)
    (by rw [weighted_sum_of_squares]; nlinarith [normalize_to_unit_interval.2])
    (fun c b => by simpa only [orthogonality_of_zeta_elements d, inner_product_j_plus_one_with_combined d, squared_norm_combined_weight d, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA' hs (a := c) fun x hx => by rw [weighted_sum_expansion_power_of_two_bounds]; exact h _ hx
  rw [coupling_measure _ _ hA', fst, show (product_measure_construction_power_of_two_bounds d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (product_measure_construction_power_of_two_bounds d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [transformed_process_equals_zeta d]
  exact tail

end cone_truncation_and_extension

theorem tower_surjectivity_unconditionally_holds : tower_surjectivity_conjecture := fun _ _ _ _ _ _ _ _ _ _ _ _ d =>
  ⟨{ d.is_isometric_embedding_convex_comb with
    Ξ := fun β c => (d.combined_zeta_measure β ⊞₂ (d.mapped_generator β 0).up).step c
    step_bound_transfer := step_function_integrability_decomposition d
    inf_le := cell_step_inequality d
    tail := fun β A c s hA hs h => n_power_exp_bound d β A c s hA hs h }, rfl⟩

end bounded_height_framework.power_of_two_bounds_2
