module

public import Proofs.filtered_measure_shifted_basis
import Proofs.gaussian_tail_independence
import Proofs.p_m_module_generator
import Proofs.zeta_energy_indicator
import Proofs.lattice_valuation_preservation
import Proofs.step_function_infimum

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → product_finite_type → ZMod (p ^ n)}

private theorem measurable_step_cell {Ω L : Type} [MeasurableSpace Ω] [valued_complete_lattice L] (C : measure_cell_structure Ω L) {x x' : step_function_structure_entropy_decomposition_determinant L}
    (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (h : ∀ F, MeasurableSet F → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' (C.cell F)) (c : ℝ) : C.is_orthogonal_at_level (x.step c) := by
  refine (C.stab_iff_stabilizes_all_pi _).2 fun f => ((C.embedding_negation_property f).step_decomposition_iff x).2 ?_ c
  have lift_preserves : ∀ g, inner_product_def x (C.tag_of g) + inner_product_def x' (C.tag_of g) = 0 := fun g => by
    rw [dist_symm_normed_cone_structure x, dist_symm_normed_cone_structure x']
    exact (o.step_decomposition_iff _).1 fun a => h _ ((Lp.aestronglyMeasurable g).measurable_mk measurableSet_Ici)
  linarith [lift_preserves f, lift_preserves (-f), (C.embedding_negation_property f).mirror_inner_product_nonpos x, (C.embedding_negation_property f).mirror_inner_product_nonpos x']

namespace enriched_data
open gaussian_flat_zeta
variable (d : enriched_data ζ κ j E)

private theorem zeta_even_index_identity (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    map_field_element (d.b.r_log_bound β) ((d.b.X β).ζ (linear_form_shift (single_finsupp_probabilistic_independence_bounds 0) i)) = ζ E (indicator_pair_gaussian_flat_zeta_2 n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [zero_eq_bot_module_map_teichmuller, (d.b.X β).f_is_additive.bot, indicator_pair_zero_index, zeta_E_zero h d.bool_generator, map_field_element, finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [zeta_E_indicator_reduction h d.bool_generator _ ⟨i, lt⟩, subgroup_map] using d.b.h_index_le_j β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem zeta_odd_index_identity (β : σ) {i : ℕ} (hi : i ≤ j β) :
    map_field_element (d.b.r_log_bound β) ((d.b.X β).ζ (linear_form_shift (single_finsupp_probabilistic_independence_bounds 1) (i + 1))) = ζ E (indicator_pair_gaussian_flat_zeta_2 n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.pair_element_is_X β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans (zeta_E_indicator_reduction h d.bool_generator (β, true) ⟨i, _⟩).symm

private theorem up_of_mapped_generator (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.mapped_generator β z).up = map_field_element (d.b.r_log_bound β) ((d.b.X β).ζ (linear_form_shift (single_finsupp_probabilistic_independence_bounds 0 + z • single_finsupp_probabilistic_independence_bounds 1) (j β + 1))) :=
  congrArg (map_field_element (d.b.r_log_bound β)) ((d.b.X β).element_up_equals_zeta z)

private theorem up_of_mapped_generator_zero (β : σ) : (d.mapped_generator β 0).up = map_field_element (d.b.r_log_bound β) ((d.b.X β).ζ (linear_form_shift (single_finsupp_probabilistic_independence_bounds 0) (j β + 1))) := by
  rw [up_of_mapped_generator, _root_.zero_smul, add_zero]

private def conditional_on_K_parameters : σ × Bool → filtration_pair W.M
  | (β, false) => d.mapped_generator β 0
  | (β, true) => d.mapped_secondary_generator β

private theorem pair_lift_up_equals_zeta : ∀ q, (d.conditional_on_K_parameters q).up = ζ E (indicator_pair_gaussian_flat_zeta_2 n q (j q.1 + 1))
  | (β, false) => (d.up_of_mapped_generator_zero β).trans (d.zeta_even_index_identity β le_rfl)
  | (β, true) => d.zeta_odd_index_identity β le_rfl

private def main_construction_polynomial_degree_height_tower : measure_cell_structure (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.reindex_T (flat σ) (flat σ).measurable

private theorem nonzero_fibonacci_coefficient : ∃ f : σ × Bool → Lp ℝ 2 d.main_construction_polynomial_degree_height_tower.ν,
    (∀ q, f q =ᵐ[d.main_construction_polynomial_degree_height_tower.ν] fun x => x q) ∧ ∀ q, d.main_construction_polynomial_degree_height_tower.tag_of (f q) = ζ E (indicator_pair_gaussian_flat_zeta_2 n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.main_construction_polynomial_degree_height_tower.cell {x | a ≤ x q} = (d.conditional_on_K_parameters q).up.step a ∧ d.main_construction_polynomial_degree_height_tower.cell {x | a ≤ -x q} = (d.conditional_on_K_parameters q).eval_composed_with_w_nonzero.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.product_measure_property_witt_vector_measure.cell_step_eq β a, d.product_measure_property_witt_vector_measure.cell_partition β a⟩
    · exact ⟨d.product_measure_property_witt_vector_measure.cell_characterization β a, d.product_measure_property_witt_vector_measure.cell_eq_step β a⟩
  choose f hf tag_of _ using step_function_structure_entropy_decomposition_determinant.nonzero_fibonacci_coefficient d.main_construction_polynomial_degree_height_tower cells
  exact ⟨f, hf, fun q => (tag_of q).trans (d.pair_lift_up_equals_zeta q)⟩

include d in
private theorem convolution_bound_with_scaled_zeta (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    sub_equiv_mapped_inductive (b • ζ E w ⊞₂ box_finset_sum Finset.univ fun q => a q • ζ E (indicator_pair_gaussian_flat_zeta_2 n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.bool_generator, ← zeta_E_finite_additive h d.bool_generator, ← h.add E _ _ d.bool_generator]
  exact d.ex.normal E _ d.bool_generator

include d in
private theorem zeta_inner_product_orthogonality (q q' : σ × Bool) : inner_product_def (ζ E (indicator_pair_gaussian_flat_zeta_2 n q (j q.1 + 1))) (ζ E (indicator_pair_gaussian_flat_zeta_2 n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [zeta_E_indicator_pair h d.bool_generator _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private theorem measure_is_product_of_gaussians_witt_vector_measure : d.main_construction_polynomial_degree_height_tower.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, tag_of⟩ := d.nonzero_fibonacci_coefficient
  rw [independence_implies_product_measure d.main_construction_polynomial_degree_height_tower hf tag_of (fun a => by simpa using d.convolution_bound_with_scaled_zeta 0 a 0) fun q q' ne => by simp [d.zeta_inner_product_orthogonality, ne]]
  simp only [← dist_self_eq_norm_sq, d.zeta_inner_product_orthogonality, ite_true]

theorem ad_equiv_t_scalar_action : d.C.ν = gl_integral_lift j κ := (flat σ).map_measurableEquiv_injective (d.measure_is_product_of_gaussians_witt_vector_measure.trans (flat_map_product_gaussian j κ).symm)

private theorem step_function_lift_identity (β : σ) : filtered_measure ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0 = (d.mapped_generator β (p ^ j β)).up := by
  rw [d.transform_single_left, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]

theorem step_function_cell_decomposition (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (filtered_measure ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (filtered_measure ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (second_projection_is_family ⁻¹' F) ⊔
        (filtered_measure ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (second_projection_is_family ⁻¹' F)ᶜ := by
  rw [d.step_function_lift_identity]
  exact measurable_step_cell (d.C.reindex_T second_projection_is_family measurable_unitary_approximation_setup) (d.mapped_generator β _).H_dominates_image (fun _ => d.cell_of_measurable_set_orthogonality β _) c F hF
def ev_ring_homomorphism (β : σ) : W.M.F := map_field_element (d.b.r_log_bound β) ((d.b.X β).ζ (linear_form_shift (single_finsupp_probabilistic_independence_bounds 0) (j β)) ⊞₂ (d.b.X β).ζ (linear_form_shift (single_finsupp_probabilistic_independence_bounds 1) 1))
private theorem combined_zeta_simplification (β : σ) : d.ev_ring_homomorphism β = map_field_element (d.b.r_log_bound β) ((d.b.X β).ζ (p_m_module_generator p (j β))) :=
  congrArg (map_field_element (d.b.r_log_bound β)) (zeta_sup_additivity (d.b.X β).f_is_additive.tozeta_modular_properties)
theorem term_mul (β : σ) : (d.mapped_generator β 0).up ⊞₂ (d.mapped_generator β (p ^ j β)).up = d.ev_ring_homomorphism β ⊞₂ (d.mapped_generator β 0).up := by
  rw [up_of_mapped_generator_zero, up_of_mapped_generator, combined_zeta_simplification, ← finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, ← finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, zeta_sup_additivity_m_plus_one (d.b.X β).f_is_additive.tozeta_modular_properties]

private theorem cross_index_convolution_bound (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (map_field_element (d.b.r_log_bound β') ((d.b.X β').ζ (linear_form_shift (single_finsupp_probabilistic_independence_bounds l) (j β' + 1)))) (map_field_element (d.b.r_log_bound β') ((d.b.X β').ζ (hyp 1 l)))
      (d.ev_ring_homomorphism β) := by
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((d.b.X β').ζ (linear_form_shift (single_finsupp_probabilistic_independence_bounds l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    (d.b.X β').f_is_additive.tozeta_modular_properties.H_dominates_image (.inl (component_is_fg _ _)) (.inr (hyp_preserves_fg 1 l)) (succ_eq_span_singleton_module_map_teichmuller_2 (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p (j β')) ▸ span_compl_hyp 1 l)
  rw [combined_zeta_simplification]
  rcases eq_or_ne β β' with rfl | ne
  · exact isometry_preserves_ternary_relation_iff _ _ H_dominates_image (zeta_triple_relation_l (d.b.X β).f_is_additive.tozeta_modular_properties hl)
  · rw [(isometry_preserves_relation_iff _ _ H_dominates_image).step_decomposition_iff, d.b.greedy_orthogonal_outside _ _ _ _ ne (.inl p_m_generator_fg) (.inl (component_is_fg _ _)),
      d.b.greedy_orthogonal_outside _ _ _ _ ne (.inl p_m_generator_fg) (.inr (hyp_preserves_fg 1 l)), add_zero]

theorem step_preserves_measure_bound (β : σ) (a : ℝ) : d.C.is_orthogonal_at_level ((d.ev_ring_homomorphism β).step a) :=
  d.product_measure_property_witt_vector_measure.lift_preserves _ fun β' => ⟨by
    rw [filtration_pair.is_orthogonal_at_level, up_of_mapped_generator_zero]
    exact d.cross_index_convolution_bound β β' (.inl rfl) a, d.cross_index_convolution_bound β β' (.inr rfl) a⟩

private def total_mass_at_beta (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  indicator_pair_gaussian_flat_zeta_2 n (β, false) (j β) + indicator_pair_gaussian_flat_zeta_2 n (β, true) 1 + indicator_pair_gaussian_flat_zeta_2 n (β, false) (j β + 1)

private theorem transformed_process_equals_zeta (β : σ) : d.ev_ring_homomorphism β ⊞₂ (d.mapped_generator β 0).up = ζ E (total_mass_at_beta n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [ev_ring_homomorphism, map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, total_mass_at_beta, h.add E _ _ d.bool_generator, h.add E _ _ d.bool_generator, ← d.zeta_even_index_identity β (j β).le_succ,
    ← d.zeta_odd_index_identity β (Nat.zero_le _), ← d.zeta_even_index_identity β le_rfl, up_of_mapped_generator_zero]

private theorem mirror_add (β : σ) (a : ℝ) : d.main_construction_polynomial_degree_height_tower.is_orthogonal_at_level ((ζ E (total_mass_at_beta n j β)).step a) := fun F hF => by
  obtain ⟨f, -, tag_of⟩ := d.nonzero_fibonacci_coefficient
  rw [← d.transformed_process_equals_zeta, show (d.mapped_generator β 0).up = _ from d.pair_lift_up_equals_zeta (β, false), ← tag_of]
  exact (d.main_construction_polynomial_degree_height_tower.free_convolution_additivity (fun b G hG => d.step_preserves_measure_bound β b _ ((flat σ).measurable hG)) _ 0).2 a F hF

private def weight_coefficients (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem weight_sum_expansion (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, weight_coefficients j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [weight_coefficients, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem inner_product_with_zeta (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) : inner_product_def (ζ E (indicator_pair_gaussian_flat_zeta_2 n q i)) (ζ E (total_mass_at_beta n j β)) =
    (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) + (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [total_mass_at_beta, zeta_E_additive_right h d.bool_generator, zeta_E_additive_right h d.bool_generator, zeta_E_indicator_pair h d.bool_generator _ _ hi (d.lt β).le,
    zeta_E_indicator_pair h d.bool_generator _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), zeta_E_indicator_pair h d.bool_generator _ _ hi (d.lt β)]

include d in
private theorem inner_product_shifted_mass (β : σ) (q : σ × Bool) :
    inner_product_def (ζ E (indicator_pair_gaussian_flat_zeta_2 n q (j q.1 + 1))) (ζ E (total_mass_at_beta n j β)) = weight_coefficients j β q * ((j q.1 + 1) * κ) := by
  rw [d.inner_product_with_zeta β q (d.lt _), weight_coefficients, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem squared_norm_of_zeta (β : σ) : hermitian_norm (ζ E (total_mass_at_beta n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← dist_self_eq_norm_sq]
  nth_rw 2 [total_mass_at_beta]
  rw [zeta_E_additive_right h d.bool_generator, zeta_E_additive_right h d.bool_generator]
  simp only [dist_symm_normed_cone_structure (ζ E (total_mass_at_beta n j β))]
  rw [d.inner_product_with_zeta β _ (d.lt β).le, d.inner_product_with_zeta β _ ((Nat.zero_le _).trans_lt (d.lt β)), d.inner_product_with_zeta β _ (d.lt β)]
  simp
  ring

private theorem weighted_squared_sum_identity_witt_vector_measure (β : σ) :
    ∑ q, weight_coefficients j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, weight_sum_expansion]
  simp [weight_coefficients]
  field_simp
  ring

theorem closed_under (β : σ) (A : Set (growth_parameters σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    r_log_bound (d.C.cell A ⊓ (filtered_measure ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, tag_of⟩ := d.nonzero_fibonacci_coefficient
  obtain ⟨μ, _, fst, coupling_measure, law⟩ := existence_of_coupling_measure_module_map_teichmuller d.main_construction_polynomial_degree_height_tower hf tag_of (d.mirror_add β) (d.convolution_bound_with_scaled_zeta _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have lift_fraction_ring : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have inside : d.C.cell A ⊓ (d.mapped_generator β (p ^ j β)).up.step a' ≤ d.C.cell A ⊓ (ζ E (total_mass_at_beta n j β)).step (a + a') := by
    have low : d.C.cell A ≤ (d.mapped_generator β 0).up.step a := by
      rw [← d.product_measure_property_witt_vector_measure.cell_step_eq]
      exact d.C.cell_monotone_ae hA (measurableSet_le measurable_const (by fun_prop)) (.of_forall fun ω hω => (h ω hω).1)
    rw [← d.transformed_process_equals_zeta, ← d.term_mul]
    exact le_inf inf_le_left ((inf_le_inf_right _ low).trans (step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step _ _ a a'))
  have tail := gaussian_tail_on_set μ (v := fun q => (j q.1 + 1) * κ) (r := weight_coefficients j β) (N := (4 * j β + 2) * κ) (w := 2 * κ)
    (fun q => by positivity) (by rw [weighted_squared_sum_identity_witt_vector_measure]; nlinarith [lift_fraction_ring.1]) (by positivity)
    (by rw [weighted_squared_sum_identity_witt_vector_measure]; nlinarith [lift_fraction_ring.2])
    (fun c b => by simpa only [d.zeta_inner_product_orthogonality, d.inner_product_shifted_mass, d.squared_norm_of_zeta, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← pow_two] using law c b)
    hA' hs (a := a + a') fun x hx => by rw [weight_sum_expansion]; exact (h _ hx).2
  rw [coupling_measure _ _ hA', fst, show d.main_construction_polynomial_degree_height_tower.ν = d.C.ν.map (flat σ) from rfl, map_measureReal_apply (flat σ).measurable hA',
    show d.main_construction_polynomial_degree_height_tower.cell _ = d.C.cell (flat σ ⁻¹' _) from rfl, back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [d.step_function_lift_identity]
  exact (valued_lattice.val_monotone_modular_lattice_metric_2 inside).trans tail
def holds_commutation_under_algebra_map : main_structure_unitary_approximation_setup p W.M j κ where
  C := d.C
  law := d.ad_equiv_t_scalar_action
  Y z s t := (filtered_measure ζ j E z s t).step
  transition_matrix_zero_u := d.step_of_transform_equals_cell
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.holds_operator_norm_indicator_properties z h)
  move := d.move
  step_function_cell_decomposition := d.step_function_cell_decomposition
  meet := d.closed_under
end enriched_data

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
