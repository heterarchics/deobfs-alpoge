module

public import Proofs.shifted_basis_construction
import Proofs.gaussian_tail_flat
import Proofs.zmod_truncation_decomposition
import Proofs.zeta_indicator_pairing
import Proofs.submodule_lattice_preserve
import Proofs.step_function_convolution_3

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → saturation_set → ZMod (p ^ n)}

private theorem cell_step_preserves_property {Ω L : Type} [MeasurableSpace Ω] [valued_complete_lattice L] (C : measure_cell_structure Ω L)
    {x x' : step_function_structure_entropy_decomposition_determinant L} (o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (h : ∀ F, MeasurableSet F → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' (C.cell F))
    (c : ℝ) : C.is_orthogonal_at_level (x.step c) := by
  have k : ∀ f : Lp ℝ 2 C.ν, fin_sum_inclusion x (C.tag_of f) + fin_sum_inclusion x' (C.tag_of f) = 0 := fun f => by
    rw [hermitian_trace_form_symmetric x, hermitian_trace_form_symmetric x']
    exact (o.bilinear_form_tau_equivalence _).1 fun a =>
      h _ ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici)
  refine (C.equality_characterization _).2 fun f => ((C.embedding_negation_positive f).bilinear_form_tau_equivalence x).2 ?_ c
  linarith [k f, k (-f), (C.embedding_negation_positive f).determinant_increases_distance x, (C.embedding_negation_positive f).determinant_increases_distance x']
namespace quaternion_structure
open gaussian_flat_zeta
variable (d : quaternion_structure ζ κ j E)

private theorem zeta_index_identity (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    transported_element (d.b.theta_log_map β) ((d.b.X β).ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) i)) = ζ E (z_in_valuation_subring n (β, false) i) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [indicator_at_zero_is_zero_gaussian_flat_zeta, zeta_at_zero h d.equiv_extension_preserves_injectivity, height_inv_real_le_two, Nat.sub_zero, ← Nat.cast_pow, ZMod.natCast_self, zero_smul,
      Submodule.span_zero_singleton, (d.b.X β).f_prime_additive.bot]
    exact finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation _ _
  · have := d.b.h_index_le_j β 0 ⟨i, (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)⟩
      (Nat.le_of_succ_le_succ hi)
    simp only [truncated_composition_in_kernel, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at this
    exact this.trans (zeta_indicator_reduction h d.equiv_extension_preserves_injectivity (β, false) ⟨i, _⟩).symm
private theorem eval_at_succ_index_eq_zeta (β : σ) {i : ℕ} (hi : i ≤ j β) :
    transported_element (d.b.theta_log_map β) ((d.b.X β).ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 1) (i + 1))) = ζ E (z_in_valuation_subring n (β, true) (i + 1)) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  exact (d.b.pair_element_is_X β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (zeta_indicator_reduction h d.equiv_extension_preserves_injectivity (β, true) ⟨i, _⟩).symm
private theorem lift_up_of_zmod_element (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.lw_from_8 β z).up = transported_element (d.b.theta_log_map β) ((d.b.X β).ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 + z • single_finsupp_probabilistic_independence_bounds 1) (j β + 1))) :=
  congrArg (transported_element (d.b.theta_log_map β)) ((d.b.X β).up_lift_formula z)
private theorem lift_up_of_zero (β : σ) :
    (d.lw_from_8 β 0).up = transported_element (d.b.theta_log_map β) ((d.b.X β).ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) (j β + 1))) := by
  rw [lift_up_of_zmod_element, zero_smul, add_zero]
private def tower_10_pow_100 : σ × Bool → filtration_pair W.M
  | (β, false) => d.lw_from_8 β 0
  | (β, true) => d.lex_surjective β

private def LT_condition_structure : measure_cell_structure (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.preimage_2 (flat σ) (flat σ).measurable

private theorem coordinate_function_in_Lp : ∃ f : σ × Bool → Lp ℝ 2 d.LT_condition_structure.ν,
    (∀ q, f q =ᵐ[d.LT_condition_structure.ν] fun x => x q) ∧ ∀ q, d.LT_condition_structure.tag_of (f q) = ζ E (z_in_valuation_subring n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.LT_condition_structure.cell {x | a ≤ x q} = (ζ E (z_in_valuation_subring n q (j q.1 + 1))).step a := by
    rintro ⟨β, _ | _⟩ a
    · rw [← d.zeta_index_identity β le_rfl, ← d.lift_up_of_zero]
      exact d.d_is_finite_measure.cell_step_eq β a
    · rw [← d.eval_at_succ_index_eq_zeta β le_rfl]
      exact d.d_is_finite_measure.cell_characterization β a
  have mem : ∀ q, MemLp (fun x : σ × Bool → ℝ => x q) 2 d.LT_condition_structure.ν := fun q =>
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply q).aemeasurable).1
      ((step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness _ fun a =>
        (map_measureReal_apply (measurable_pi_apply q) measurableSet_Ici).trans
        ((d.LT_condition_structure.cell_measure_eq _ (measurable_pi_apply q measurableSet_Ici)).symm.trans
          (congrArg val (cells q a)))) ▸ step_function_structure_entropy_decomposition_determinant.identity_memLp_two _)
  exact ⟨fun q => (mem q).toLp _, fun q => (mem q).coeFn_toLp, fun q => step_function_structure_entropy_decomposition_determinant.ext (funext fun a =>
    (d.LT_condition_structure.step_function_eq_cell_ae _ (measurable_pi_apply q) (mem q).coeFn_toLp a).trans (cells q a))⟩
include d in
private theorem convolution_bound_with_weights (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    sub_equiv_mapped_inductive (b • ζ E w ⊞₂ span_of_finset_pairwise Finset.univ fun q => a q • ζ E (z_in_valuation_subring n q (j q.1 + 1))) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  simpa [h.add _ _ _ d.equiv_extension_preserves_injectivity, h.smul _ _ _ d.equiv_extension_preserves_injectivity, zeta_additive_over_finset h d.equiv_extension_preserves_injectivity] using
    d.ex.normal E (b • w + ∑ q, a q • z_in_valuation_subring n q (j q.1 + 1)) d.equiv_extension_preserves_injectivity
include d in
private theorem inner_product_of_zeta_terms (q q' : σ × Bool) :
    fin_sum_inclusion (ζ E (z_in_valuation_subring n q (j q.1 + 1))) (ζ E (z_in_valuation_subring n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [pairing_of_indicators_formula h d.equiv_extension_preserves_injectivity q q' (d.lt q.1) (d.lt q'.1)]
  split_ifs with e <;> simp [e]
private theorem measure_is_pi_gaussian :
    d.LT_condition_structure.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, hx⟩ := d.coordinate_function_in_Lp
  rw [measure_is_product_of_gaussians_module_map_teichmuller d.LT_condition_structure hf hx (fun a => by simpa using d.convolution_bound_with_weights 0 a 0)
    fun q q' e => by rw [d.inner_product_of_zeta_terms, if_neg e]]
  simp only [← norm_sq_eq_sq_norm, d.inner_product_of_zeta_terms, if_true]
theorem measure_m_equals_opaque_constant : d.C.ν = shifted_finsupp_construction j κ := by
  rw [← (flat σ).map_symm_map (μ := shifted_finsupp_construction j κ), pi_gaussian_map_flat, ← d.measure_is_pi_gaussian]
  exact (flat σ).map_symm_map.symm
theorem step_decomposition_by_measurable_set (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (construct_M_F ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (construct_M_F ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (abs_ev ⁻¹' F) ⊔
        (construct_M_F ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (abs_ev ⁻¹' F)ᶜ := by
  rw [d.left_single_evaluation]
  exact cell_step_preserves_property (d.C.preimage_2 abs_ev measurable_real_valued_map) (d.lw_from_8 β _).weight_inverse_exists
    (fun _ => d.measurable_preimage_cell β _) c F hF
def def_witt_vector_measure (β : σ) : W.M.F :=
  transported_element (d.b.theta_log_map β) ((d.b.X β).ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) (j β)) ⊞₂ (d.b.X β).ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 1) 1))
private theorem alt_form (β : σ) : d.def_witt_vector_measure β = transported_element (d.b.theta_log_map β) ((d.b.X β).ζ (p_m_module_generator p (j β))) := by
  rw [def_witt_vector_measure, zeta_sup_additivity (d.b.X β).f_prime_additive.tozeta_modular_properties]
theorem weight_div_mul_left (β : σ) : (d.lw_from_8 β 0).up ⊞₂ (d.lw_from_8 β (p ^ j β)).up = d.def_witt_vector_measure β ⊞₂ (d.lw_from_8 β 0).up := by
  rw [lift_up_of_zero, lift_up_of_zmod_element, alt_form, ← finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, ← finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, zeta_sup_add_decomposition (d.b.X β).f_prime_additive.tozeta_modular_properties]
private theorem independence_of_zeta_terms (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (transported_element (d.b.theta_log_map β') ((d.b.X β').ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds l) (j β' + 1))))
      (transported_element (d.b.theta_log_map β') ((d.b.X β').ζ (hyp 1 l))) (d.def_witt_vector_measure β) := by
  have f_prime_additive := (d.b.X β').f_prime_additive.tozeta_modular_properties
  have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((d.b.X β').ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    succ_eq_span_singleton_module_map_teichmuller_3 (p := p) (single_finsupp_probabilistic_independence_bounds l) ▸ (f_prime_additive.span_hyp_zeta_relation 1).weight_inverse_exists l
  rw [alt_form]
  rcases eq_or_ne β β' with rfl | ne
  · exact finite_strict_complete_distance.preserves_relation_matroid_filtration_valuation_3 _ _ o (zeta_triple_condition f_prime_additive hl)
  · refine ((finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation _ _ o).bilinear_form_tau_equivalence _).2 ?_
    rw [d.b.multidim_character_sum β β' _ _ ne (.inl p_m_generator_fg) (.inl (is_fg_module_map_teichmuller_3 _ _)),
      d.b.multidim_character_sum β β' _ _ ne (.inl p_m_generator_fg) (.inr (hyp_satisfies_property _ _)), add_zero]
theorem C_measurable_step_of (β : σ) (a : ℝ) : d.C.is_orthogonal_at_level ((d.def_witt_vector_measure β).step a) :=
  d.d_is_finite_measure.transitive_via _ fun β' =>
    ⟨by rw [filtration_pair.is_orthogonal_at_level, lift_up_of_zero]; exact d.independence_of_zeta_terms β β' (.inl rfl) a,
      d.independence_of_zeta_terms β β' (.inr rfl) a⟩
private def total_mass_at_beta (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  z_in_valuation_subring n (β, false) (j β) + z_in_valuation_subring n (β, true) 1 + z_in_valuation_subring n (β, false) (j β + 1)

private theorem convolved_with_lift_eq_zeta (β : σ) : d.def_witt_vector_measure β ⊞₂ (d.lw_from_8 β 0).up = ζ E (total_mass_at_beta n j β) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [total_mass_at_beta, h.add _ _ _ d.equiv_extension_preserves_injectivity, h.add _ _ _ d.equiv_extension_preserves_injectivity, ← d.zeta_index_identity β (Nat.le_succ _),
    ← d.zeta_index_identity β le_rfl, ← d.eval_at_succ_index_eq_zeta β (Nat.zero_le _), def_witt_vector_measure, d.lift_up_of_zero]
  exact congrArg (· ⊞₂ _) (finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation _ _ _ _)
private theorem between_add_closed (β : σ) (a : ℝ) : d.LT_condition_structure.is_orthogonal_at_level ((ζ E (total_mass_at_beta n j β)).step a) :=
    fun F hF => by
  refine ((d.C.equality_characterization _).2 fun f => ?_) _ ((flat σ).measurable hF)
  rw [← d.convolved_with_lift_eq_zeta]
  refine (d.C.embedding_negation_positive f).between_add_closed (fun b => (d.C.equality_characterization _).1 (d.C_measurable_step_of β b) f)
    (fun b => ?_) a
  rw [← d.d_is_finite_measure.cell_step_eq]
  exact (d.C.equality_characterization _).1
    (d.C.cell_is_positive (measurableSet_le measurable_const (by fun_prop))) f
private def weight_coefficients (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem sum_weight_times_x (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, weight_coefficients j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp [weight_coefficients, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  field_simp
  ring
include d in
private theorem inner_product_min_bound (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    fin_sum_inclusion (ζ E (z_in_valuation_subring n q i)) (ζ E (total_mass_at_beta n j β)) = (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
      (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [total_mass_at_beta, pairing_additive_in_second_arg_gaussian_flat_zeta h d.equiv_extension_preserves_injectivity, pairing_additive_in_second_arg_gaussian_flat_zeta h d.equiv_extension_preserves_injectivity, pairing_of_indicators_formula h d.equiv_extension_preserves_injectivity _ _ hi this.le,
    pairing_of_indicators_formula h d.equiv_extension_preserves_injectivity _ _ hi (by omega), pairing_of_indicators_formula h d.equiv_extension_preserves_injectivity _ _ hi this]
include d in
private theorem inner_product_shifted (β : σ) (q : σ × Bool) :
    fin_sum_inclusion (ζ E (z_in_valuation_subring n q (j q.1 + 1))) (ζ E (total_mass_at_beta n j β)) = weight_coefficients j β q * ((j q.1 + 1) * κ) := by
  rw [d.inner_product_min_bound β q (d.lt q.1)]
  rcases q with ⟨β', _ | _⟩ <;> by_cases e : β' = β
  all_goals first | (subst e; simp [weight_coefficients] <;> field_simp <;> ring) | simp [weight_coefficients, e, Pi.single_apply]
include d in
private theorem squared_norm_formula_witt_vector_measure (β : σ) : p_adic_norm_formula (ζ E (total_mass_at_beta n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [← norm_sq_eq_sq_norm]
  nth_rw 2 [total_mass_at_beta]
  rw [pairing_additive_in_second_arg_gaussian_flat_zeta h d.equiv_extension_preserves_injectivity, pairing_additive_in_second_arg_gaussian_flat_zeta h d.equiv_extension_preserves_injectivity, hermitian_trace_form_symmetric, d.inner_product_min_bound β _ this.le, hermitian_trace_form_symmetric,
    d.inner_product_min_bound β _ (by omega), hermitian_trace_form_symmetric, d.inner_product_min_bound β _ this]
  simp
  ring
private theorem sum_weight_squared_times_scale (β : σ) :
    ∑ q, weight_coefficients j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  rw [Fintype.sum_eq_add (β, false) (β, true) (by simp) fun q hq => by
    simp [weight_coefficients, Pi.single_apply, hq.1, hq.2]]
  simp [weight_coefficients]
  field_simp
  ring
theorem meet_ladder (β : σ) (A : Set (OpSubgroupStructure σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    theta_log_map (d.C.cell A ⊓ (construct_M_F ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  have hκ := d.ex.pos
  have hj : (j β : ℝ) / (j β + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  obtain ⟨f, hf, hx⟩ := d.coordinate_function_in_Lp
  obtain ⟨μ, _, fst, coupling_measure, law⟩ := existence_of_gaussian_coupling_measure d.LT_condition_structure hf hx (d.between_add_closed β) (d.convolution_bound_with_weights _)
  have hA' := (flat σ).symm.measurable hA
  have pre : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have key := gaussian_tail_with_event_bound μ (v := fun q => (j q.1 + 1) * κ) (r := weight_coefficients j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [sum_weight_squared_times_scale]; exact sub_le_self _ (by positivity)) (by positivity)
    (by rw [sum_weight_squared_times_scale]; nlinarith [mul_le_mul_of_nonneg_left hj hκ.le]) (fun c b => by
      rw [law, d.squared_norm_formula_witt_vector_measure]
      congr 2
      simp [d.inner_product_of_zeta_terms, d.inner_product_shifted, mul_ite, _root_.sq]) hA' hs (a := a + a')
    fun q hq => by rw [sum_weight_times_x]; exact (h _ hq).2
  rw [← finite_strict_complete_distance.val_unfold]
  refine le_trans (step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (le_inf (inf_le_left.trans (congrArg d.C.cell pre).ge) ?_))
    ((coupling_measure _ _ hA').symm.le.trans (key.trans_eq ?_))
  · rw [d.left_single_evaluation, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, ← d.convolved_with_lift_eq_zeta, ← d.weight_div_mul_left]
    refine le_trans (inf_le_inf_right _ ?_) (step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step _ _ a a')
    rw [← d.d_is_finite_measure.cell_step_eq]
    exact d.C.cell_monotone_ae_subset hA (measurableSet_le measurable_const (by fun_prop))
      (ae_of_all _ fun ω hω => (h ω hω).1)
  · rw [fst, show 2 * (2 * κ) = 4 * κ by ring]
    exact congrArg _ ((map_measureReal_apply (flat σ).measurable hA').trans (congrArg _ pre))
def to_transfer_data : main_structure_unitary_approximation_setup p W.M j κ where
  C := d.C
  law := d.measure_m_equals_opaque_constant
  Y z s t := (construct_M_F ζ j E z s t).step
  transition_matrix_zero_u := d.step_of_zero_z_evaluation
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.span_implies z h)
  move := d.move
  step_decomposition_by_measurable_set := d.step_decomposition_by_measurable_set
  meet := d.meet_ladder
end quaternion_structure

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
