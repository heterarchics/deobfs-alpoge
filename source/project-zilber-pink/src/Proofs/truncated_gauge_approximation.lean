module
public import Proofs.truncated_gauge_approximation_4
import Proofs.zmod_gauss_sum_reduction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift
@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j j' : ℕ}
inductive field_data (D : dense_data_structure W) (E : saturation_set → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | cons_vector {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : holds_for_small_eta η l ⊆ support_interval p) (L : iterative_sequence_structure D η l) {j : ℕ}
      (hj : j ≤ n) : field_data D E ((L.G j).up n E) (low D n (interval_indicator_probabilistic_independence_bounds_3 η l) j E)
  | top : field_data D E (gamma_condition W E) (gamma_condition W E)
structure compatible_family_truncated_gauge_approximation (D : dense_data_structure W) (γ : ℝ → ℝ≥0) (X : ∀ j, divisibility_structure W j) : Prop where
  is_orthogonal_to_span_generalized : measurable_bdd_above_on_Ico p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : saturation_set → ZMod (p ^ n)⦄, proper_analytic_action_data E →
    Span (field_data D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, proper_analytic_action_data E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)
variable {D : dense_data_structure W} [W.IsDense] {E : saturation_set → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0}
  {X X' : ∀ j, divisibility_structure W j}
omit [W.IsDense] in
theorem up_j_identity (x : divisibility_structure W j) : x.up j = x :=
  funext fun E => congrArg x (funext fun ω => reduction_at_n_is_identity (E ω))
theorem height_formula (hp : 7 ≤ p) (hE : proper_analytic_action_data E) (h : measurable_bdd_above_on_Ico p γ) (hj : j ≤ n) :
    fin_sum_inclusion (gamma_condition W E) (low D n γ j E) = j * integral_single p γ := by
  have top : gamma_condition W E = low D n (fun _ => 1) n E := by
    rw [← unit_weight_recovers_W (D := D) hE, low]
    exact cone_pairing_decomposition.product_distribution_equal_weights (fun i hi => by unfold truncated_gauge; split_ifs; rfl) E
  rw [top, inner_product_truncated_pair hp hE (measurable_bdd_above_on_Ico.const 1) h le_rfl, min_eq_right hj]
  simp [inner_product_module_map_teichmuller, integral_single]
private theorem low_zero_is_zero (hE : proper_analytic_action_data E) : low D n 0 j E = 0 := by
  rw [low, show truncated_gauge (0 : ℝ → ℝ≥0) j = 0 from funext fun i => by simp [truncated_gauge]]
  exact cone_pairing_decomposition.product_distribution_zero_weight hE
private theorem low_scalar_compat (hE : proper_analytic_action_data E) (h : measurable_bdd_above_on_Ico p γ) (c : ℝ≥0) :
    low D n (c • γ) j E = c • low D n γ j E := by
  unfold low
  rw [← cone_pairing_decomposition.evaluation_smul_cone_pairing_decomposition hE (shifted_gamma_satisfies_condition h j)]
  exact congrArg (digit_weighted_sum D n · E) (funext fun i => by by_cases hi : i < j <;> simp [truncated_gauge, hi])
private theorem low_add_decompose (hE : proper_analytic_action_data E) (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') :
    low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
  unfold low
  rw [← (weight_family_linearity (shifted_gamma_satisfies_condition h j) (shifted_gamma_satisfies_condition h' j) 1 hE).1]
  exact congrArg (digit_weighted_sum D n · E) (funext fun i => by by_cases hi : i < j <;> simp [truncated_gauge, hi])
variable (D) in
theorem g_operator_surjectivity (hp : 7 ≤ p) (hE : proper_analytic_action_data E) :
    ∃ h_dense_subspace, span_structure (weighted_sum_construction_probabilistic_independence_bounds W n E) h_dense_subspace (cone_pairing_decomposition.polynomial_span_set D E) (field_data D E) := by
  obtain ⟨h_dense_subspace, weight_inverse_exists, transitive_via⟩ := exists_complement_with_bounds D hE
  have mass : ∀ {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (L : iterative_sequence_structure D η l) {j : ℕ}, j ≤ n →
      fin_sum_inclusion (low D n (interval_indicator_probabilistic_independence_bounds_3 η l) j E) (gamma_condition W E) ≤ fin_sum_inclusion ((L.G j).up n E) (gamma_condition W E) := by
    intro η l h L j hj
    rw [hermitian_trace_form_symmetric, hermitian_trace_form_symmetric _ (gamma_condition W E), height_formula hp hE (indicator_measure_property _ _) hj, integral_single, h.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv.1,
      ((L.good _).G_up_properties h hj).2.2.2.2.1 E hE]
  refine ⟨h_dense_subspace, weight_inverse_exists, cone_pairing_decomposition.span_is_submodule hE, transitive_via, fun x y hxy => ?_, fun x y hxy => ?_,
    fun x y x' y' hxy hxy' => ?_⟩
  · cases hxy
    exacts [low_in_set_truncated_gauge_approximation_3 (indicator_measure_property _ _) _, ⟨_, fun _ => measurable_bdd_above_on_Ico.const 1, (unit_weight_recovers_W hE).symm⟩]
  · cases hxy with | cons_vector h _ L hj => exact relation_up_low h L hj hE | top => exact witt_congruence_pair.identity_2 _ _
  · cases hxy with
    | cons_vector h hI L hj =>
      cases hxy' with
      | cons_vector h' hI' L' hj' => rw [inner_product_truncated_pair hp hE (indicator_measure_property _ _) (indicator_measure_property _ _) hj,
          up_map_distance_exact h h' hI hI' L L' hj hj' hE]
      | top => exact mass h L hj
    | top =>
      cases hxy' with
      | cons_vector h' hI' L' hj' => rw [hermitian_trace_form_symmetric, hermitian_trace_form_symmetric (gamma_condition W E)]; exact mass h' L' hj'
      | top => exact le_rfl

namespace compatible_family_truncated_gauge_approximation
variable (hp : 7 ≤ p) (F : compatible_family_truncated_gauge_approximation D γ X)
include hp F
theorem Z_satisfies_relation (hj : j ≤ n) (hE : proper_analytic_action_data E) : witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) ((X j).up n E) (low D n γ j E) :=
  (g_operator_surjectivity D hp hE).choose_spec.span_implies_approximation_span_relation_properties (F.span hj hE)
theorem invariant_2 (F' : compatible_family_truncated_gauge_approximation D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : proper_analytic_action_data E) :
    fin_sum_inclusion ((X j).up n E) ((X' j').up n E) = fin_sum_inclusion (low D n γ j E) (low D n γ' j' E) :=
  (g_operator_surjectivity D hp hE).choose_spec.span_valuation_equality (F.span hj hE) (F'.span hj' hE)
theorem lift_sum_formula (hj : j ≤ n) (hE : proper_analytic_action_data E) :
    fin_sum_inclusion (gamma_condition W E) ((X j).up n E) = fin_sum_inclusion (gamma_condition W E) (low D n γ j E) :=
  (g_operator_surjectivity D hp hE).choose_spec.span_valuation_equality (.gen .top) (F.span hj hE)
theorem dist_low_eq_up (F' : compatible_family_truncated_gauge_approximation D γ' X') (hj : j ≤ n) (hE : proper_analytic_action_data E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, F.invariant_2 hp F hj hj hE,
    F'.invariant_2 hp F' hj hj hE, F.invariant_2 hp F' hj hj hE]
end compatible_family_truncated_gauge_approximation
theorem bounded_element_implies_property (hp : 7 ≤ p) (hE : proper_analytic_action_data E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, measurable_bdd_above_on_Ico p (δ i))
    {x : W.M.F} (h : witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) x (digit_weighted_sum D n δ E)) : is_nonpositive_on_special_set x := by
  simpa using (witt_congruence_pair.distribution_concentration_property hE (by omega) hδ h).1 0
theorem compatible_family_truncated_gauge_approximation.Z_is_equivalence (hp : 7 ≤ p) (F : compatible_family_truncated_gauge_approximation D γ X) (hj : j ≤ n) : eqv_and_measurable_structure ((X j).up n) := by
  refine lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_3 hj ⟨F.eqv j, fun E hE => ?_⟩
  have := F.Z_satisfies_relation hp le_rfl hE
  rw [up_j_identity] at this
  exact bounded_element_implies_property hp hE (shifted_gamma_satisfies_condition F.is_orthogonal_to_span_generalized j) this

theorem construct_from_eta_l {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : holds_for_small_eta η l ⊆ support_interval p) (L : iterative_sequence_structure D η l) :
    compatible_family_truncated_gauge_approximation D (interval_indicator_probabilistic_independence_bounds_3 η l) L.G where
  is_orthogonal_to_span_generalized := indicator_measure_property η l
  span _ _ hj _ _ := .gen (.cons_vector h hI L hj)
  eqv j := (L.good j).Z_is_equivalence.eqv
  unit j := (L.good j).unit
  sh _ _ _ i hj hj' hi := shift_relation_up h L i hj hj' hi
theorem zero_is_valid_truncated_gauge_approximation : compatible_family_truncated_gauge_approximation D 0 fun _ _ => 0 where
  is_orthogonal_to_span_generalized := cone_pairing_decomposition.zero_is_valid_exponent
  span _ _ _ _ hE := by rw [low_zero_is_zero hE]; exact .zero
  eqv _ g _ _ := smul_zero_eq_zero_indexed_family_kernel_3 g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl
theorem compatible_family_truncated_gauge_approximation.smul (F : compatible_family_truncated_gauge_approximation D γ X) (c : ℝ≥0) : compatible_family_truncated_gauge_approximation D (c • γ) fun j E => c • X j E where
  is_orthogonal_to_span_generalized := F.is_orthogonal_to_span_generalized.smul c
  span _ _ hj _ hE := by rw [low_scalar_compat hE F.is_orthogonal_to_span_generalized]; exact (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by simp only [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c
theorem additive_pairing_compatibility {κ : ZMod (p ^ n)} {x x' y y' : divisibility_structure W n} (hx : eqv_and_measurable_structure x) (hx' : eqv_and_measurable_structure x')
    (hxx : ∀ E, proper_analytic_action_data E → is_nonpositive_on_special_set (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y')
    (s : cone_pairing_decomposition.approx_condition_A κ x y) (s' : cone_pairing_decomposition.approx_condition_A κ x' y') :
    cone_pairing_decomposition.approx_condition_A κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have swap : ∀ {L : saturation_set → ZMod (p ^ n)}, proper_analytic_action_data (pair_height_add L E') →
      x L ⊞₂ x' L ⊞₂ (y E' ⊞₂ y' E') = x L ⊞₂ y E' ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hL
    exact ((pythagorean_indep_families ind (hx.valid_implies_well_formed _ u) (hx'.valid_implies_well_formed _ u) (hxx _ u) (hx.eqv.span_implies u) (hx'.eqv.span_implies u)
      (hy.span_implies u') (hy'.span_implies u')).2.2).symm
  rw [swap (cone_pairing_decomposition.independence_add_scalar_multiple hE κ), s E E' hE, s' E E' hE, swap hE]
theorem compatible_family_truncated_gauge_approximation.box (hp : 7 ≤ p) (F : compatible_family_truncated_gauge_approximation D γ X) (F' : compatible_family_truncated_gauge_approximation D γ' X') :
    compatible_family_truncated_gauge_approximation D (γ + γ') fun j E => X j E ⊞₂ X' j E where
  is_orthogonal_to_span_generalized := F.is_orthogonal_to_span_generalized.add F'.is_orthogonal_to_span_generalized
  span _ _ hj _ hE := by rw [low_add_decompose hE F.is_orthogonal_to_span_generalized F'.is_orthogonal_to_span_generalized]; exact (F.span hj hE).box (F'.span hj hE)
  eqv j g E hE := by rw [smul_add_distributive, F.eqv j g E hE, F'.eqv j g E hE]
  unit j β E hE := by simp only [F.unit j β E hE, F'.unit j β E hE]
  sh n j j' i hj hj' hi := additive_pairing_compatibility (F.Z_is_equivalence hp hj) (F'.Z_is_equivalence hp hj) (fun E hE => by
      have Z_satisfies_relation := (g_operator_surjectivity D hp hE).choose_spec.span_implies_approximation_span_relation_properties ((F.span hj hE).box (F'.span hj hE))
      rw [← low_add_decompose hE F.is_orthogonal_to_span_generalized F'.is_orthogonal_to_span_generalized] at Z_satisfies_relation
      exact bounded_element_implies_property hp hE (shifted_gamma_satisfies_condition (F.is_orthogonal_to_span_generalized.add F'.is_orthogonal_to_span_generalized) j) Z_satisfies_relation)
    (F.Z_is_equivalence hp hj').eqv (F'.Z_is_equivalence hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi)
variable (D) in
theorem approximate_by_rational (hp : 7 ≤ p) (h : polynomial_function_family p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ' X, compatible_family_truncated_gauge_approximation D γ' X ∧ l2_distance_squared p γ γ' < ε := by
  obtain ⟨k, η, l, c, hw, hd⟩ := finite_partition_approximation hp h hε
  have L i := (nonempty_lift_structure (D := D) (hw i).1).some
  have sum : ∀ s : Finset (Fin k), ∃ X, compatible_family_truncated_gauge_approximation D (∑ i ∈ s, c i • interval_indicator_probabilistic_independence_bounds_3 (η i) (l i)) X := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, zero_is_valid_truncated_gauge_approximation⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ⟨_, ((construct_from_eta_l (hw a).1 (hw a).2 (L a)).smul (c a)).box hp ih.choose_spec⟩
  exact ⟨_, _, (sum Finset.univ).choose_spec, hd⟩
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
