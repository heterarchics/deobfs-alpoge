module
public import Proofs.truncated_gauge_approximation
import Proofs.zmod_gauss_sum_reduction

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j j' : ℕ}

inductive good_element_structure_derivation_valuation_approximation (D : dense_data_structure W) (E : product_finite_type → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | truncation_submodule {η l : ℝ} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hI : shift_join η l ⊆ support_interval p) (L : step_finite_decomposition D η l) {j : ℕ} (hj : j ≤ n) :
      good_element_structure_derivation_valuation_approximation D E ((L.G j).up n E) (low D n (interval_indicator_probabilistic_independence_bounds_2 η l) j E)
  | top : good_element_structure_derivation_valuation_approximation D E (kernel_quotient_path_construction W E) (kernel_quotient_path_construction W E)

structure good_tuple_structure_truncated_gauge_approximation (D : dense_data_structure W) (γ : ℝ → ℝ≥0) (X : ∀ j, modular_function_space W j) : Prop where
  invariant_extends_to_all_levels : measurable_bdd_above_condition p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : product_finite_type → ZMod (p ^ n)⦄, uniform_random_variable E → Span (good_element_structure_derivation_valuation_approximation D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, uniform_random_variable E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)

variable {D : dense_data_structure W} [W.IsDense] {E : product_finite_type → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0} {X X' : ∀ j, modular_function_space W j}

omit [W.IsDense] in
theorem up_j_is_identity (x : modular_function_space W j) : x.up j = x := funext fun _ => congrArg x (funext fun _ => cast_zmod_refl _)

theorem cardinality_of_low_set (hp : 7 ≤ p) (hE : uniform_random_variable E) (h : measurable_bdd_above_condition p γ) (hj : j ≤ n) :
    inner_product_form (kernel_quotient_path_construction W E) (low D n γ j E) = j * integral_single p γ := by
  have one : kernel_quotient_path_construction W E = low D n 1 n E := by
    rw [← weighted_measure_ones_equals_plain (D := D) hE]
    exact cone_pairing_decomposition.multi_convolution_profile_equality (fun i hi => by simp [truncated_gauge, hi]) E
  rw [one, pairing_shift_mixed hp hE cone_pairing_decomposition.one_is_unit_mod_p h le_rfl, min_eq_right hj]
  simp [inner_product_module_map_teichmuller, integral_single]

variable (D) in
theorem exists_dual_optimal (hp : 7 ≤ p) (hE : uniform_random_variable E) : ∃ h_dense_subspace, span_structure (taylor_expand_map W n E) h_dense_subspace (cone_pairing_decomposition.unit_coefficient_set D E) (good_element_structure_derivation_valuation_approximation D E) := by
  obtain ⟨h_dense_subspace, H_dominates_image, step_bound_transfer⟩ := exists_good_approximant D hE
  have mass : ∀ {η l : ℝ} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) {j : ℕ} (hj : j ≤ n),
      inner_product_form (kernel_quotient_path_construction W E) (low D n (interval_indicator_probabilistic_independence_bounds_2 η l) j E) = inner_product_form (kernel_quotient_path_construction W E) ((L.G j).up n E) := fun h L j hj => by
    rw [cardinality_of_low_set hp hE (satisfies_probabilistic_independence_bounds_3 _ _) hj, ((L.good j).G_up_n_properties h hj).2.2.2.2.1 E hE, integral_single, h.first_three_moments.1]
  refine ⟨h_dense_subspace, H_dominates_image, cone_pairing_decomposition.unit_coefficient_set_is_dense hE, step_bound_transfer, fun x y hx => ?_, fun x y hx => ?_, fun x y x' y' hx hx' => ?_⟩
  · cases hx with
    | truncation_submodule h hI L hj => exact low_mem_C (satisfies_probabilistic_independence_bounds_3 _ _) _
    | top => exact ⟨_, fun _ => cone_pairing_decomposition.one_is_unit_mod_p, (weighted_measure_ones_equals_plain hE).symm⟩
  · cases hx with
    | truncation_submodule h hI L hj => exact up_low_relation h L hj hE
    | top => exact witt_congruence_pair.id_2 _ _
  · cases hx with
    | truncation_submodule h hI L hj =>
      cases hx' with
      | truncation_submodule h' hI' L' hj' =>
        rw [pairing_G_formula h h' hI hI' L L' hj hj' hE, pairing_shift_mixed hp hE (satisfies_probabilistic_independence_bounds_3 _ _) (satisfies_probabilistic_independence_bounds_3 _ _) hj]
      | top => rw [dist_symm_normed_cone_structure, mass h L hj, dist_symm_normed_cone_structure]
    | top =>
      cases hx' with
      | truncation_submodule h' hI' L' hj' => exact (mass h' L' hj').le
      | top => exact le_rfl

namespace good_tuple_structure_truncated_gauge_approximation
variable (hp : 7 ≤ p) (F : good_tuple_structure_truncated_gauge_approximation D γ X)
include hp F
theorem of_target (hj : j ≤ n) (hE : uniform_random_variable E) : witt_congruence_pair (taylor_expand_map W n E) ((X j).up n E) (low D n γ j E) :=
  let ⟨_, G⟩ := exists_dual_optimal D hp hE
  G.span_relation_implies (F.span hj hE)
theorem up_n_eq_low_iff (F' : good_tuple_structure_truncated_gauge_approximation D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : uniform_random_variable E) :
    inner_product_form ((X j).up n E) ((X' j').up n E) = inner_product_form (low D n γ j E) (low D n γ' j' E) :=
  let ⟨_, G⟩ := exists_dual_optimal D hp hE
  G.span_distance_equality (F.span hj hE) (F'.span hj' hE)
theorem top_val (hj : j ≤ n) (hE : uniform_random_variable E) : inner_product_form (kernel_quotient_path_construction W E) ((X j).up n E) = inner_product_form (kernel_quotient_path_construction W E) (low D n γ j E) :=
  let ⟨_, G⟩ := exists_dual_optimal D hp hE
  G.span_distance_equality (.gen .top) (F.span hj hE)
theorem lift_dist_eq_dist (F' : good_tuple_structure_truncated_gauge_approximation D γ' X') (hj : j ≤ n) (hE : uniform_random_variable E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq,
    F.up_n_eq_low_iff hp F hj hj hE, F'.up_n_eq_low_iff hp F' hj hj hE, F.up_n_eq_low_iff hp F' hj hj hE]
end good_tuple_structure_truncated_gauge_approximation

theorem member_implies_property_truncated_gauge_approximation (hp : 7 ≤ p) (hE : uniform_random_variable E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, measurable_bdd_above_condition p (δ i)) {x : W.M.F}
    (h : witt_congruence_pair (taylor_expand_map W n E) x (digit_weighted_sum D n δ E)) : is_nonpositive_on_special_set x := by
  simpa using (witt_congruence_pair.zmod_digit_extraction hE (by omega) hδ h).1 0

theorem good_tuple_structure_truncated_gauge_approximation.Z_equiv (hp : 7 ≤ p) (F : good_tuple_structure_truncated_gauge_approximation D γ X) (hj : j ≤ n) : eqv_and_measurable_structure ((X j).up n) :=
  ⟨(F.eqv j).comp (lift_map_is_injective hj), fun _ hE => member_implies_property_truncated_gauge_approximation hp hE (shifted_gamma_satisfies_condition F.invariant_extends_to_all_levels j) (F.of_target hp hj hE)⟩

theorem construct_valid_from_interval {η l : ℝ} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hI : shift_join η l ⊆ support_interval p) (L : step_finite_decomposition D η l) : good_tuple_structure_truncated_gauge_approximation D (interval_indicator_probabilistic_independence_bounds_2 η l) L.G where
  invariant_extends_to_all_levels := satisfies_probabilistic_independence_bounds_3 η l
  span _ _ hj _ _ := .gen (.truncation_submodule h hI L hj)
  eqv j := (L.good j).Z_equiv.eqv
  unit j := (L.good j).unit
  sh _ _ _ i := power_congruence_up h L i

theorem zero_config_valid : good_tuple_structure_truncated_gauge_approximation D 0 fun _ _ => 0 where
  invariant_extends_to_all_levels := cone_pairing_decomposition.zero_orthogonal_lift_decomposition
  span n j _ E hE := by
    have : low D n 0 j E = 0 := by
      rw [← cone_pairing_decomposition.multi_convolution_zero_profile (D := D) hE]
      exact cone_pairing_decomposition.multi_convolution_profile_equality (fun i _ => by simp [truncated_gauge]) E
    rw [this]
    exact .zero
  eqv _ g _ _ := smul_zero_eq_zero_indexed_family_kernel_2 g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl

theorem good_tuple_structure_truncated_gauge_approximation.smul (F : good_tuple_structure_truncated_gauge_approximation D γ X) (c : ℝ≥0) : good_tuple_structure_truncated_gauge_approximation D (c • γ) fun j E => c • X j E where
  invariant_extends_to_all_levels := F.invariant_extends_to_all_levels.smul c
  span n j hj E hE := by
    have : low D n (c • γ) j E = c • low D n γ j E := by
      rw [low, low, ← cone_pairing_decomposition.smul_linear_cone_pairing_decomposition hE (shifted_gamma_satisfies_condition F.invariant_extends_to_all_levels j)]
      exact cone_pairing_decomposition.multi_convolution_profile_equality (fun i _ => by simp [truncated_gauge]) E
    exact this ▸ (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by rw [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c

theorem equiv_add_x {κ : ZMod (p ^ n)} {x x' y y' : modular_function_space W n} (hx : eqv_and_measurable_structure x) (hx' : eqv_and_measurable_structure x')
    (hxx : ∀ E, uniform_random_variable E → is_nonpositive_on_special_set (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y') (s : cone_pairing_decomposition.approx_condition_A κ x y) (s' : cone_pairing_decomposition.approx_condition_A κ x' y') :
    cone_pairing_decomposition.approx_condition_A κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := fun E E' hE => by
  have sum_type_reassoc : ∀ {L}, uniform_random_variable (prod_mk_2 L E') →
      (x L ⊞₂ x' L) ⊞₂ (y E' ⊞₂ y' E') = (x L ⊞₂ y E') ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hL
    exact (pythagorean_independent_families ind (hx.phi_satisfies_property _ h₁) (hx'.phi_satisfies_property _ h₁) (hxx _ h₁) (hx.eqv.holds_operator_norm_indicator_properties h₁) (hx'.eqv.holds_operator_norm_indicator_properties h₁) (hy.holds_operator_norm_indicator_properties h₂)
      (hy'.holds_operator_norm_indicator_properties h₂)).2.2.symm
  beta_reduce
  rw [sum_type_reassoc hE, sum_type_reassoc (cone_pairing_decomposition.independent_add_multiple hE κ), s E E' hE, s' E E' hE]

theorem good_tuple_structure_truncated_gauge_approximation.box (hp : 7 ≤ p) (F : good_tuple_structure_truncated_gauge_approximation D γ X) (F' : good_tuple_structure_truncated_gauge_approximation D γ' X') : good_tuple_structure_truncated_gauge_approximation D (γ + γ') fun j E => X j E ⊞₂ X' j E := by
  have span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : product_finite_type → ZMod (p ^ n)⦄, uniform_random_variable E →
      Span (good_element_structure_derivation_valuation_approximation D E) ((X j).up n E ⊞₂ (X' j).up n E) (low D n (γ + γ') j E) := fun n j hj E hE => by
    have : low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
      rw [low, low, low, ← (weighted_measure_linearity (shifted_gamma_satisfies_condition F.invariant_extends_to_all_levels j) (shifted_gamma_satisfies_condition F'.invariant_extends_to_all_levels j) 1 hE).1]
      exact cone_pairing_decomposition.multi_convolution_profile_equality (fun i _ => by by_cases hi : i < j <;> simp [truncated_gauge, hi]) E
    exact this ▸ (F.span hj hE).box (F'.span hj hE)
  exact {
    invariant_extends_to_all_levels := F.invariant_extends_to_all_levels.add F'.invariant_extends_to_all_levels
    span := span
    eqv j g E hE := by rw [smul_add_2, F.eqv j g E hE, F'.eqv j g E hE]
    unit j β E hE := by rw [F.unit j β E hE, F'.unit j β E hE]
    sh n j j' i hj hj' hi := equiv_add_x (F.Z_equiv hp hj) (F'.Z_equiv hp hj)
      (fun E hE =>
        let ⟨_, G⟩ := exists_dual_optimal D hp hE
        member_implies_property_truncated_gauge_approximation hp hE (shifted_gamma_satisfies_condition (F.invariant_extends_to_all_levels.add F'.invariant_extends_to_all_levels) j) (G.span_relation_implies (span hj hE)))
      (F.Z_equiv hp hj').eqv (F'.Z_equiv hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi) }

variable (D) in
theorem approximate_by_valid (hp : 7 ≤ p) (h : approximation_transfer_3 p γ) {ε : ℝ} (hε : 0 < ε) : ∃ γ' X, good_tuple_structure_truncated_gauge_approximation D γ' X ∧ l2_distance_squared p γ γ' < ε := by
  obtain ⟨k, η, l, c, par, lt⟩ := finite_sum_approximation_module_map_teichmuller hp h hε
  obtain ⟨X, F⟩ : ∃ X, good_tuple_structure_truncated_gauge_approximation D (∑ i, c i • interval_indicator_probabilistic_independence_bounds_2 (η i) (l i)) X := by
    refine Finset.sum_induction _ (fun γ => ∃ X, good_tuple_structure_truncated_gauge_approximation D γ X) (fun _ _ ⟨_, F⟩ ⟨_, F'⟩ => ⟨_, F.box hp F'⟩)
      ⟨_, zero_config_valid⟩ fun i _ => ?_
    obtain ⟨L⟩ := sorted_enumeration_exists (D := D) (par i).1
    exact ⟨_, (construct_valid_from_interval (par i).1 (par i).2 L).smul (c i)⟩
  exact ⟨_, X, F, lt⟩

end entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
