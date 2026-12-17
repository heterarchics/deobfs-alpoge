module

public import Proofs.perturbation_invariance
public import Proofs.bounded_vector_construction
import Proofs.adjugate_matrix_surjective

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions adjugate_partial_update

def scaled_tau_function (R : ultrafilter_growth_data) (τ : Fin 7 → ℝ≥0) : seminorm_structure R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.b_matrix_equality_from_gamma * R.J i
  | (_, true) => R.log_J_squared

variable {R : ultrafilter_growth_data} {τ : Fin 7 → ℝ≥0} {Z : seminorm_structure R.n → indexed_integer_family_abbrev} {y : triplet_structure integer_sequences}

private theorem scaled_weight_properties (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : seminorm_structure R.n) :
    R.sequence_growth_bounds (scaled_tau_function R τ α) ∧ R.weight_function_sieve_bilinear_intersection_axioms (scaled_tau_function R τ α) = one_point_case_split_teichmuller_lift_aggregation (fun β => τ β.b_matrix_equality_from_gamma) 0 α := by
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨h1, h2⟩ :=
      scaled_J_is_small_and_limit_t (R := R) (t := τ β.b_matrix_equality_from_gamma) (mod_cast (hτ β.b_matrix_equality_from_gamma).1) (mod_cast (hτ β.b_matrix_equality_from_gamma).2)
    exact ⟨h1, by simpa [scaled_tau_function, one_point_case_split_teichmuller_lift_aggregation] using h2⟩
  · exact ⟨is_small_and_zero.1, by simpa [scaled_tau_function, one_point_case_split_teichmuller_lift_aggregation] using (is_small_and_zero (R := R)).2⟩

private theorem componentwise_bound_transfer {σ : Type} [Fintype σ] {V : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} (h : R.indexed_family_independence V z)
    (α : σ) : R.equidistribution_bound_probabilistic_independence_bounds (V α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩

theorem exists_weighted_cover (R : ultrafilter_growth_data) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) :
    ∃ Z, R.indexed_family_independence Z (scaled_tau_function R τ) :=
  let ⟨V, hV, _⟩ :=
    ultrafilter_growth_data.exists_indep_family_sum_elim (Z := fun e : Empty => e.elim) (·.elim) (scaled_weight_properties hτ · |>.1)
  ⟨V, hV⟩

theorem integer_sequence_satisfies_bound (hτ : ∀ l, 0 < τ l) (y : triplet_structure ℤ) : good_sequence_properties R τ fun l => (y l : integer_sequences) := fun l =>
  ⟨ultrafilter_growth_data.constant_is_subexponential (y l), by
    simpa [ultrafilter_growth_data.weight_function_sieve_bilinear_intersection_axioms, ultrafilter_growth_data.ultralimit_unique (log_const_over_J_tendsto_zero (y l))] using hτ l⟩

theorem at_zero_holds (hτ : ∀ l, 0 < τ l) : good_sequence_properties R τ 0 := by
  convert integer_sequence_satisfies_bound (R := R) hτ 0 using 1

private theorem bound_preserved_under_split (hy : good_sequence_properties R τ y) {V : seminorm_structure R.n → indexed_integer_family_abbrev} (h : R.indexed_family_independence V (scaled_tau_function R τ))
    (β : partition_block R.n) : R.indexed_family_independence (row_update_decay.apply_equiv_x (β, false) (β, true) (y β.b_matrix_equality_from_gamma) V) (scaled_tau_function R τ) :=
  row_update_decay.row_update_preserves_bound h (by simp) <| by
    simpa [scaled_tau_function] using exp_bound_from_log_ratio (log_abs_u_over_J_tendsto_limit_adjugate_partial_update_3 (hy β.b_matrix_equality_from_gamma).1) (hy β.b_matrix_equality_from_gamma).2

theorem addition_preserves_covering (h : R.indexed_family_independence Z (scaled_tau_function R τ)) (hy : good_sequence_properties R τ y) : R.indexed_family_independence (apply_group_element_at_index y Z) (scaled_tau_function R τ) :=
  induction_on_update (P := fun V => R.indexed_family_independence V (scaled_tau_function R τ)) h fun _ β hV => bound_preserved_under_split hy hV β

private theorem bound_implies_main_property (h : R.indexed_family_independence Z (scaled_tau_function R τ)) (hy : good_sequence_properties R τ y) : cone_framework.compatible_family_truncated_gauge_approximation R (apply_group_element_at_index y Z) :=
  .locally_orthogonal_of_pointwise (addition_preserves_covering h hy)

theorem main_property_preserved_under_iteration {E} (h : R.zmod_equidistribution_main Z E) :
    R.zmod_equidistribution_main (apply_group_element_at_index y Z) fun p => apply_group_element_at_index (lift_zmod_equidistribution_approximation p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  convert entropy_asymptotic_bounds.transport_of_eigenvalue_data_via_surjective_maps h (fun p => adjugate_matrix_additive_endomorphism (lift_zmod_equidistribution_approximation p.1 ((p.2 : ℕ) ^ R.n) y))
    (.of_forall fun p => is_surjective_x _) (fun p ω => ?_) using 1 <;>
    [funext p ⟨β, b⟩ ω; funext ⟨β, b⟩] <;> cases b <;> simp [apply_group_element_at_index, adjugate_matrix_additive_endomorphism, lift_zmod_equidistribution_approximation]

variable {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)

def theorem_combining_ld_tb (Z : seminorm_structure R.n → indexed_integer_family_abbrev) (y : triplet_structure integer_sequences) (s t : partition_block R.n → ℝ≥0) : W.X := W.K (apply_group_element_at_index y Z) (wt s t)

def central_element (τ : Fin 7 → ℝ≥0) (Z : seminorm_structure R.n → indexed_integer_family_abbrev) (y : triplet_structure integer_sequences) : W.X := theorem_combining_ld_tb W Z y (fun β => τ β.b_matrix_equality_from_gamma) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.indexed_family_independence Z (scaled_tau_function R τ))
  (hy : good_sequence_properties R τ y)
include hn hτ h

section
include hy

theorem morphism_additivity (s s' t t' : partition_block R.n → ℝ≥0) :
    theorem_combining_ld_tb W Z y (s + s') (t + t') = theorem_combining_ld_tb W Z y s t ⊞ theorem_combining_ld_tb W Z y s' t' := by
  simp only [theorem_combining_ld_tb, weight_mult_additive, W.tocone_framework.kernel_additive (bound_implies_main_property h hy)]

theorem morphism_smul_homogeneity (ξ : ℝ≥0) (s t : partition_block R.n → ℝ≥0) :
    theorem_combining_ld_tb W Z y (ξ • s) (ξ • t) = ξ • theorem_combining_ld_tb W Z y s t := by
  simp only [theorem_combining_ld_tb, wt_smul_transference_main, W.tocone_framework.kernel_smul (bound_implies_main_property h hy)]

theorem morphism_eq_zero_iff {s t : partition_block R.n → ℝ≥0} : theorem_combining_ld_tb W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun e => (wt_eq_zero_iff_transference_main hn).1 (K_operator_vanishes _ (bound_implies_main_property h hy) e), ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [theorem_combining_ld_tb, (wt_eq_zero_iff_transference_main hn).2 ⟨rfl, rfl⟩, W.tocone_framework.kernel_zero (bound_implies_main_property h hy)]

theorem morphism_y_redundant_when_dominated {s t : partition_block R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.b_matrix_equality_from_gamma = 0) :
    theorem_combining_ld_tb W Z y s t = theorem_combining_ld_tb W Z 0 s t := by
  simp only [theorem_combining_ld_tb, zero_eq_id]
  refine (induction_on_update (P := fun V => R.indexed_family_independence V (scaled_tau_function R τ) ∧ W.K V (wt s t) = W.K Z (wt s t))
    ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hK⟩
  refine ⟨bound_preserved_under_split hy hV β, hK ▸ ?_⟩
  rcases hst β with hle | h0
  · have hF := cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV
    have log_height_upper_bound_height_bounds_and_monotonicity := componentwise_bound_transfer (bound_preserved_under_split hy hV β) (β, false)
    simp only [row_update_decay.apply_equiv_x, Function.update_self] at log_height_upper_bound_height_bounds_and_monotonicity
    simpa [row_update_decay.apply_equiv_x] using W.tocone_framework.entropy_update_invariance V (β, false) (β, true) 1 (y β.b_matrix_equality_from_gamma) (wt s t)
      (by simp) hF.1 hF.2 (ultrafilter_growth_data.constant_is_subexponential 1) (hy β.b_matrix_equality_from_gamma).1 (.of_forall fun _ => one_ne_zero)
      ⟨_, by simpa using log_height_upper_bound_height_bounds_and_monotonicity⟩ fun l => Finset.sum_le_sum fun j _ => by
        simp only [wt]
        split_ifs <;> simp_all
  · simp [row_update_decay.apply_equiv_x, h0]

theorem degree_of_morphism (s t : partition_block R.n → ℝ≥0) : W.D (theorem_combining_ld_tb W Z y s t) = fin_sum_inclusion (theorem_combining_ld_tb W Z y s t) (central_element W τ Z y) := by
  simp only [central_element, theorem_combining_ld_tb, wt_equals_composition hn]
  exact W.D_eq_of_weighted_construction hn (addition_preserves_covering h hy) _ (fun α => (scaled_weight_properties hτ α).2.symm) fun α j hj => by
    simp [indicator_offset_lift, character_existence_on_fiber, hj.ne']

theorem cross_pairing_vanishes (s t : partition_block R.n → ℝ≥0) : fin_sum_inclusion (theorem_combining_ld_tb W Z y s 0) (theorem_combining_ld_tb W Z y 0 t) = 0 := by
  rw [theorem_combining_ld_tb, theorem_combining_ld_tb, W.tocone_framework.kernel_inner_product_formula_indexed_family_kernel (bound_implies_main_property h hy)]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero ?_
  cases b <;> simp [wt]

theorem tower_top_at_depth_one_transference_main {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (hd : 𝔭.depth R = 1) : W.tocone_framework.Top 𝔭 (central_element W τ Z y) := by
  have hF := bound_implies_main_property h hy
  let e : partition_block R.n ↪ seminorm_structure R.n := ⟨fun β => (β, false), fun _ _ h => (Prod.mk.inj h).1⟩
  have he : ∀ β, e β = (β, false) := fun _ => rfl
  rw [central_element, theorem_combining_ld_tb, W.tocone_framework.entropy_invariant_under_embedding_reindex (apply_group_element_at_index y Z) e _ hF.1 hF.2]
  · convert W.top_property_of_construction hn h_intro_var_8 hd ((addition_preserves_covering h hy).comp e) (fun β => prime_exponent_existence hn β) fun β =>
      ⟨(hτ β.b_matrix_equality_from_gamma).1, by simpa [he, one_point_case_split_teichmuller_lift_aggregation] using ((scaled_weight_properties hτ (β, false)).2).symm⟩ using 2
    funext ⟨β, j⟩
    simp only [he, wt, indicator_offset_lift, character_existence_on_fiber, prime_exponent_existence, Fin.ext_iff]
    split_ifs <;> simp_all
  · rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]

omit hτ in
theorem tower_valuation_pairing {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (hd : 0 < 𝔭.depth R) (s s' t t' : partition_block R.n → ℝ≥0) :
    W.tocone_framework.dense_subfield_structure_def 𝔭 (theorem_combining_ld_tb W Z y s t) (theorem_combining_ld_tb W Z y s' t') :=
  W.tocone_framework.collinearity_of_K_map h_intro_var_8 (bound_implies_main_property h hy)
    (W.prime_depth_property_univ hn h_intro_var_8 hd _ _ (addition_preserves_covering h hy) fun _ => trivial) _ _

theorem valuation_equality_at_fin {u : ℕ → ℕ} (hu : (transcendental_witness.fin u).base_change_data R) (hd : 0 < (transcendental_witness.fin u).depth R)
    (h2 : 2 * (transcendental_witness.fin u).depth R < τ 6) (e : y 6 = ring_hom_agreement_on_vanishing_elements u) {s : partition_block R.n → ℝ≥0}
    (hs : ∀ β, s β = if partition_block.b_matrix_equality_from_gamma β = 6 then 1 else 0) :
    W.ν (.fin u) (theorem_combining_ld_tb W Z y s 0) = W.ν (.fin u) (theorem_combining_ld_tb W Z 0 s 0) := by
  have e1 : apply_group_element_at_index y Z (none, false) = Z (none, false) + ring_hom_agreement_on_vanishing_elements u • Z (none, true) := by
    rw [← e]
    rfl
  simp only [theorem_combining_ld_tb, zero_eq_id, wt_indicator_none_false hn hs]
  rw [W.tocone_framework.kernel_single_index_decompose (bound_implies_main_property h hy), W.tocone_framework.kernel_single_index_decompose (.locally_orthogonal_of_pointwise h), e1]
  exact W.nu_invariant_finite_depth hu hd (o := prime_exponent_existence hn none) rfl (componentwise_bound_transfer h _)
    (by rw [(scaled_weight_properties hτ _).2]; exact h2) (h.1 (none, true))
    (by simpa using independent_product_vanishing h (α := (none, false)) (γ := (none, true)) (by simp) 1)
    (by simpa using scalar_mult_preserves_adjugate_partial_update (componentwise_bound_transfer h (none, true)) 1)

end

theorem valuation_equality_depth_one_inf (hs : W.tocone_framework.sieve_parameter_context) {u : ℕ → ℕ} (hu : (transcendental_witness.inf u).base_change_data R)
    (hd : (transcendental_witness.inf u).depth R = 1) (y : triplet_structure ℤ) :
    W.ν (.inf u) (central_element W τ Z fun l => (y l : integer_sequences)) = W.ν (.inf u) (central_element W τ Z 0) := by
  have hA := integer_sequence_satisfies_bound (R := R) (fun l => (hτ l).1) y
  simp only [central_element, theorem_combining_ld_tb, zero_eq_id]
  set w := wt (fun β : partition_block R.n => τ β.b_matrix_equality_from_gamma) 0
  refine (induction_on_update (P := fun V => R.indexed_family_independence V (scaled_tau_function R τ) ∧
    W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w)) ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hν⟩
  refine ⟨bound_preserved_under_split hA hV β, hν ▸ ?_⟩
  have hloc : ∀ i, Loc ((((y β.b_matrix_equality_from_gamma : ℤ) : integer_sequences) • V (β, true)) i) := fun i => by
    obtain ⟨I, hI⟩ := hV.1 (β, true) i
    exact ⟨I, fun ω ω' hω => by simp only [smul_apply_pointwise, hI hω]⟩
  have P_holds_for_algebra_map := W.nu_invariant_y_independence hn hs hu hd (prime_exponent_existence hn β) (componentwise_bound_transfer hV _) (t := τ β.b_matrix_equality_from_gamma) (hτ β.b_matrix_equality_from_gamma).1
    (by rw [(scaled_weight_properties hτ _).2]; exact le_rfl) hloc
    (independent_product_vanishing hV (α := (β, false)) (γ := (β, true)) (by simp) _)
    (scalar_mult_preserves_adjugate_partial_update (componentwise_bound_transfer hV (β, true)) (y β.b_matrix_equality_from_gamma))
  have modular_difference_expression_derivative := W.tocone_framework.single_update_distance_squared_bound hu (W.prime_depth_property_univ hn hu (by rw [hd]; exact one_pos))
    (fun _ => trivial) (β, false) hV (bound_preserved_under_split hA hV β) w
    (fun j => wt_at_false_tag hn _ _ β j) (le_of_eq (by rw [P_holds_for_algebra_map, dist_self]))
  simp at modular_difference_expression_derivative
  exact modular_difference_expression_derivative.symm

end entropy_decomposition_determinant.module_map_teichmuller
