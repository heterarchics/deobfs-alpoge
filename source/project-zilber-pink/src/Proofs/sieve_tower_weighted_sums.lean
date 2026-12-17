import Proofs.property_transference_main
import Proofs.scaled_weight_cover
import Proofs.sieve_tower_construction

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula root_system_parameters sieve_parameter_context exact_normal_structure construct_base_data_with_constants)

namespace auxiliary_data_existence
open entropy_decomposition_determinant.module_map_teichmuller hiding good_sequence_properties step_data_transference_main partition_block seminorm_structure apply_group_element_at_index wt lift_zmod_equidistribution_approximation filtration_structure_module_map_teichmuller_2 matrix_step_function_data_structure theorem_combining_ld_tb central_element scaled_tau_function step_construction count_in_set p_adic_condition triplet_structure filtration_existence_property_module_map_teichmuller equidistribution_property
open measure_minkowski_constructions.mirror_pair_structure valued_lattice

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ}

structure auxiliary_structure_auxiliary_data_existence (R : ultrafilter_growth_data) (τ : ι → ℝ≥0) (W : main_structure_measure_minkowski_constructions R a b c) (Z : seminorm_structure dep → indexed_integer_family_abbrev) : Prop where
  indexed_family_indep : R.indexed_family_independence Z (scaled_weight_function dep R τ)
  addition_preserves_covering : ∀ y, valid_params_structure R τ y → R.indexed_family_independence (apply_group_element_at_index dep y Z) (scaled_weight_function dep R τ)
  main_property_preserved_under_iteration : ∀ y E, R.zmod_equidistribution_main Z E → R.zmod_equidistribution_main (apply_group_element_at_index dep y Z) fun p => apply_group_element_at_index dep (reduce_mod_m_transference_main p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  morphism_additivity : ∀ y, valid_params_structure R τ y → ∀ s s' t t',
    weighted_object_construction dep W Z y (s + s') (t + t') = weighted_object_construction dep W Z y s t ⊞ weighted_object_construction dep W Z y s' t'
  morphism_smul_homogeneity : ∀ y, valid_params_structure R τ y → ∀ (ξ : ℝ≥0) s t, weighted_object_construction dep W Z y (ξ • s) (ξ • t) = ξ • weighted_object_construction dep W Z y s t
  morphism_eq_zero_iff : ∀ y, valid_params_structure R τ y → ∀ s t, weighted_object_construction dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  morphism_y_redundant_when_dominated : ∀ y, valid_params_structure R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (partition_block.b_matrix_equality_from_gamma β) = 0) → weighted_object_construction dep W Z y s t = weighted_object_construction dep W Z 0 s t
  degree_of_morphism : ∀ y, valid_params_structure R τ y → ∀ s t, W.D (weighted_object_construction dep W Z y s t) = fin_sum_inclusion (weighted_object_construction dep W Z y s t) (weighted_object_from_tau dep W τ Z y)
  cross_pairing_vanishes : ∀ y, valid_params_structure R τ y → ∀ s t, fin_sum_inclusion (weighted_object_construction dep W Z y s 0) (weighted_object_construction dep W Z y 0 t) = 0
  tower_top_at_depth_one_transference_main : ∀ y, valid_params_structure R τ y → ∀ 𝔭 : transcendental_witness, 𝔭.base_change_data R → 𝔭.depth R = 1 → W.tocone_framework.Top 𝔭 (weighted_object_from_tau dep W τ Z y)
  tower_valuation_pairing : ∀ y, valid_params_structure R τ y → ∀ 𝔭 : transcendental_witness, 𝔭.base_change_data R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.tocone_framework.dense_subfield_structure_def 𝔭 (weighted_object_construction dep W Z y s t) (weighted_object_construction dep W Z y s' t')
  valuation_equality_at_fin : ∀ y, valid_params_structure R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (transcendental_witness.fin u).base_change_data R → 0 < (transcendental_witness.fin u).depth R →
    2 * (transcendental_witness.fin u).depth R < τ l → y l = ring_hom_agreement_on_vanishing_elements u → ∀ s : partition_block dep → ℝ≥0, (∀ β, s β = if partition_block.b_matrix_equality_from_gamma β = l then 1 else 0) →
    W.ν (.fin u) (weighted_object_construction dep W Z y s 0) = W.ν (.fin u) (weighted_object_construction dep W Z 0 s 0)
  nu_invariant_y_independence : W.tocone_framework.sieve_parameter_context → ∀ u : ℕ → ℕ, (transcendental_witness.inf u).base_change_data R → (transcendental_witness.inf u).depth R = 1 → ∀ y, vanishing_condition_transference_main R y →
    W.ν (.inf u) (weighted_object_from_tau dep W τ Z y) = W.ν (.inf u) (weighted_object_from_tau dep W τ Z 0)
end Frames

def matrix_unit_factorization : Prop :=
  ∀ (R : ultrafilter_growth_data) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), 0 < R.n →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    ∃ Z : seminorm_structure dep → indexed_integer_family_abbrev, ∀ {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c), auxiliary_structure_auxiliary_data_existence dep R τ W Z

section main_construction_data_additive_combinatorics_sieve
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : ultrafilter_growth_data}

structure matrix_step_function_data_structure (X : root_system_parameters) (R : ultrafilter_growth_data) (τ : ι → ℝ≥0) where
  S : exact_normal_structure X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : seminorm_structure dep → indexed_integer_family_abbrev
  lifted_char_poly_eval : auxiliary_structure_auxiliary_data_existence dep R τ (construct_base_data_with_constants S.tomirror_pair_structure hn) Z
  E : ∀ p : ℕ × Nat.Primes, seminorm_structure dep → probabilistic_independence_bounds.saturation_set → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.zmod_equidistribution_main Z E

namespace matrix_step_function_data_structure
variable {dep} {X : root_system_parameters} {τ : ι → ℝ≥0} (d : matrix_step_function_data_structure dep X R τ)

abbrev T : mirror_pair_structure R := d.S.tomirror_pair_structure
def s : ℝ := √d.T.κ
def scaled_y0 (y : ι → integer_sequences) (s t : partition_block dep → ℝ≥0) : d.T.X := weighted_object_construction dep (construct_base_data_with_constants d.T d.hn) d.Z y s t
def p_in_weight_set (y : ι → integer_sequences) : d.T.X := d.scaled_y0 y (fun β => τ (partition_block.b_matrix_equality_from_gamma β)) 0
def val (x : step_data_transference_main dep (ι → integer_sequences)) : d.T.target_type_from_choose_construction := (d.T.pair_shift (d.scaled_y0 x.y x.s x.t)).step (x.β * d.s)
def stewart_theorem_identity (z : ι → integer_sequences) : Set d.T.target_type_from_choose_construction := {U | ∃ V, d.T.zmod_char_group_homomorphism V = U ∧ d.T.stewart_theorem_identity (d.p_in_weight_set z) V}
def fintype_index (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.target_type_from_choose_construction) : ℝ := d.T.level_bound u (g * d.s) (d.T.bound_witness U) (d.T.bound_witness U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.iterate_f_bound p.1)

theorem s_is_positive : 0 < d.s := Real.sqrt_pos.2 d.T.kappa_pos_2

include d in
theorem condition_implies_boundedness {y : ι → integer_sequences} (hy : vanishing_condition_transference_main R y) : valid_params_structure R τ y :=
  fun l => ⟨(hy l).1, (hy l).2.trans_lt (by exact_mod_cast (d.hτ l).1)⟩

include d in
theorem base_case_relation_at_zero : valid_params_structure R τ 0 := by
  refine fun l => ⟨ultrafilter_growth_data.constant_is_subexponential _, ?_⟩
  have := (ultrafilter_growth_data.ultralimit_unique (R := R) (entropy_decomposition_determinant.module_map_teichmuller.adjugate_partial_update.log_const_over_J_tendsto_zero (R := R) (0 : ℤ))).trans_lt (d.hτ l).1
  exact this

variable {y z : ι → integer_sequences} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : valid_params_structure R τ y) : d.T.choose_bounded_ideal_data.Top (P₀ R) (d.p_in_weight_set y) :=
  d.lifted_char_poly_eval.tower_top_at_depth_one_transference_main y hy _ inf_u0_has_depth_one.1 inf_u0_has_depth_one.2

theorem vanishes_on_zero (hy : valid_params_structure R τ y) {s t : partition_block dep → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y (partition_block.b_matrix_equality_from_gamma β) = 0) :
    d.scaled_y0 y s t = d.scaled_y0 0 s t :=
  d.lifted_char_poly_eval.morphism_y_redundant_when_dominated y hy s t h

theorem additive_in_weights (hy : valid_params_structure R τ y) (s s' t t' : partition_block dep → ℝ≥0) :
    d.scaled_y0 y (s + s') (t + t') = d.scaled_y0 y s t ⊞ d.scaled_y0 y s' t' :=
  d.lifted_char_poly_eval.morphism_additivity y hy s s' t t'

theorem homogeneous_in_weights (hy : valid_params_structure R τ y) (ξ : ℝ≥0) (s t : partition_block dep → ℝ≥0) : d.scaled_y0 y (ξ • s) (ξ • t) = ξ • d.scaled_y0 y s t :=
  d.lifted_char_poly_eval.morphism_smul_homogeneity y hy ξ s t

theorem d_T_D_of_eq (hy : valid_params_structure R τ y) (s t : partition_block dep → ℝ≥0) : d.T.D (d.scaled_y0 y s t) = fin_sum_inclusion (d.scaled_y0 y s t) (d.p_in_weight_set y) :=
  d.lifted_char_poly_eval.degree_of_morphism y hy s t

theorem pairing_formula_two_elements (hy : valid_params_structure R τ y) (s t : partition_block dep → ℝ≥0) : fin_sum_inclusion (d.scaled_y0 y s 0) (d.scaled_y0 y 0 t) = 0 :=
  d.lifted_char_poly_eval.cross_pairing_vanishes y hy s t

theorem zero_t (hy : valid_params_structure R τ y) (t : partition_block dep → ℝ≥0) : d.T.choose_bounded_ideal_data.dense_subfield_structure_def (P₀ R) (d.p_in_weight_set y) (d.scaled_y0 y 0 t) :=
  d.lifted_char_poly_eval.tower_valuation_pairing y hy _ inf_u0_has_depth_one.1 (inf_u0_has_depth_one.2.symm ▸ one_pos) _ _ _ _

theorem valuation_preserved_under_scaling (hy : valid_params_structure R τ y) (s t : partition_block dep → ℝ≥0) :
    d.T.approximable_by_witness (d.scaled_y0 y s t) fun p => d.T.ζ p (apply_group_element_at_index dep (reduce_mod_m_transference_main p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt dep s t) :=
  d.T.K_operator_matches_zeta (fun α => ⟨_, (d.lifted_char_poly_eval.addition_preserves_covering y hy).sum_satisfies α⟩) (d.lifted_char_poly_eval.main_property_preserved_under_iteration y _ d.hat) _

theorem matrix_content {x : step_data_transference_main dep (ι → integer_sequences)} (hy : valid_params_structure R τ x.y) (hx : x.transcendence_setup_transcendence_approximation_main) :
    Continuous fun c => entropy_decomposition_determinant.val ((d.T.pair_shift (d.scaled_y0 x.y x.s x.t)).step c) := by
  refine (d.valuation_preserved_under_scaling hy _ _).val_step_continuous (fun e => ?_) ?_
  · have := (d.lifted_char_poly_eval.morphism_eq_zero_iff x.y hy x.s x.t).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (d.lifted_char_poly_eval.main_property_preserved_under_iteration x.y _ d.hat).1] with p hp hu using hp _ _ hu

theorem val_x_in (x : step_data_transference_main dep (ι → integer_sequences)) (hy : valid_params_structure R τ x.y) (hx : x.transcendence_setup_transcendence_approximation_main) : d.val x ∈ d.stewart_theorem_identity x.y := by
  have e : d.T.pairing_with_nu (d.scaled_y0 x.y x.s x.t) (d.p_in_weight_set x.y) = d.T.D (d.scaled_y0 x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.d_T_D_of_eq hy _ _).trans_le (d.T.choose_bounded_ideal_data.inner_product_inequality_bound _ _ _ inf_u0_has_depth_one.1))
  obtain ⟨V, hV, h⟩ := exists_lift_extension _ (d.matrix_content hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem val_in_tight_set_zero (x : step_data_transference_main dep (ι → integer_sequences)) (hy : vanishing_condition_transference_main R x.y) (hx : x.transcendence_setup_transcendence_approximation_main) : d.val x ∈ d.stewart_theorem_identity 0 := by
  have e : d.T.choose_bounded_ideal_data.ν (P₀ R) (d.p_in_weight_set x.y) = d.T.choose_bounded_ideal_data.ν (P₀ R) (d.p_in_weight_set 0) :=
    d.lifted_char_poly_eval.nu_invariant_y_independence d.T.scaling _ inf_u0_has_depth_one.1 inf_u0_has_depth_one.2 x.y hy
  have h := d.val_x_in x (d.condition_implies_boundedness hy) hx
  simpa only [stewart_theorem_identity, equiv_preserves_relation_witness_weighted_valuation e] using h

theorem corner_pair (t : partition_block dep → ℝ≥0) (U : d.T.target_type_from_choose_construction) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.scaled_y0 0 0 0 = 0 := (d.lifted_char_poly_eval.morphism_eq_zero_iff 0 d.base_case_relation_at_zero 0 0).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, map_is.integrable_zero_2, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.additive_in_weights d.base_case_relation_at_zero 0 0 f g
    rw [add_zero] at this
    rw [this, map_is.box]
    simpa using (le_inf hf hg).trans (step_function_structure_entropy_decomposition_determinant.step_inf_le_binary_sup_step _ _ 0 0)
  | single β ξ =>
    have := d.homogeneous_in_weights d.base_case_relation_at_zero ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, map_is.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [normed_smul_metric_space.zero_smul', step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, ite_eq_left le_rfl]
      exact le_top
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ, zero_div]
      exact h β

theorem scaling_sieve_tower_construction (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (V V' : d.T.neighborhood_structure) :
    d.fintype_index u g (d.T.zmod_char_group_homomorphism V) (d.T.zmod_char_group_homomorphism V') = d.T.level_bound u (g * d.s) V V' / d.s := by
  rw [fintype_index, s_limit_well_defined hu (mul_nonneg hg d.s_is_positive.le) (d.T.map_left_inverse _) (d.T.map_left_inverse _)]

theorem upper_bound_depth_rel (U U' : d.T.target_type_from_choose_construction) (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) :
    d.fintype_index u g U U' ≤ (transcendental_witness.fin u).depth R * g * rel U U' := by
  have := s_limit_upper_bound hu (mul_nonneg hg d.s_is_positive.le) (d.T.bound_witness U) (d.T.bound_witness U')
  rw [map_left_inverse, map_left_inverse] at this
  rw [fintype_index, div_le_iff₀ d.s_is_positive]
  linarith

theorem triangle_inequality_sieve_tower_construction_3 (U U' u_sub : d.T.target_type_from_choose_construction) (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) :
    d.fintype_index u g U u_sub ≤ d.fintype_index u g U U' + d.fintype_index u g U' u_sub := by
  rw [fintype_index, fintype_index, fintype_index, ← add_div]
  exact div_le_div_of_nonneg_right (s_limit_triangle_inequality hu (mul_nonneg hg d.s_is_positive.le) _ _ _) d.s_is_positive.le

theorem sup_subadditive_sieve_tower_construction (U' : d.T.target_type_from_choose_construction) (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (hz : valid_params_structure R τ z) :
    ∀ U₁ ∈ d.stewart_theorem_identity z, ∀ U₂ ∈ d.stewart_theorem_identity z, d.fintype_index u g (U₁ ⊔ U₂) U' ≤ d.fintype_index u g U₁ U' + d.fintype_index u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.choose_sub_module_element.surj U'
  have := h₁.1.s_limit_sup_bound h₂.1 hu (mul_nonneg hg d.s_is_positive.le) V'
  rw [(h₁.topological_lattice_properties (d.top hz) h₂).2.2, add_zero] at this
  rw [← ultraproduct_map_preserves_sup, d.scaling_sieve_tower_construction hu hg, d.scaling_sieve_tower_construction hu hg, d.scaling_sieve_tower_construction hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.s_is_positive.le

theorem inf_subadditive_sieve_tower_construction (U' : d.T.target_type_from_choose_construction) (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (hz : valid_params_structure R τ z) :
    ∀ U₁ ∈ d.stewart_theorem_identity z, ∀ U₂ ∈ d.stewart_theorem_identity z, d.fintype_index u g U' (U₁ ⊓ U₂) ≤ d.fintype_index u g U' U₁ + d.fintype_index u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.choose_sub_module_element.surj U'
  have := h₁.1.s_limit_inf_bound h₂.1 hu (mul_nonneg hg d.s_is_positive.le) V'
  rw [(h₁.topological_lattice_properties (d.top hz) h₂).2.2, add_zero] at this
  rw [← ultraproduct_map_preserves_inf, d.scaling_sieve_tower_construction hu hg, d.scaling_sieve_tower_construction hu hg, d.scaling_sieve_tower_construction hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.s_is_positive.le

theorem derivation_image (s : partition_block dep → ℝ≥0) (β : ℝ) (l : ι) (hl : dep l = 1) (hu : (transcendental_witness.fin u).base_change_data R)
    (hd : 0 < (transcendental_witness.fin u).depth R) (h2 : 2 * (transcendental_witness.fin u).depth R < τ l) (hg : 0 ≤ g) (hz : valid_params_structure R τ z)
    (e : z l = ring_hom_agreement_on_vanishing_elements u) (hs : ∀ b, s b = if partition_block.b_matrix_equality_from_gamma b = l then 1 else 0) :
    d.fintype_index u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (step_shift_nonpositive_general (x := d.scaled_y0 z s 0) (x' := d.scaled_y0 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.s_is_positive.le) (d.lifted_char_poly_eval.valuation_equality_at_fin z hz u l hl hu hd h2 e s hs)
    (d.T.map_left_inverse _).le ?_) d.s_is_positive.le
  rw [map_left_inverse, ← sub_mul]
  rfl

theorem sum_lower_bound_sieve_tower_construction_3 {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) (ω : ι → ℝ≥0) (γ : ℝ) (U K : d.T.target_type_from_choose_construction)
    (hu : ∀ f, (transcendental_witness.fin (u f)).base_change_data R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (transcendental_witness.fin (u f)).places_are_coprime R (.fin (u f')))
    (hz : valid_params_structure R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.stewart_theorem_identity z) (hK : K ∈ d.stewart_theorem_identity 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω (partition_block.b_matrix_equality_from_gamma β), 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω (partition_block.b_matrix_equality_from_gamma β), γ⟩ ≤ K) :
    (∑ f, (transcendental_witness.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.fintype_index (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.scaled_y0 z 0 (fun β => ω (partition_block.b_matrix_equality_from_gamma β)) = d.scaled_y0 0 0 fun β => ω (partition_block.b_matrix_equality_from_gamma β) := d.vanishes_on_zero hz fun _ => .inl zero_le
  have e : (d.p_in_weight_set z ⊞ d.scaled_y0 0 0 (fun β => ω (partition_block.b_matrix_equality_from_gamma β)) : d.T.X) = d.p_in_weight_set 0 ⊞ d.scaled_y0 0 0 fun β => ω (partition_block.b_matrix_equality_from_gamma β) := by
    rw [p_in_weight_set, p_in_weight_set, ← d.additive_in_weights d.base_case_relation_at_zero, ← inv, ← d.additive_in_weights hz]
    exact d.vanishes_on_zero hz fun β => (hω (partition_block.b_matrix_equality_from_gamma β)).imp (fun h => by simp [h]) And.right
  have hi₀ := d.pairing_formula_two_elements d.base_case_relation_at_zero (fun β => τ (partition_block.b_matrix_equality_from_gamma β)) fun β => ω (partition_block.b_matrix_equality_from_gamma β)
  have h := mirror_pair_structure.sum_lower_bound_sieve_tower_construction_3 (d.top d.base_case_relation_at_zero) ((d.d_T_D_of_eq d.base_case_relation_at_zero _ _).trans ((normed_lattice_class.hermitian_trace_form_symmetric _ _).trans hi₀)) hi₀.ge
    (d.zero_t d.base_case_relation_at_zero _) (inv ▸ d.zero_t hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.s_is_positive.le⟩) hd
  simp only [fun f => d.scaling_sieve_tower_construction (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.s_is_positive]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem sigma_over_lambda_tendsto_sieve_tower_construction_3 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.density_zero_filter_primes (𝓝 d.s) := by
  refine (d.T.deriv_val_tendsto.sqrt.comp R.fst_tendsto_ultrafilter_limit_independence_3).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem exists_eval_and {x : boolean_formula (step_data_transference_main dep (ι → integer_sequences))} (hx : x.holds_free_lattice_evaluation fun a => valid_params_structure R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main) :
    ∃ V, d.T.zmod_char_group_homomorphism V = x.eval d.val ∧
      d.T.tendsto_residual_condition V fun p => (x.map (step_data_transference_main.map (reduce_mod_m_transference_main p.1 _))).eval (step_construction (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.val_x_in a hx.1 hx.2
    refine ⟨V, hV, (d.valuation_preserved_under_scaling hx.1 a.s a.t).step_well_defined (d.matrix_content hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.sigma_over_lambda_tendsto_sieve_tower_construction_3.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [ultraproduct_map_preserves_sup, hV, hV']; rfl, h.height_sup_le_bounded_arithmetic_instances_3 h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [ultraproduct_map_preserves_inf, hV, hV']; rfl, h.good_map_inter h'⟩

theorem tendsto_lambda_real_valued : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.density_zero_filter_primes atTop :=
  d.T.tendsto_lambda_real_valued.comp R.fst_tendsto_ultrafilter_limit_independence_3

theorem tower_one_lower_bound : Tendsto d.σ R.density_zero_filter_primes atTop := by
  refine (d.sigma_over_lambda_tendsto_sieve_tower_construction_3.pos_mul_atTop d.s_is_positive d.tendsto_lambda_real_valued).congr' ?_
  filter_upwards [d.tendsto_lambda_real_valued.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.density_zero_filter_primes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have holds_for_small_eta : ∀ᶠ p in R.density_zero_filter_primes, (p.2 : ℕ) ∈ R.holds_for_small_eta p.1 := R.filter_prod_equiv.2 (R.second_component_in_ultrafilter_limit_independence.mono fun _ h _ => h)
  filter_upwards [d.sigma_over_lambda_tendsto_sieve_tower_construction_3.eventually_le_const (lt_add_one _), holds_for_small_eta, d.tendsto_lambda_real_valued.eventually_ge_atTop 1,
    d.tendsto_lambda_real_valued.eventually_ge_atTop (|C| * (d.s + 1)), R.fst_tendsto_ultrafilter_limit_independence_3.eventually d.T.lam_sq_bounded_by_J,
    R.fst_tendsto_ultrafilter_limit_independence_3.eventually (ultrafilter_growth_data.tendsto_R_J_atTop.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.shifted_submodule_membership h₂ h₆).2.1

theorem ex : ∀ᶠ p in R.density_zero_filter_primes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
    probabilistic_independence_bounds.proper_analytic_action_data fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.tower_one_lower_bound.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def main_instance : main_structure_transference_main dep X R τ where
  𝔏 := d.T.target_type_from_choose_construction
  val := d.val
  Tight := d.stewart_theorem_identity
  fintype_index := d.fintype_index
  val_inv _ _ _ _ hy h := by simp only [val, d.vanishes_on_zero hy fun β => .inl (h β)]
  corner := d.corner_pair
  val_x_in := d.val_x_in
  val_in_tight_set_zero := d.val_in_tight_set_zero
  tight_sup_closed _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.ultraproduct_map_preserves_sup _ _, (h.topological_lattice_properties (d.top hz) h').1⟩
  inf_closed_tight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.ultraproduct_map_preserves_inf _ _, (h.topological_lattice_properties (d.top hz) h').2.1⟩
  upper_bound_depth_rel _ _ := d.upper_bound_depth_rel
  triangle_inequality_sieve_tower_construction_3 _ _ := d.triangle_inequality_sieve_tower_construction_3
  sup_subadditive_sieve_tower_construction _ _ _ := d.sup_subadditive_sieve_tower_construction
  inf_subadditive_sieve_tower_construction _ _ _ := d.inf_subadditive_sieve_tower_construction
  con _ _ _ s β l hl hu hd h2 hg hz e hs := d.derivation_image s β l hl hu hd h2 hg hz e hs
  sum_lower_bound_sieve_tower_construction_3 u g _ ω γ U K hu hd hz hω _ _ := d.sum_lower_bound_sieve_tower_construction_3 u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  tower_one_lower_bound := d.tower_one_lower_bound
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.exists_eval_and hx
    obtain ⟨V', hV', h'⟩ := d.exists_eval_and hx'
    exact hV ▸ hV' ▸ h.ultraproduct_rel_tendsto h'

end matrix_step_function_data_structure
end main_construction_data_additive_combinatorics_sieve

theorem implies_auxiliary_data_existence (hF : matrix_unit_factorization) (X : root_system_parameters) : G_property_transference_main_4 X := by
  intro h R ι _ _ dep τ hι not_indep_x hτ
  obtain ⟨l⟩ := hι
  have hn : 0 < R.n := (not_indep_x l).1.trans_le (not_indep_x l).2
  obtain ⟨S⟩ := h R hn
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := hF R dep τ hn not_indep_x hτ
  have F := one_point_weighted_sum_probabilistic_independence_bounds (construct_base_data_with_constants S.tomirror_pair_structure hn)
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.v_mod_p_reduction F.indexed_family_indep.1 F.indexed_family_indep.rel_implies_rel
  exact ⟨matrix_step_function_data_structure.main_instance ⟨S, hn, hτ, Z, F, E, hE⟩⟩

end auxiliary_data_existence

theorem holds_transference_main_2 : auxiliary_data_existence.matrix_unit_factorization := by
  intro R ι _ _ dep τ hn not_indep_x hτ
  have hd : ∀ l, dep l ≤ R.n := fun l => (not_indep_x l).2
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := exists_weighted_cover dep R hτ
  refine ⟨Z, fun {a b c} W => ?_⟩
  exact
    { indexed_family_indep := one_point_weighted_sum_probabilistic_independence_bounds
      addition_preserves_covering := fun y hy => addition_preserves_covering one_point_weighted_sum_probabilistic_independence_bounds hy
      main_property_preserved_under_iteration := fun y E hE => main_property_preserved_under_iteration hE
      morphism_additivity := fun y hy s s' t t' => morphism_additivity hn hd hτ one_point_weighted_sum_probabilistic_independence_bounds hy s s' t t'
      morphism_smul_homogeneity := fun y hy ξ s t => morphism_smul_homogeneity hn hd hτ one_point_weighted_sum_probabilistic_independence_bounds hy ξ s t
      morphism_eq_zero_iff := fun y hy s t => morphism_eq_zero_iff hn hd hτ one_point_weighted_sum_probabilistic_independence_bounds hy
      morphism_y_redundant_when_dominated := fun y hy s t h => morphism_y_redundant_when_dominated hn hd hτ one_point_weighted_sum_probabilistic_independence_bounds hy h
      degree_of_morphism := fun y hy s t => degree_of_morphism hn hd hτ one_point_weighted_sum_probabilistic_independence_bounds hy s t
      cross_pairing_vanishes := fun y hy s t => cross_pairing_vanishes hn hd hτ one_point_weighted_sum_probabilistic_independence_bounds hy s t
      tower_top_at_depth_one_transference_main := fun y hy 𝔭 h_intro_var_8 factorial_smul_divided_power => tower_top_at_depth_one_transference_main hn hd hτ one_point_weighted_sum_probabilistic_independence_bounds hy h_intro_var_8 factorial_smul_divided_power
      tower_valuation_pairing := fun y hy 𝔭 h_intro_var_8 factorial_smul_divided_power s s' t t' => tower_valuation_pairing hn hd one_point_weighted_sum_probabilistic_independence_bounds hy h_intro_var_8 factorial_smul_divided_power s s' t t'
      valuation_equality_at_fin := fun y hy u l hl hu hdu h2 e s hs => valuation_equality_at_fin hn hd hτ one_point_weighted_sum_probabilistic_independence_bounds hy hl hu hdu h2 e hs
      nu_invariant_y_independence := fun hs u hu hdu y hy => nu_invariant_y_independence hn hd hτ one_point_weighted_sum_probabilistic_independence_bounds hs hu hdu hy }

theorem unconditional_x (X : root_system_parameters) : G_property_transference_main_4 X := auxiliary_data_existence.implies_auxiliary_data_existence holds_transference_main_2 X

end bounded_height_framework.G
