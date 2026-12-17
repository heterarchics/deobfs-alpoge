import Proofs.property_transference_main
import Proofs.scaled_weight_cover
import Proofs.sieve_tower_construction

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula search_witness scale_params exact_normal_structure construct_base_data_with_constants)

namespace auxiliary_data_existence
open entropy_decomposition_determinant.module_map_teichmuller hiding good_sequence_properties step_data_transference_main partition_block is_norm_on_R2 step_update wt project_x filtration_structure_module_map_teichmuller_2 matrix_step_function_data_structure weighted_pair_construction tau_weighted_element scaled_tau_function step_construction count_in_set nnreal_weighted_index tree_truncation_data filtration_existence_property_module_map_teichmuller equidistribution_property
open measure_minkowski_constructions.mirror_pair_structure valued_lattice

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ}

structure auxiliary_structure_auxiliary_data_existence (R : ultrafilter_growth_data) (τ : ι → ℝ≥0) (W : main_structure_measure_minkowski_constructions R a b c) (Z : is_norm_on_R2 dep → indexed_integer_family_abbrev) : Prop where
  indexed_family_indep : R.indexed_family_independence Z (scaled_weight_function dep R τ)
  addition_preserves_covering : ∀ y, pos_def_separated_adjoint_bounded R τ y → R.indexed_family_independence (step_update dep y Z) (scaled_weight_function dep R τ)
  opaque_predicate_preserved_under_addition : ∀ y E, R.zmod_equidistribution_main Z E → R.zmod_equidistribution_main (step_update dep y Z) fun p => step_update dep (reduce_mod_m_transference_main p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  pair_additive : ∀ y, pos_def_separated_adjoint_bounded R τ y → ∀ s s' t t',
    weighted_object_construction dep W Z y (s + s') (t + t') = weighted_object_construction dep W Z y s t ⊞ weighted_object_construction dep W Z y s' t'
  homogeneity_of_valuation_sum : ∀ y, pos_def_separated_adjoint_bounded R τ y → ∀ (ξ : ℝ≥0) s t, weighted_object_construction dep W Z y (ξ • s) (ξ • t) = ξ • weighted_object_construction dep W Z y s t
  pair_eq_zero_iff : ∀ y, pos_def_separated_adjoint_bounded R τ y → ∀ s t, weighted_object_construction dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  pair_independent_of_Z_when_dominated : ∀ y, pos_def_separated_adjoint_bounded R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (partition_block.fst_2 β) = 0) → weighted_object_construction dep W Z y s t = weighted_object_construction dep W Z 0 s t
  derivative_of_valuation_sum : ∀ y, pos_def_separated_adjoint_bounded R τ y → ∀ s t, W.D (weighted_object_construction dep W Z y s t) = inner_product_form (weighted_object_construction dep W Z y s t) (weighted_object_from_tau dep W τ Z y)
  cross_pairing_vanishes : ∀ y, pos_def_separated_adjoint_bounded R τ y → ∀ s t, inner_product_form (weighted_object_construction dep W Z y s 0) (weighted_object_construction dep W Z y 0 t) = 0
  top_element_at_depth_one : ∀ y, pos_def_separated_adjoint_bounded R τ y → ∀ 𝔭 : place_type_measure_minkowski_constructions, 𝔭.valid_encoding_structure_conditional_midpoint_protocol R → 𝔭.depth R = 1 → W.tocone_framework.Top 𝔭 (weighted_object_from_tau dep W τ Z y)
  tower_valuation_pairing : ∀ y, pos_def_separated_adjoint_bounded R τ y → ∀ 𝔭 : place_type_measure_minkowski_constructions, 𝔭.valid_encoding_structure_conditional_midpoint_protocol R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.tocone_framework.dense_subspace_structure 𝔭 (weighted_object_construction dep W Z y s t) (weighted_object_construction dep W Z y s' t')
  valuation_equality_at_fin : ∀ y, pos_def_separated_adjoint_bounded R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R → 0 < (place_type_measure_minkowski_constructions.fin u).depth R →
    2 * (place_type_measure_minkowski_constructions.fin u).depth R < τ l → y l = card_le_pow_self u → ∀ s : partition_block dep → ℝ≥0, (∀ β, s β = if partition_block.fst_2 β = l then 1 else 0) →
    W.ν (.fin u) (weighted_object_construction dep W Z y s 0) = W.ν (.fin u) (weighted_object_construction dep W Z 0 s 0)
  nu_invariant_y_independence : W.tocone_framework.scale_params → ∀ u : ℕ → ℕ, (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R → (place_type_measure_minkowski_constructions.inf u).depth R = 1 → ∀ y, vanishing_condition_transference_main R y →
    W.ν (.inf u) (weighted_object_from_tau dep W τ Z y) = W.ν (.inf u) (weighted_object_from_tau dep W τ Z 0)
end Frames

def existence_of_Z : Prop :=
  ∀ (R : ultrafilter_growth_data) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), 0 < R.n →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    ∃ Z : is_norm_on_R2 dep → indexed_integer_family_abbrev, ∀ {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c), auxiliary_structure_auxiliary_data_existence dep R τ W Z

section sieve_data_bundle
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : ultrafilter_growth_data}

structure matrix_step_function_data_structure (X : search_witness) (R : ultrafilter_growth_data) (τ : ι → ℝ≥0) where
  S : exact_normal_structure X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : is_norm_on_R2 dep → indexed_integer_family_abbrev
  lifted_char_poly_eval : auxiliary_structure_auxiliary_data_existence dep R τ (construct_base_data_with_constants S.tomirror_pair_structure hn) Z
  E : ∀ p : ℕ × Nat.Primes, is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.zmod_equidistribution_main Z E

namespace matrix_step_function_data_structure
variable {dep} {X : search_witness} {τ : ι → ℝ≥0} (d : matrix_step_function_data_structure dep X R τ)

abbrev T : mirror_pair_structure R := d.S.tomirror_pair_structure
def s : ℝ := √d.T.κ
def scaled_base_point (y : ι → integer_sequences) (s t : partition_block dep → ℝ≥0) : d.T.X := weighted_object_construction dep (construct_base_data_with_constants d.T d.hn) d.Z y s t
def base_weighted_sum (y : ι → integer_sequences) : d.T.X := d.scaled_base_point y (fun β => τ (partition_block.fst_2 β)) 0
def val (x : step_data_transference_main dep (ι → integer_sequences)) : d.T.target_type_from_choose_construction := (d.T.pair_shift (d.scaled_base_point x.y x.s x.t)).step (x.β * d.s)
def stewart_theorem_identity (z : ι → integer_sequences) : Set d.T.target_type_from_choose_construction := {U | ∃ V, d.T.mk_word V = U ∧ d.T.stewart_theorem_identity (d.base_weighted_sum z) V}
def scaled_chain_ratio_function (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.target_type_from_choose_construction) : ℝ := d.T.edge_length u (g * d.s) (d.T.preimage_2 U) (d.T.preimage_2 U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.derivation_value_valuation_bound p.1)

theorem s_pos : 0 < d.s := Real.sqrt_pos.2 d.T.kappa_pos_2

include d in
theorem condition_implies_boundedness {y : ι → integer_sequences} (hy : vanishing_condition_transference_main R y) : pos_def_separated_adjoint_bounded R τ y :=
  fun l => ⟨(hy l).1, (hy l).2.trans_lt (by exact_mod_cast (d.hτ l).1)⟩

include d in
theorem base_condition_sieve_tower_construction : pos_def_separated_adjoint_bounded R τ 0 := by
  refine fun l => ⟨ultrafilter_growth_data.const_ultrafilter_limit_independence _, ?_⟩
  have := (ultrafilter_growth_data.limit_of_eventually_constant (R := R) (entropy_decomposition_determinant.module_map_teichmuller.adjugate_partial_update.log_abs_int_over_J_tendsto_zero (R := R) (0 : ℤ))).trans_lt (d.hτ l).1
  exact this

variable {y z : ι → integer_sequences} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : pos_def_separated_adjoint_bounded R τ y) : d.T.subtype_structure_instance.Top (P₀ R) (d.base_weighted_sum y) :=
  d.lifted_char_poly_eval.top_element_at_depth_one y hy _ inf_u0_properties.1 inf_u0_properties.2

theorem vanishes_on_zero (hy : pos_def_separated_adjoint_bounded R τ y) {s t : partition_block dep → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y (partition_block.fst_2 β) = 0) :
    d.scaled_base_point y s t = d.scaled_base_point 0 s t :=
  d.lifted_char_poly_eval.pair_independent_of_Z_when_dominated y hy s t h

theorem additive_in_weights (hy : pos_def_separated_adjoint_bounded R τ y) (s s' t t' : partition_block dep → ℝ≥0) :
    d.scaled_base_point y (s + s') (t + t') = d.scaled_base_point y s t ⊞ d.scaled_base_point y s' t' :=
  d.lifted_char_poly_eval.pair_additive y hy s s' t t'

theorem homogeneous_in_weights (hy : pos_def_separated_adjoint_bounded R τ y) (ξ : ℝ≥0) (s t : partition_block dep → ℝ≥0) : d.scaled_base_point y (ξ • s) (ξ • t) = ξ • d.scaled_base_point y s t :=
  d.lifted_char_poly_eval.homogeneity_of_valuation_sum y hy ξ s t

theorem d_operator_identity (hy : pos_def_separated_adjoint_bounded R τ y) (s t : partition_block dep → ℝ≥0) : d.T.D (d.scaled_base_point y s t) = inner_product_form (d.scaled_base_point y s t) (d.base_weighted_sum y) :=
  d.lifted_char_poly_eval.derivative_of_valuation_sum y hy s t

theorem cross_vanishes (hy : pos_def_separated_adjoint_bounded R τ y) (s t : partition_block dep → ℝ≥0) : inner_product_form (d.scaled_base_point y s 0) (d.scaled_base_point y 0 t) = 0 :=
  d.lifted_char_poly_eval.cross_pairing_vanishes y hy s t

theorem upper_set (hy : pos_def_separated_adjoint_bounded R τ y) (t : partition_block dep → ℝ≥0) : d.T.subtype_structure_instance.dense_subspace_structure (P₀ R) (d.base_weighted_sum y) (d.scaled_base_point y 0 t) :=
  d.lifted_char_poly_eval.tower_valuation_pairing y hy _ inf_u0_properties.1 (inf_u0_properties.2.symm ▸ one_pos) _ _ _ _

theorem zeta_bound (hy : pos_def_separated_adjoint_bounded R τ y) (s t : partition_block dep → ℝ≥0) :
    d.T.approximable_by_witness (d.scaled_base_point y s t) fun p => d.T.ζ p (step_update dep (reduce_mod_m_transference_main p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt dep s t) :=
  d.T.K_satisfies (fun α => ⟨_, (d.lifted_char_poly_eval.addition_preserves_covering y hy).implies_pointwise α⟩) (d.lifted_char_poly_eval.opaque_predicate_preserved_under_addition y _ d.hat) _

theorem continuous_val_x {x : step_data_transference_main dep (ι → integer_sequences)} (hy : pos_def_separated_adjoint_bounded R τ x.y) (hx : x.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2) :
    Continuous fun c => entropy_decomposition_determinant.val ((d.T.pair_shift (d.scaled_base_point x.y x.s x.t)).step c) := by
  refine (d.zeta_bound hy _ _).continuous_step_function_of_gaussian_process (fun e => ?_) ?_
  · have := (d.lifted_char_poly_eval.pair_eq_zero_iff x.y hy x.s x.t).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (d.lifted_char_poly_eval.opaque_predicate_preserved_under_addition x.y _ d.hat).1] with p hp hu using hp _ _ hu

theorem val_in (x : step_data_transference_main dep (ι → integer_sequences)) (hy : pos_def_separated_adjoint_bounded R τ x.y) (hx : x.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2) : d.val x ∈ d.stewart_theorem_identity x.y := by
  have e : d.T.pairing_with_nu (d.scaled_base_point x.y x.s x.t) (d.base_weighted_sum x.y) = d.T.D (d.scaled_base_point x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.d_operator_identity hy _ _).trans_le (d.T.subtype_structure_instance.inner_product_inequality _ _ _ inf_u0_properties.1))
  obtain ⟨V, hV, h⟩ := exists_good_step _ (d.continuous_val_x hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem val_in_tight_set_zero (x : step_data_transference_main dep (ι → integer_sequences)) (hy : vanishing_condition_transference_main R x.y) (hx : x.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2) : d.val x ∈ d.stewart_theorem_identity 0 := by
  have e : d.T.subtype_structure_instance.ν (P₀ R) (d.base_weighted_sum x.y) = d.T.subtype_structure_instance.ν (P₀ R) (d.base_weighted_sum 0) :=
    d.lifted_char_poly_eval.nu_invariant_y_independence d.T.loc_scale _ inf_u0_properties.1 inf_u0_properties.2 x.y hy
  have h := d.val_in x (d.condition_implies_boundedness hy) hx
  simpa only [stewart_theorem_identity, relation_depends_only_on_valuation e] using h

theorem corner_pair (t : partition_block dep → ℝ≥0) (U : d.T.target_type_from_choose_construction) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.scaled_base_point 0 0 0 = 0 := (d.lifted_char_poly_eval.pair_eq_zero_iff 0 d.base_condition_sieve_tower_construction 0 0).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, limit_map_well_defined.zero_2, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.additive_in_weights d.base_condition_sieve_tower_construction 0 0 f g
    rw [add_zero] at this
    rw [this, limit_map_well_defined.box]
    simpa using (le_inf hf hg).trans (step_function_structure_entropy_decomposition_determinant.step_inf_le_step_sum_orthogonal_pair_lattice_steps _ _ 0 0)
  | single β ξ =>
    have := d.homogeneous_in_weights d.base_condition_sieve_tower_construction ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, limit_map_well_defined.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [normed_smul_metric_space.zero_smul', step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, ite_eq_left le_rfl]
      exact le_top
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hξ, zero_div]
      exact h β

theorem scaling_identity_sieve_tower_construction (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) (V V' : d.T.degree_bound_structure) :
    d.scaled_chain_ratio_function u g (d.T.mk_word V) (d.T.mk_word V') = d.T.edge_length u (g * d.s) V V' / d.s := by
  rw [scaled_chain_ratio_function, submodule_distance_congr hu (mul_nonneg hg d.s_pos.le) (d.T.lattice_hom_section _) (d.T.lattice_hom_section _)]

theorem upper_bound_sieve_tower_construction (U U' : d.T.target_type_from_choose_construction) (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) :
    d.scaled_chain_ratio_function u g U U' ≤ (place_type_measure_minkowski_constructions.fin u).depth R * g * rel U U' := by
  have := valuation_bound_by_height hu (mul_nonneg hg d.s_pos.le) (d.T.preimage_2 U) (d.T.preimage_2 U')
  rw [lattice_hom_section, lattice_hom_section] at this
  rw [scaled_chain_ratio_function, div_le_iff₀ d.s_pos]
  linarith

theorem triangle_inequality_sieve_tower_construction_2 (U U' u_sub : d.T.target_type_from_choose_construction) (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) :
    d.scaled_chain_ratio_function u g U u_sub ≤ d.scaled_chain_ratio_function u g U U' + d.scaled_chain_ratio_function u g U' u_sub := by
  rw [scaled_chain_ratio_function, scaled_chain_ratio_function, scaled_chain_ratio_function, ← add_div]
  exact div_le_div_of_nonneg_right (distance_triangle_inequality_witness_weighted_valuation_2 hu (mul_nonneg hg d.s_pos.le) _ _ _) d.s_pos.le

theorem sup_subadditivity_sieve_tower_construction (U' : d.T.target_type_from_choose_construction) (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) (hz : pos_def_separated_adjoint_bounded R τ z) :
    ∀ U₁ ∈ d.stewart_theorem_identity z, ∀ U₂ ∈ d.stewart_theorem_identity z, d.scaled_chain_ratio_function u g (U₁ ⊔ U₂) U' ≤ d.scaled_chain_ratio_function u g U₁ U' + d.scaled_chain_ratio_function u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.lattice_hom_data.surj U'
  have := h₁.1.distance_sup_bound h₂.1 hu (mul_nonneg hg d.s_pos.le) V'
  rw [(h₁.valuation_sup_inf_intersection (d.top hz) h₂).2.2, add_zero] at this
  rw [← lattice_hom_map_sup, d.scaling_identity_sieve_tower_construction hu hg, d.scaling_identity_sieve_tower_construction hu hg, d.scaling_identity_sieve_tower_construction hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.s_pos.le

theorem inf_subadditivity (U' : d.T.target_type_from_choose_construction) (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) (hz : pos_def_separated_adjoint_bounded R τ z) :
    ∀ U₁ ∈ d.stewart_theorem_identity z, ∀ U₂ ∈ d.stewart_theorem_identity z, d.scaled_chain_ratio_function u g U' (U₁ ⊓ U₂) ≤ d.scaled_chain_ratio_function u g U' U₁ + d.scaled_chain_ratio_function u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.lattice_hom_data.surj U'
  have := h₁.1.distance_inf_bound h₂.1 hu (mul_nonneg hg d.s_pos.le) V'
  rw [(h₁.valuation_sup_inf_intersection (d.top hz) h₂).2.2, add_zero] at this
  rw [← lattice_hom_map_inf, d.scaling_identity_sieve_tower_construction hu hg, d.scaling_identity_sieve_tower_construction hu hg, d.scaling_identity_sieve_tower_construction hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.s_pos.le

theorem congruence_bound (s : partition_block dep → ℝ≥0) (β : ℝ) (l : ι) (hl : dep l = 1) (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R)
    (hd : 0 < (place_type_measure_minkowski_constructions.fin u).depth R) (h2 : 2 * (place_type_measure_minkowski_constructions.fin u).depth R < τ l) (hg : 0 ≤ g) (hz : pos_def_separated_adjoint_bounded R τ z)
    (e : z l = card_le_pow_self u) (hs : ∀ b, s b = if partition_block.fst_2 b = l then 1 else 0) :
    d.scaled_chain_ratio_function u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (step_pairing_nonpositive (x := d.scaled_base_point z s 0) (x' := d.scaled_base_point 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.s_pos.le) (d.lifted_char_poly_eval.valuation_equality_at_fin z hz u l hl hu hd h2 e s hs)
    (d.T.lattice_hom_section _).le ?_) d.s_pos.le
  rw [lattice_hom_section, ← sub_mul]
  rfl

theorem valuation_pairing_sum_bound {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) (ω : ι → ℝ≥0) (γ : ℝ) (U K : d.T.target_type_from_choose_construction)
    (hu : ∀ f, (place_type_measure_minkowski_constructions.fin (u f)).valid_encoding_structure_conditional_midpoint_protocol R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (place_type_measure_minkowski_constructions.fin (u f)).places_are_coprime R (.fin (u f')))
    (hz : pos_def_separated_adjoint_bounded R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.stewart_theorem_identity z) (hK : K ∈ d.stewart_theorem_identity 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω (partition_block.fst_2 β), 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω (partition_block.fst_2 β), γ⟩ ≤ K) :
    (∑ f, (place_type_measure_minkowski_constructions.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.scaled_chain_ratio_function (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.scaled_base_point z 0 (fun β => ω (partition_block.fst_2 β)) = d.scaled_base_point 0 0 fun β => ω (partition_block.fst_2 β) := d.vanishes_on_zero hz fun _ => .inl zero_le
  have e : (d.base_weighted_sum z ⊞ d.scaled_base_point 0 0 (fun β => ω (partition_block.fst_2 β)) : d.T.X) = d.base_weighted_sum 0 ⊞ d.scaled_base_point 0 0 fun β => ω (partition_block.fst_2 β) := by
    rw [base_weighted_sum, base_weighted_sum, ← d.additive_in_weights d.base_condition_sieve_tower_construction, ← inv, ← d.additive_in_weights hz]
    exact d.vanishes_on_zero hz fun β => (hω (partition_block.fst_2 β)).imp (fun h => by simp [h]) And.right
  have hi₀ := d.cross_vanishes d.base_condition_sieve_tower_construction (fun β => τ (partition_block.fst_2 β)) fun β => ω (partition_block.fst_2 β)
  have h := mirror_pair_structure.valuation_pairing_sum_bound (d.top d.base_condition_sieve_tower_construction) ((d.d_operator_identity d.base_condition_sieve_tower_construction _ _).trans ((normed_lattice_class.dist_symm_normed_cone_structure _ _).trans hi₀)) hi₀.ge
    (d.upper_set d.base_condition_sieve_tower_construction _) (inv ▸ d.upper_set hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.s_pos.le⟩) hd
  simp only [fun f => d.scaling_identity_sieve_tower_construction (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.s_pos]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem sigma_over_lambda_tendsto_sieve_tower_construction_2 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.density_zero_filter_primes (𝓝 d.s) := by
  refine (d.T.deriv_val_tendsto.sqrt.comp R.fst_tendsto_ultrafilter_nat).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem exists_eval_eq_of_tight {x : boolean_formula (step_data_transference_main dep (ι → integer_sequences))} (hx : x.holds_free_lattice_evaluation fun a => pos_def_separated_adjoint_bounded R τ a.y ∧ a.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2) :
    ∃ V, d.T.mk_word V = x.eval d.val ∧
      d.T.structure_T_V_tendsto_convergence V fun p => (x.map (step_data_transference_main.map (reduce_mod_m_transference_main p.1 _))).eval (step_construction (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.val_in a hx.1 hx.2
    refine ⟨V, hV, (d.zeta_bound hx.1 a.s a.t).from_step_convergence (d.continuous_val_x hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.sigma_over_lambda_tendsto_sieve_tower_construction_2.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [lattice_hom_map_sup, hV, hV']; rfl, h.sup_2 h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [lattice_hom_map_inf, hV, hV']; rfl, h.combine_x h'⟩

theorem lam_tendsto_at_top_sieve_tower_construction : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.density_zero_filter_primes atTop :=
  d.T.lam_tendsto_at_top_sieve_tower_construction.comp R.fst_tendsto_ultrafilter_nat

theorem sigma_tendsto_at_top : Tendsto d.σ R.density_zero_filter_primes atTop := by
  refine (d.sigma_over_lambda_tendsto_sieve_tower_construction_2.pos_mul_atTop d.s_pos d.lam_tendsto_at_top_sieve_tower_construction).congr' ?_
  filter_upwards [d.lam_tendsto_at_top_sieve_tower_construction.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.density_zero_filter_primes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have shift_join : ∀ᶠ p in R.density_zero_filter_primes, (p.2 : ℕ) ∈ R.shift_join p.1 := R.filter_equiv_sigma_reindex.2 (R.eventually_snd_in_set.mono fun _ h _ => h)
  filter_upwards [d.sigma_over_lambda_tendsto_sieve_tower_construction_2.eventually_le_const (lt_add_one _), shift_join, d.lam_tendsto_at_top_sieve_tower_construction.eventually_ge_atTop 1,
    d.lam_tendsto_at_top_sieve_tower_construction.eventually_ge_atTop (|C| * (d.s + 1)), R.fst_tendsto_ultrafilter_nat.eventually d.T.lam_squared_le_J_eventually,
    R.fst_tendsto_ultrafilter_nat.eventually (ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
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
    probabilistic_independence_bounds.uniform_random_variable fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.sigma_tendsto_at_top.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def main_instance : main_structure_transference_main dep X R τ where
  𝔏 := d.T.target_type_from_choose_construction
  val := d.val
  Tight := d.stewart_theorem_identity
  scaled_chain_ratio_function := d.scaled_chain_ratio_function
  val_inv _ _ _ _ hy h := by simp only [val, d.vanishes_on_zero hy fun β => .inl (h β)]
  corner := d.corner_pair
  val_in := d.val_in
  val_in_tight_set_zero := d.val_in_tight_set_zero
  tight_sup_closed _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.lattice_hom_map_sup _ _, (h.valuation_sup_inf_intersection (d.top hz) h').1⟩
  inf_closed_tight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.lattice_hom_map_inf _ _, (h.valuation_sup_inf_intersection (d.top hz) h').2.1⟩
  upper_bound_sieve_tower_construction _ _ := d.upper_bound_sieve_tower_construction
  triangle_inequality_sieve_tower_construction_2 _ _ := d.triangle_inequality_sieve_tower_construction_2
  sup_subadditivity_sieve_tower_construction _ _ _ := d.sup_subadditivity_sieve_tower_construction
  inf_subadditivity _ _ _ := d.inf_subadditivity
  con _ _ _ s β l hl hu hd h2 hg hz e hs := d.congruence_bound s β l hl hu hd h2 hg hz e hs
  valuation_pairing_sum_bound u g _ ω γ U K hu hd hz hω _ _ := d.valuation_pairing_sum_bound u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  sigma_tendsto_at_top := d.sigma_tendsto_at_top
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.exists_eval_eq_of_tight hx
    obtain ⟨V', hV', h'⟩ := d.exists_eval_eq_of_tight hx'
    exact hV ▸ hV' ▸ h.tendsto_rel_of_tendsto_submodule_emetric_space_2 h'

end matrix_step_function_data_structure
end sieve_data_bundle

theorem implies_auxiliary_data_existence (hF : existence_of_Z) (X : search_witness) : G_property_transference_main_4 X := by
  intro h R ι _ _ dep τ hι not_indep_x hτ
  obtain ⟨l⟩ := hι
  have hn : 0 < R.n := (not_indep_x l).1.trans_le (not_indep_x l).2
  obtain ⟨S⟩ := h R hn
  obtain ⟨Z, morphism_evaluation_at_points⟩ := hF R dep τ hn not_indep_x hτ
  have F := morphism_evaluation_at_points (construct_base_data_with_constants S.tomirror_pair_structure hn)
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.existence_of_exchange_pair F.indexed_family_indep.1 F.indexed_family_indep.independence_implies
  exact ⟨matrix_step_function_data_structure.main_instance ⟨S, hn, hτ, Z, F, E, hE⟩⟩

end auxiliary_data_existence

theorem holds_transference_main_2 : auxiliary_data_existence.existence_of_Z := by
  intro R ι _ _ dep τ hn not_indep_x hτ
  have hd : ∀ l, dep l ≤ R.n := fun l => (not_indep_x l).2
  obtain ⟨Z, morphism_evaluation_at_points⟩ := exists_weighted_cover dep R hτ
  refine ⟨Z, fun {a b c} W => ?_⟩
  exact
    { indexed_family_indep := morphism_evaluation_at_points
      addition_preserves_covering := fun y hy => addition_preserves_covering morphism_evaluation_at_points hy
      opaque_predicate_preserved_under_addition := fun y E hE => opaque_predicate_preserved_under_addition hE
      pair_additive := fun y hy s s' t t' => pair_additive hn hd hτ morphism_evaluation_at_points hy s s' t t'
      homogeneity_of_valuation_sum := fun y hy ξ s t => homogeneity_of_valuation_sum hn hd hτ morphism_evaluation_at_points hy ξ s t
      pair_eq_zero_iff := fun y hy s t => pair_eq_zero_iff hn hd hτ morphism_evaluation_at_points hy
      pair_independent_of_Z_when_dominated := fun y hy s t h => pair_independent_of_Z_when_dominated hn hd hτ morphism_evaluation_at_points hy h
      derivative_of_valuation_sum := fun y hy s t => derivative_of_valuation_sum hn hd hτ morphism_evaluation_at_points hy s t
      cross_pairing_vanishes := fun y hy s t => cross_pairing_vanishes hn hd hτ morphism_evaluation_at_points hy s t
      top_element_at_depth_one := fun y hy 𝔭 h_intro_var_8 factorial_smul_divided_power => top_element_at_depth_one hn hd hτ morphism_evaluation_at_points hy h_intro_var_8 factorial_smul_divided_power
      tower_valuation_pairing := fun y hy 𝔭 h_intro_var_8 factorial_smul_divided_power s s' t t' => tower_valuation_pairing hn hd morphism_evaluation_at_points hy h_intro_var_8 factorial_smul_divided_power s s' t t'
      valuation_equality_at_fin := fun y hy u l hl hu hdu h2 e s hs => valuation_equality_at_fin hn hd hτ morphism_evaluation_at_points hy hl hu hdu h2 e hs
      nu_invariant_y_independence := fun hs u hu hdu y hy => nu_invariant_y_independence hn hd hτ morphism_evaluation_at_points hs hu hdu hy }

theorem unconditional_x (X : search_witness) : G_property_transference_main_4 X := auxiliary_data_existence.implies_auxiliary_data_existence holds_transference_main_2 X

end bounded_height_framework.G
