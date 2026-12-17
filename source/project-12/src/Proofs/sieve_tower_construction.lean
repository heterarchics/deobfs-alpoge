module

public import Proofs.valuation_pairing_bounds_2
public import Proofs.step_bound_limit_extension
public import Proofs.step_pairing_bound
public import Proofs.lattice_reduction_valuation
public import Proofs.scaled_tau_covering
public import Proofs.exact_normal_sieve_structure
public import Proofs.triple_from_coprime_structure

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions measure_minkowski_constructions.mirror_pair_structure valued_lattice

variable {R : ultrafilter_growth_data}

def construct_base_data_with_constants (S : mirror_pair_structure R) (hn : 0 < R.n) : main_structure_measure_minkowski_constructions R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.construct_triple_from_structure hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (ultrafilter_growth_data.const_ultrafilter_limit_independence _)

structure matrix_step_function_data_structure (X : search_witness) (R : ultrafilter_growth_data) (τ : Fin 7 → ℝ≥0) where
  S : exact_normal_structure X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : solution_structure_valuation_derivation_core R.n → indexed_integer_family_abbrev
  indexed_family_indep : R.indexed_family_independence Z (scaled_tau_function R τ)
  E : ∀ p : ℕ × Nat.Primes, solution_structure_valuation_derivation_core R.n → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.zmod_equidistribution_main Z E

namespace matrix_step_function_data_structure
variable {X : search_witness} {τ : Fin 7 → ℝ≥0} (d : matrix_step_function_data_structure X R τ)

abbrev T : mirror_pair_structure R := d.S.tomirror_pair_structure
def s : ℝ := √d.T.κ
def scaled_base_point (y : main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences) (s t : partition_block R.n → ℝ≥0) : d.T.X := weighted_pair_construction (construct_base_data_with_constants d.T d.hn) d.Z y s t
def base_weighted_sum (y : main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences) : d.T.X := d.scaled_base_point y (fun β => τ β.fst_2) 0
def val (x : step_data_transference_main (main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences) R.n) : d.T.target_type_from_choose_construction := (d.T.pair_shift (d.scaled_base_point x.y x.s x.t)).step (x.β * d.s)
def stewart_theorem_identity (z : main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences) : Set d.T.target_type_from_choose_construction := {U | ∃ V, d.T.mk_word V = U ∧ d.T.stewart_theorem_identity (d.base_weighted_sum z) V}
def scaled_chain_ratio_function (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.target_type_from_choose_construction) : ℝ := d.T.edge_length u (g * d.s) (d.T.preimage_2 U) (d.T.preimage_2 U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.derivation_value_valuation_bound p.1)

theorem s_pos : 0 < d.s := Real.sqrt_pos.2 d.T.kappa_pos_2
include d in
theorem base_condition_sieve_tower_construction : good_sequence_properties R τ 0 := at_zero_holds fun l => (d.hτ l).1

variable {y z : main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : good_sequence_properties R τ y) : d.T.subtype_structure_instance.Top (P₀ R) (d.base_weighted_sum y) :=
  top_element_at_depth_one (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hy inf_u0_properties.1 inf_u0_properties.2

theorem vanishes_on_zero (hy : good_sequence_properties R τ y) {s t : partition_block R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.fst_2 = 0) : d.scaled_base_point y s t = d.scaled_base_point 0 s t :=
  pair_independent_of_Z_when_dominated (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hy h

theorem additive_in_weights (hy : good_sequence_properties R τ y) (s s' t t' : partition_block R.n → ℝ≥0) :
    d.scaled_base_point y (s + s') (t + t') = d.scaled_base_point y s t ⊞ d.scaled_base_point y s' t' :=
  pair_additive (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hy s s' t t'

theorem homogeneous_in_weights (hy : good_sequence_properties R τ y) (ξ : ℝ≥0) (s t : partition_block R.n → ℝ≥0) : d.scaled_base_point y (ξ • s) (ξ • t) = ξ • d.scaled_base_point y s t :=
  homogeneity_of_valuation_sum (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hy ξ s t

theorem d_operator_identity (hy : good_sequence_properties R τ y) (s t : partition_block R.n → ℝ≥0) : d.T.D (d.scaled_base_point y s t) = inner_product_form (d.scaled_base_point y s t) (d.base_weighted_sum y) :=
  derivative_of_valuation_sum (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hy s t

theorem cross_vanishes (hy : good_sequence_properties R τ y) (s t : partition_block R.n → ℝ≥0) : inner_product_form (d.scaled_base_point y s 0) (d.scaled_base_point y 0 t) = 0 :=
  cross_pairing_vanishes (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hy s t

theorem upper_set (hy : good_sequence_properties R τ y) (t : partition_block R.n → ℝ≥0) : d.T.subtype_structure_instance.dense_subspace_structure (P₀ R) (d.base_weighted_sum y) (d.scaled_base_point y 0 t) :=
  tower_valuation_pairing (W := construct_base_data_with_constants d.T d.hn) d.hn d.indexed_family_indep hy inf_u0_properties.1 (inf_u0_properties.2.symm ▸ one_pos) _ _ _ _

theorem zeta_bound (hy : good_sequence_properties R τ y) (s t : partition_block R.n → ℝ≥0) :
    d.T.data_struct (d.scaled_base_point y s t) fun p => d.T.ζ p (step_update (project_x p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.K_satisfies (fun α => ⟨_, (addition_preserves_covering d.indexed_family_indep hy).implies_pointwise α⟩) (opaque_predicate_preserved_under_addition d.hat) _

theorem continuous_val_x {x : step_data_transference_main (main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences) R.n} (hy : good_sequence_properties R τ x.y) (hx : x.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2) :
    Continuous fun c => entropy_decomposition_determinant.val ((d.T.pair_shift (d.scaled_base_point x.y x.s x.t)).step c) := by
  refine (d.zeta_bound hy _ _).continuous_step_function_of_gaussian_process (fun e => ?_) ?_
  · have := (pair_eq_zero_iff (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hy).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (opaque_predicate_preserved_under_addition (y := x.y) d.hat).1] with p hp hu using hp _ _ hu

theorem val_in (x : step_data_transference_main (main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences) R.n) (hy : good_sequence_properties R τ x.y) (hx : x.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2) : d.val x ∈ d.stewart_theorem_identity x.y := by
  have e : d.T.pairing_with_nu (d.scaled_base_point x.y x.s x.t) (d.base_weighted_sum x.y) = d.T.D (d.scaled_base_point x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.d_operator_identity hy _ _).trans_le (d.T.subtype_structure_instance.inner_product_inequality _ _ _ inf_u0_properties.1))
  obtain ⟨V, hV, h⟩ := exists_good_step _ (d.continuous_val_x hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem integer_embedding_trivial (y : main_hypothesis_structure_valuation_geometric_conditions_2 ℤ) : d.stewart_theorem_identity (fun l => (y l : integer_sequences)) = d.stewart_theorem_identity 0 := by
  have e : d.T.subtype_structure_instance.ν (P₀ R) (d.base_weighted_sum fun l => (y l : integer_sequences)) = d.T.subtype_structure_instance.ν (P₀ R) (d.base_weighted_sum 0) :=
    nu_independent_of_y_at_depth_one (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep d.T.loc_scale inf_u0_properties.1 inf_u0_properties.2 y
  simp only [stewart_theorem_identity, relation_depends_only_on_valuation e]

theorem corner_pair (t : partition_block R.n → ℝ≥0) (U : d.T.target_type_from_choose_construction) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.scaled_base_point 0 0 0 = 0 := (pair_eq_zero_iff (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep d.base_condition_sieve_tower_construction).2 ⟨rfl, rfl⟩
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

theorem sup_subadditivity_sieve_tower_construction (U' : d.T.target_type_from_choose_construction) (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) (hz : good_sequence_properties R τ z) :
    ∀ U₁ ∈ d.stewart_theorem_identity z, ∀ U₂ ∈ d.stewart_theorem_identity z, d.scaled_chain_ratio_function u g (U₁ ⊔ U₂) U' ≤ d.scaled_chain_ratio_function u g U₁ U' + d.scaled_chain_ratio_function u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.lattice_hom_data.surj U'
  have := h₁.1.distance_sup_bound h₂.1 hu (mul_nonneg hg d.s_pos.le) V'
  rw [(h₁.valuation_sup_inf_intersection (d.top hz) h₂).2.2, add_zero] at this
  rw [← lattice_hom_map_sup, d.scaling_identity_sieve_tower_construction hu hg, d.scaling_identity_sieve_tower_construction hu hg, d.scaling_identity_sieve_tower_construction hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.s_pos.le

theorem inf_subadditivity (U' : d.T.target_type_from_choose_construction) (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hg : 0 ≤ g) (hz : good_sequence_properties R τ z) :
    ∀ U₁ ∈ d.stewart_theorem_identity z, ∀ U₂ ∈ d.stewart_theorem_identity z, d.scaled_chain_ratio_function u g U' (U₁ ⊓ U₂) ≤ d.scaled_chain_ratio_function u g U' U₁ + d.scaled_chain_ratio_function u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.lattice_hom_data.surj U'
  have := h₁.1.distance_inf_bound h₂.1 hu (mul_nonneg hg d.s_pos.le) V'
  rw [(h₁.valuation_sup_inf_intersection (d.top hz) h₂).2.2, add_zero] at this
  rw [← lattice_hom_map_inf, d.scaling_identity_sieve_tower_construction hu hg, d.scaling_identity_sieve_tower_construction hu hg, d.scaling_identity_sieve_tower_construction hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.s_pos.le

theorem congruence_bound (s : partition_block R.n → ℝ≥0) (β : ℝ) (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < (place_type_measure_minkowski_constructions.fin u).depth R)
    (h2 : 2 * (place_type_measure_minkowski_constructions.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : good_sequence_properties R τ z) (e : z 6 = subfield_x u)
    (hs : ∀ b, s b = if partition_block.fst_2 b = 6 then 1 else 0) : d.scaled_chain_ratio_function u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (step_pairing_nonpositive (x := d.scaled_base_point z s 0) (x' := d.scaled_base_point 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.s_pos.le) (valuation_equality_at_fin (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hz hu hd h2 e hs)
    (d.T.lattice_hom_section _).le ?_) d.s_pos.le
  rw [lattice_hom_section, ← sub_mul]
  rfl

theorem valuation_pairing_sum_bound {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.target_type_from_choose_construction)
    (hu : ∀ f, (place_type_measure_minkowski_constructions.fin (u f)).valid_encoding_structure_conditional_midpoint_protocol R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (place_type_measure_minkowski_constructions.fin (u f)).places_are_coprime R (.fin (u f')))
    (hz : good_sequence_properties R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.stewart_theorem_identity z) (hK : K ∈ d.stewart_theorem_identity 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.fst_2, 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.fst_2, γ⟩ ≤ K) :
    (∑ f, (place_type_measure_minkowski_constructions.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.scaled_chain_ratio_function (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.scaled_base_point z 0 (fun β => ω β.fst_2) = d.scaled_base_point 0 0 fun β => ω β.fst_2 := d.vanishes_on_zero hz fun _ => .inl zero_le
  have e : (d.base_weighted_sum z ⊞ d.scaled_base_point 0 0 (fun β => ω β.fst_2) : d.T.X) = d.base_weighted_sum 0 ⊞ d.scaled_base_point 0 0 fun β => ω β.fst_2 := by
    rw [base_weighted_sum, base_weighted_sum, ← d.additive_in_weights d.base_condition_sieve_tower_construction, ← inv, ← d.additive_in_weights hz]
    exact d.vanishes_on_zero hz fun β => (hω β.fst_2).imp (fun h => by simp [h]) And.right
  have hi₀ := d.cross_vanishes d.base_condition_sieve_tower_construction (fun β => τ β.fst_2) fun β => ω β.fst_2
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

theorem exists_eval_eq_of_tight {x : boolean_formula (step_data_transference_main (main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences) R.n)} (hx : x.holds_free_lattice_evaluation fun a => good_sequence_properties R τ a.y ∧ a.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2) :
    ∃ V, d.T.mk_word V = x.eval d.val ∧
      d.T.structure_T_V_tendsto_convergence V fun p => (x.map (step_data_transference_main.map (project_x p.1 _))).eval (step_construction (d.T.ζ p) (d.E p) (d.σ p)) := by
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

theorem ex : ∀ᶠ p in R.density_zero_filter_primes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧ uniform_random_variable fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.sigma_tendsto_at_top.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def mapped_generator : filtration_structure_module_map_teichmuller_2 X R τ where
  𝔏 := d.T.target_type_from_choose_construction
  val := d.val
  Tight := d.stewart_theorem_identity
  scaled_chain_ratio_function := d.scaled_chain_ratio_function
  val_inv _ _ _ _ hy h := by simp only [val, d.vanishes_on_zero hy fun β => .inl (h β)]
  corner := d.corner_pair
  val_in := d.val_in
  tight_sup_closed _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.lattice_hom_map_sup _ _, (h.valuation_sup_inf_intersection (d.top hz) h').1⟩
  inf_closed_tight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.lattice_hom_map_inf _ _, (h.valuation_sup_inf_intersection (d.top hz) h').2.1⟩
  integer_embedding_trivial := d.integer_embedding_trivial
  upper_bound_sieve_tower_construction _ _ := d.upper_bound_sieve_tower_construction
  triangle_inequality_sieve_tower_construction_2 _ _ := d.triangle_inequality_sieve_tower_construction_2
  sup_subadditivity_sieve_tower_construction _ _ _ := d.sup_subadditivity_sieve_tower_construction
  inf_subadditivity _ _ _ := d.inf_subadditivity
  con _ _ _ := d.congruence_bound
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

theorem nonempty_implies_module_map_teichmuller_2 {X : search_witness} (h : ∀ R : ultrafilter_growth_data, 0 < R.n → Nonempty (exact_normal_structure X R)) : filtration_existence_property_module_map_teichmuller X := by
  intro R τ hn hτ
  obtain ⟨S⟩ := h R hn
  have hτ' : ∀ l, 0 < τ l ∧ τ l < 2 := fun l => ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, morphism_evaluation_at_points⟩ := exists_weighted_cover R hτ'
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.existence_of_exchange_pair morphism_evaluation_at_points.1 morphism_evaluation_at_points.independence_implies
  exact ⟨matrix_step_function_data_structure.mapped_generator ⟨S, hn, hτ', Z, morphism_evaluation_at_points, E, hE⟩⟩

end entropy_decomposition_determinant.module_map_teichmuller
