module

public import Proofs.weighted_valuation_bounds
public import Proofs.step_function_continuity
public import Proofs.step_function_valuation_bounds
public import Proofs.bridge_join_defect_bounds
public import Proofs.tau_scaled_covering_bound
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
  S.construct_triple_from_structure hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (ultrafilter_growth_data.constant_is_subexponential _)

structure matrix_step_function_data_structure (X : root_system_parameters) (R : ultrafilter_growth_data) (τ : Fin 7 → ℝ≥0) where
  S : exact_normal_structure X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : seminorm_structure R.n → indexed_integer_family_abbrev
  indexed_family_indep : R.indexed_family_independence Z (scaled_tau_function R τ)
  E : ∀ p : ℕ × Nat.Primes, seminorm_structure R.n → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.zmod_equidistribution_main Z E

namespace matrix_step_function_data_structure
variable {X : root_system_parameters} {τ : Fin 7 → ℝ≥0} (d : matrix_step_function_data_structure X R τ)

abbrev T : mirror_pair_structure R := d.S.tomirror_pair_structure
def s : ℝ := √d.T.κ
def scaled_y0 (y : triplet_structure integer_sequences) (s t : partition_block R.n → ℝ≥0) : d.T.X := theorem_combining_ld_tb (construct_base_data_with_constants d.T d.hn) d.Z y s t
def p_in_weight_set (y : triplet_structure integer_sequences) : d.T.X := d.scaled_y0 y (fun β => τ β.b_matrix_equality_from_gamma) 0
def val (x : step_data_transference_main (triplet_structure integer_sequences) R.n) : d.T.target_type_from_choose_construction := (d.T.pair_shift (d.scaled_y0 x.y x.s x.t)).step (x.β * d.s)
def stewart_theorem_identity (z : triplet_structure integer_sequences) : Set d.T.target_type_from_choose_construction := {U | ∃ V, d.T.zmod_char_group_homomorphism V = U ∧ d.T.stewart_theorem_identity (d.p_in_weight_set z) V}
def fintype_index (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.target_type_from_choose_construction) : ℝ :=
    d.T.level_bound u (g * d.s) (d.T.bound_witness U) (d.T.bound_witness U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.iterate_f_bound p.1)

theorem s_is_positive : 0 < d.s :=
  Real.sqrt_pos.2 d.T.kappa_pos_2

include d in
theorem base_case_relation_at_zero : good_sequence_properties R τ 0 :=
  at_zero_holds fun l => (d.hτ l).1

variable {y z : triplet_structure integer_sequences} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : good_sequence_properties R τ y) : d.T.choose_bounded_ideal_data.Top (P₀ R) (d.p_in_weight_set y) :=
  tower_top_at_depth_one_transference_main (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hy inf_u0_has_depth_one.1 inf_u0_has_depth_one.2

theorem vanishes_on_zero (hy : good_sequence_properties R τ y) {s t : partition_block R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.b_matrix_equality_from_gamma = 0) :
    d.scaled_y0 y s t = d.scaled_y0 0 s t :=
  morphism_y_redundant_when_dominated d.hn d.hτ d.indexed_family_indep hy h

theorem additive_in_weights (hy : good_sequence_properties R τ y) (s s' t t' : partition_block R.n → ℝ≥0) :
    d.scaled_y0 y (s + s') (t + t') = d.scaled_y0 y s t ⊞ d.scaled_y0 y s' t' :=
  morphism_additivity d.hn d.hτ d.indexed_family_indep hy s s' t t'

theorem homogeneous_in_weights (hy : good_sequence_properties R τ y) (ξ : ℝ≥0) (s t : partition_block R.n → ℝ≥0) :
    d.scaled_y0 y (ξ • s) (ξ • t) = ξ • d.scaled_y0 y s t :=
  morphism_smul_homogeneity d.hn d.hτ d.indexed_family_indep hy ξ s t

theorem d_T_D_of_eq (hy : good_sequence_properties R τ y) (s t : partition_block R.n → ℝ≥0) :
    d.T.D (d.scaled_y0 y s t) = fin_sum_inclusion (d.scaled_y0 y s t) (d.p_in_weight_set y) :=
  degree_of_morphism (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hy s t

theorem pairing_formula_two_elements (hy : good_sequence_properties R τ y) (s t : partition_block R.n → ℝ≥0) : fin_sum_inclusion (d.scaled_y0 y s 0) (d.scaled_y0 y 0 t) = 0 :=
  cross_pairing_vanishes d.hn d.hτ d.indexed_family_indep hy s t

theorem zero_t (hy : good_sequence_properties R τ y) (t : partition_block R.n → ℝ≥0) :
    d.T.choose_bounded_ideal_data.dense_subfield_structure_def (P₀ R) (d.p_in_weight_set y) (d.scaled_y0 y 0 t) :=
  tower_valuation_pairing (W := construct_base_data_with_constants d.T d.hn) d.hn d.indexed_family_indep hy inf_u0_has_depth_one.1 (inf_u0_has_depth_one.2 ▸ one_pos) _ _ _ _

theorem valuation_preserved_under_scaling (hy : good_sequence_properties R τ y) (s t : partition_block R.n → ℝ≥0) :
    d.T.approximable_by_witness (d.scaled_y0 y s t) fun p => d.T.ζ p (apply_group_element_at_index (lift_zmod_equidistribution_approximation p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.K_operator_matches_zeta (fun α => ⟨_, (addition_preserves_covering d.indexed_family_indep hy).sum_satisfies α⟩) (main_property_preserved_under_iteration d.hat) _

theorem matrix_content {x : step_data_transference_main (triplet_structure integer_sequences) R.n} (hy : good_sequence_properties R τ x.y) (hx : x.transcendence_setup_transcendence_approximation_main) :
    Continuous fun c => entropy_decomposition_determinant.val ((d.T.pair_shift (d.scaled_y0 x.y x.s x.t)).step c) :=
  (d.valuation_preserved_under_scaling hy _ _).val_step_continuous ((morphism_eq_zero_iff d.hn d.hτ d.indexed_family_indep hy).not.2 (not_and_or.2 hx)) <|
    (d.S.normal.and (main_property_preserved_under_iteration d.hat).1).mono fun _ h => h.1 _ _ h.2

theorem val_x_in (x : step_data_transference_main (triplet_structure integer_sequences) R.n) (hy : good_sequence_properties R τ x.y) (hx : x.transcendence_setup_transcendence_approximation_main) :
    d.val x ∈ d.stewart_theorem_identity x.y := by
  have e : d.T.pairing_with_nu (d.scaled_y0 x.y x.s x.t) (d.p_in_weight_set x.y) = d.T.D _ := (d.top hy _).antisymm <|
    (d.d_T_D_of_eq hy _ _).trans_le (d.T.choose_bounded_ideal_data.inner_product_inequality_bound _ _ _ mirror_pair_structure.inf_u0_has_depth_one.1)
  obtain ⟨V, hV, h⟩ := d.T.exists_lift_extension _ (d.matrix_content hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem int_coe_eq_zero (y : triplet_structure ℤ) : d.stewart_theorem_identity (fun l => (y l : integer_sequences)) = d.stewart_theorem_identity 0 :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => d.T.equiv_preserves_relation_witness_weighted_valuation <|
    valuation_equality_depth_one_inf (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep (mirror_pair_structure.scaling _)
      mirror_pair_structure.inf_u0_has_depth_one.1 mirror_pair_structure.inf_u0_has_depth_one.2 y

theorem corner_pair (t : partition_block R.n → ℝ≥0) (U : d.T.target_type_from_choose_construction) 
    (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  let P := fun t => U ≤ (d.T.pair_shift (d.scaled_y0 0 0 t)).step 0
  have hz : P 0 := by
    have h0 : d.scaled_y0 0 0 0 = 0 := (morphism_eq_zero_iff d.hn d.hτ d.indexed_family_indep d.base_case_relation_at_zero).2 ⟨rfl, rfl⟩
    show U ≤ _
    rw [h0, d.T.map_is.integrable_zero_2, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; simp
  have e : t = ∑ β, t β • Pi.single β 1 := by ext; simp [Pi.single_apply]
  show U ≤ (d.T.pair_shift (d.scaled_y0 0 0 t)).step (0 * d.s)
  rw [zero_mul, e]
  refine Finset.sum_induction _ P (fun a b ha hb => ?_) hz fun β _ => ?_
  · have := d.additive_in_weights d.base_case_relation_at_zero 0 0 a b
    rw [add_zero] at this
    show U ≤ _
    rw [this, d.T.map_is.box, ← add_zero (0 : ℝ)]
    exact (le_inf ha hb).trans (step_function_structure_entropy_decomposition_determinant.step_inf_le_binary_sup_step _ _ _ _)
  rcases eq_or_ne (t β) 0 with h0 | h0
  · rwa [h0, zero_smul]
  have := d.homogeneous_in_weights d.base_case_relation_at_zero (t β) 0 (Pi.single β 1)
  rw [smul_zero] at this
  show U ≤ _
  rw [this, d.T.map_is.smul, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h0, zero_div]
  simpa [val] using h β

theorem scaling_sieve_tower_construction (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (V V' : d.T.neighborhood_structure) :
    d.fintype_index u g (d.T.zmod_char_group_homomorphism V) (d.T.zmod_char_group_homomorphism V') = d.T.level_bound u (g * d.s) V V' / d.s := by
  rw [fintype_index, d.T.s_limit_well_defined hu (mul_nonneg hg d.s_is_positive.le) (d.T.map_left_inverse _) (d.T.map_left_inverse _)]

theorem upper_bound_depth_rel (U U' : d.T.target_type_from_choose_construction) (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) :
    d.fintype_index u g U U' ≤ (transcendental_witness.fin u).depth R * g * rel U U' := by
  have h := d.T.s_limit_upper_bound hu (mul_nonneg hg d.s_is_positive.le) (d.T.bound_witness U) (d.T.bound_witness U')
  rw [d.T.map_left_inverse, d.T.map_left_inverse] at h
  rw [fintype_index, div_le_iff₀ d.s_is_positive]
  exact h.trans_eq (by ring)

theorem triangle_inequality_sieve_tower_construction_3 (U U' u_sub : d.T.target_type_from_choose_construction) (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) :
    d.fintype_index u g U u_sub ≤ d.fintype_index u g U U' + d.fintype_index u g U' u_sub := by
  rw [fintype_index, fintype_index, fintype_index, ← add_div]
  exact div_le_div_of_nonneg_right (d.T.s_limit_triangle_inequality hu (mul_nonneg hg d.s_is_positive.le) ..) d.s_is_positive.le

theorem sup_subadditive_sieve_tower_construction (U' : d.T.target_type_from_choose_construction) (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (hz : good_sequence_properties R τ z) :
    ∀ U₁ ∈ d.stewart_theorem_identity z, ∀ U₂ ∈ d.stewart_theorem_identity z,
      d.fintype_index u g (U₁ ⊔ U₂) U' ≤ d.fintype_index u g U₁ U' + d.fintype_index u g U₂ U' := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.map_left_inverse U', ← d.T.ultraproduct_map_preserves_sup, d.scaling_sieve_tower_construction hu hg, d.scaling_sieve_tower_construction hu hg, d.scaling_sieve_tower_construction hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.s_is_positive.le
  simpa [(h.topological_lattice_properties (d.top hz) h').2.2] using h.1.s_limit_sup_bound h'.1 hu (mul_nonneg hg d.s_is_positive.le) _

theorem inf_subadditive_sieve_tower_construction (U' : d.T.target_type_from_choose_construction) (hu : (transcendental_witness.fin u).base_change_data R) (hg : 0 ≤ g) (hz : good_sequence_properties R τ z) :
    ∀ U₁ ∈ d.stewart_theorem_identity z, ∀ U₂ ∈ d.stewart_theorem_identity z,
      d.fintype_index u g U' (U₁ ⊓ U₂) ≤ d.fintype_index u g U' U₁ + d.fintype_index u g U' U₂ := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.map_left_inverse U', ← d.T.ultraproduct_map_preserves_inf, d.scaling_sieve_tower_construction hu hg, d.scaling_sieve_tower_construction hu hg, d.scaling_sieve_tower_construction hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.s_is_positive.le
  simpa [(h.topological_lattice_properties (d.top hz) h').2.2] using h.1.s_limit_inf_bound h'.1 hu (mul_nonneg hg d.s_is_positive.le) _

theorem derivation_image (s : partition_block R.n → ℝ≥0) (β : ℝ) (hu : (transcendental_witness.fin u).base_change_data R) (hd : 0 < (transcendental_witness.fin u).depth R)
    (h2 : 2 * (transcendental_witness.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : good_sequence_properties R τ z) (e : z 6 = ring_hom_agreement_on_vanishing_elements u)
    (hs : ∀ b, s b = if partition_block.b_matrix_equality_from_gamma b = 6 then 1 else 0) :
    d.fintype_index u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (d.T.step_shift_nonpositive_general hu (mul_nonneg hg d.s_is_positive.le)
    (valuation_equality_at_fin (W := construct_base_data_with_constants d.T d.hn) d.hn d.hτ d.indexed_family_indep hz hu hd h2 e hs) (d.T.map_left_inverse _).le
    (by rw [d.T.map_left_inverse, val, sub_mul]; rfl)) d.s_is_positive.le

theorem sum_lower_bound_sieve_tower_construction_3 {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ)
    (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.target_type_from_choose_construction)
    (hu : ∀ f, (transcendental_witness.fin (u f)).base_change_data R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (transcendental_witness.fin (u f)).places_are_coprime R (.fin (u f')))
    (hz : good_sequence_properties R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0)
    (hU : U ∈ d.stewart_theorem_identity z) (hK : K ∈ d.stewart_theorem_identity 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.b_matrix_equality_from_gamma, 0⟩)
    (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.b_matrix_equality_from_gamma, γ⟩ ≤ K) :
    (∑ f, (transcendental_witness.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.fintype_index (u f) (g f) U K := by
  obtain ⟨⟨V, rfl, hV⟩, ⟨V', rfl, hV'⟩⟩ := And.intro hU hK
  have i : ∀ s t, (∀ β, s β ≤ t β ∨ z β.b_matrix_equality_from_gamma = 0) → d.scaled_y0 z s t = d.scaled_y0 0 s t :=
    fun _ _ => d.vanishes_on_zero hz
  have i0 := i 0 (fun β => ω β.b_matrix_equality_from_gamma) fun _ => .inl bot_le
  have := d.T.sum_lower_bound_sieve_tower_construction_3 (c₀ := 0 * d.s) (c₁ := γ * d.s) (g := fun f => g f * d.s)
    (d.top d.base_case_relation_at_zero) ((d.d_T_D_of_eq d.base_case_relation_at_zero _ _).trans ((inner_product_symmetry_measure_minkowski_constructions _ _).trans (d.pairing_formula_two_elements d.base_case_relation_at_zero _ _)))
    (d.pairing_formula_two_elements d.base_case_relation_at_zero _ _).ge (d.zero_t d.base_case_relation_at_zero _) (i0 ▸ d.zero_t hz _)
    ((congrArg (d.p_in_weight_set z ⊞ ·) i0).symm.trans ((d.additive_in_weights hz _ 0 0 _).symm.trans ((i _ _ fun β => by
      simpa using (hω β.b_matrix_equality_from_gamma).imp (·.ge) (·.2)).trans (d.additive_in_weights d.base_case_relation_at_zero _ _ _ _))))
    hV hV' lo hi (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.s_is_positive.le⟩) hd
  rw [Finset.sum_congr rfl fun f _ => d.scaling_sieve_tower_construction (hu f).1 (hu f).2 V V', ← Finset.sum_div,
    le_div_iff₀ d.s_is_positive]
  convert this using 1
  simp only [← mul_assoc, ← Finset.sum_mul]; ring

theorem sigma_over_lambda_tendsto_sieve_tower_construction_3 :
    Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.density_zero_filter_primes (𝓝 d.s) := by
  have := ((d.T.deriv_val_tendsto.comp R.fst_tendsto_ultrafilter_limit_independence_3).sqrt)
  refine this.congr fun p => ?_
  simp [σ, Real.sqrt_div', Real.sqrt_sq (Nat.cast_nonneg _)]

theorem exists_eval_and {x : boolean_formula (step_data_transference_main (triplet_structure integer_sequences) R.n)} (hx : x.holds_free_lattice_evaluation fun a => good_sequence_properties R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main) :
    ∃ V, d.T.zmod_char_group_homomorphism V = x.eval d.val ∧
      d.T.tendsto_residual_condition V fun p =>
        (x.map (step_data_transference_main.map (lift_zmod_equidistribution_approximation p.1 _))).eval (step_construction (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨T, e, hT⟩ := d.val_x_in a hx.1 hx.2
    exact ⟨T, e, (d.valuation_preserved_under_scaling hx.1 a.s a.t).step_well_defined (d.matrix_content hx.1 hx.2).continuousAt hT.1 e
      ((d.sigma_over_lambda_tendsto_sieve_tower_construction_3.const_mul a.β).congr fun _ => (mul_div_assoc ..).symm)⟩
  | sup _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊔ V', by rw [d.T.ultraproduct_map_preserves_sup, e, e']; rfl, h.height_sup_le_bounded_arithmetic_instances_3 h'⟩
  | inf _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊓ V', by rw [d.T.ultraproduct_map_preserves_inf, e, e']; rfl, h.good_map_inter h'⟩

theorem tendsto_lambda_real_valued : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.density_zero_filter_primes atTop :=
  tendsto_natCast_atTop_atTop.comp (d.T.lam_tendsto_atTop_asymptotic_bounds_and_scaling.comp (R.fst_tendsto_ultrafilter_limit_independence_3.mono_right R.hU))

theorem tower_one_lower_bound : Tendsto d.σ R.density_zero_filter_primes atTop :=
  (d.sigma_over_lambda_tendsto_sieve_tower_construction_3.pos_mul_atTop (Real.sqrt_pos.2 d.T.kappa_pos_2) d.tendsto_lambda_real_valued).congr' <|
    (d.tendsto_lambda_real_valued.eventually_gt_atTop 0).mono fun _ h => div_mul_cancel₀ _ h.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.density_zero_filter_primes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have left_kernel_of_one_minus_eps : ∀ᶠ p in R.density_zero_filter_primes, 1 ≤ R.J p.1 :=
    (R.left_kernel_of_one_minus_eps.comp (R.fst_tendsto_ultrafilter_limit_independence_3.mono_right R.hU)).eventually_ge_atTop 1
  filter_upwards [d.tendsto_lambda_real_valued.eventually_ge_atTop (max (|C| * (d.s + 1)) 1), left_kernel_of_one_minus_eps,
    R.second_component_in_ultrafilter_limit_independence.comap _,
    R.fst_tendsto_ultrafilter_limit_independence_3.eventually (d.T.lambda_bounded_by_D.filter_mono R.hU),
    d.sigma_over_lambda_tendsto_sieve_tower_construction_3.eventually (gt_mem_nhds (lt_add_one d.s))] with p h0 left_kernel_of_one_minus_eps hp hl hσ
  have l1 : 1 ≤ (d.T.lam p.1 : ℝ) := le_of_max_le_right h0
  have comp_sigma_zero : 0 ≤ d.σ p := Real.sqrt_nonneg _
  have hs : d.σ p ≤ (d.s + 1) * d.T.lam p.1 := (div_le_iff₀ (by linarith)).1 hσ.le
  calc (C * d.σ p) ^ 3 ≤ (|C| * d.σ p) ^ 3 :=
        (le_abs_self _).trans_eq (by rw [abs_pow, abs_mul, abs_of_nonneg comp_sigma_zero])
    _ ≤ ((d.T.lam p.1 : ℝ) * d.T.lam p.1) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) comp_sigma_zero)
        ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_of_max_le_left h0) (by positivity))) 3
    _ ≤ (d.T.lam p.1 : ℝ) ^ 20 := by
      rw [← pow_two, ← pow_mul]; exact pow_le_pow_right₀ l1 (by norm_num)
    _ ≤ (R.J p.1 ^ (20⁻¹ : ℝ)) ^ 20 := by rw [← one_div]; gcongr
    _ = R.J p.1 := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
    _ ≤ R.J p.1 ^ 10 := le_self_pow₀ left_kernel_of_one_minus_eps (by norm_num)
    _ ≤ _ := (R.shifted_submodule_membership hp left_kernel_of_one_minus_eps).2.1

theorem ex :
    ∀ᶠ p in R.density_zero_filter_primes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
      proper_analytic_action_data fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1,
    R.fst_tendsto_ultrafilter_limit_independence_3.eventually (d.T.deriv_val_tendsto.eventually (lt_mem_nhds d.T.kappa_pos_2)),
    d.tendsto_lambda_real_valued.eventually_gt_atTop 0] with p h e k l
  rw [σ, Real.sq_sqrt ((div_pos_iff_of_pos_right (by positivity)).1 k).le]
  exact ⟨h, e⟩

def lw_from_8 : filtration_structure_module_map_teichmuller_2 X R τ where
  𝔏 := d.T.target_type_from_choose_construction
  val := d.val
  Tight := d.stewart_theorem_identity
  fintype_index := d.fintype_index
  val_inv _ _ _ _ hy h := by simp only [val, d.vanishes_on_zero hy fun β => .inl (h β)]
  corner := d.corner_pair
  val_x_in := d.val_x_in
  tight_sup_closed _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.ultraproduct_map_preserves_sup _ _, (h.topological_lattice_properties (d.top hz) h').1⟩
  inf_closed_tight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.ultraproduct_map_preserves_inf _ _, (h.topological_lattice_properties (d.top hz) h').2.1⟩
  int_coe_eq_zero := d.int_coe_eq_zero
  upper_bound_depth_rel _ _ := d.upper_bound_depth_rel
  triangle_inequality_sieve_tower_construction_3 _ _ := d.triangle_inequality_sieve_tower_construction_3
  sup_subadditive_sieve_tower_construction _ _ _ := d.sup_subadditive_sieve_tower_construction
  inf_subadditive_sieve_tower_construction _ _ _ := d.inf_subadditive_sieve_tower_construction
  con _ _ _ := d.derivation_image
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

theorem nonempty_implies_module_map_teichmuller_3 {X : root_system_parameters} (h : ∀ R : ultrafilter_growth_data, 0 < R.n → Nonempty (exact_normal_structure X R)) :
    filtration_existence_property_module_map_teichmuller X := by
  intro R τ hn hτ
  have hτ' l : 0 < τ l ∧ τ l < 2 := ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := exists_weighted_cover R hτ'
  obtain ⟨E, hE⟩ := R.v_mod_p_reduction one_point_weighted_sum_probabilistic_independence_bounds.1 one_point_weighted_sum_probabilistic_independence_bounds.rel_implies_rel
  exact ⟨(matrix_step_function_data_structure.mk (h R hn).some hn hτ' Z one_point_weighted_sum_probabilistic_independence_bounds E hE).lw_from_8⟩

end entropy_decomposition_determinant.module_map_teichmuller
