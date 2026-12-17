import Proofs.witt_vector_valuation_approx

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.derivation_valuation_approximation
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module valuation_approximation_integral_closure
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} [H : valuation_system_axioms W] {f x y z : L} {U U' : ValuationSubring L} {b b' : tower_solution L W} {V : lifted_valuation L W}
  {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q)

def derivation_full_space_bound (d : Derivation K L L) (x : L) (V : lifted_valuation L W) (δ : Derivation (ResidueField W) V.residue_field_of_lift V.residue_field_of_lift) : Prop :=
  δ ≠ 0 ∧ ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.subgroup_map (d y / d x) = δ (V.subgroup_map y)

theorem existence_of_compatible_residue_derivation {d : Derivation K L L} (hd : d ≠ 0) (h : row_op_closed_property K V.V x) :
    ∃ δ, δ (V.subgroup_map x) = 1 ∧ derivation_full_space_bound d x V δ := by
  obtain ⟨δ, h1, h2⟩ := (H.h.derive K L W H.rat d hd V x h).2.2
  exact ⟨δ, h1, fun e => by simp [e] at h1, h2⟩

theorem only (hb : b.1 ∈ relevant_valuations_set W f) (n : b ∉ ν.N) (hb' : b'.1 ∈ relevant_valuations_set W f) (e : b'.center_subring f = b.center_subring f) : b' = b :=
  by_contra fun c => n (valuation_pair_separation ν hb hb' e.symm (Ne.symm c)).1

theorem polynomial_degree_bound_and_eval_in_ring (hf : Transcendental K f) {P : place_type_measure_minkowski_constructions K L} (e : center_subring W f (core_K_indexed W P) = center_subring W f U) (h : x ∈ center_subring W f U) :
    P.1 x ≤ 1 ∧ P.ev x ∈ W := mem_iff_val_le_one_and_residue_in_W.1 (subset_U hf (valuation_le_one_implies_le_w W P) (e ▸ h))

theorem remainder_in_ball_with_small_degree (hf : Transcendental K f) (hr : f ∈ b.ring) {P : place_type_measure_minkowski_constructions K L} (e : center_subring W f (core_K_indexed W P) = b.center_subring f)
    (h : x ∈ b.center_subring f) : x - algebraMap K L (P.ev x) ∈ b.center_subring f ∧ P.1 (x - algebraMap K L (P.ev x)) < 1 ∧
      b.ring.valuation (x - algebraMap K L (P.ev x)) < 1 := by
  obtain ⟨h1, h2⟩ := polynomial_degree_bound_and_eval_in_ring hf e h
  have m := sub_mem h (integral_closure_le_valuation_approximation_integral_closure hf (valuation_subring_from_ball b) hr (algebra_map_mem_adjoin_phi h2))
  exact ⟨m, P.valuation_sub_algebra_map_lt_one h1, valuation_transfer_valuation_approximation_integral_closure hf (valuation_le_one_implies_le_w W P) (valuation_subring_from_ball b) e (e ▸ m) (valuation_lt_one_implies_lt_one (P.valuation_sub_algebra_map_lt_one h1))⟩

theorem quotient_in_ball (hb : b.1 ∈ relevant_valuations_set W f) (n : b ∉ ν.N) {P : place_type_measure_minkowski_constructions K L} (e : center_subring W f (core_K_indexed W P) = b.center_subring f) {u : L}
    (hu : u ∈ b.center_subring f) (o : b.2.to_fin_conversion (b.1.subgroup_map u) = 1) (l : P.1 u < 1) (hx : x ∈ b.center_subring f) (l' : P.1 x < 1) :
    x / u ∈ b.center_subring f := by
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := ((H.h.surjective_cover K L W H.rat f m Q ν).2 b hb n P e).2 u hu o l
  refine H.h.locality K L W H.rat f ν.tr b.ring (valuation_subring_from_ball b) (not_transcendental_in_ball b f) _ (fun b' h1 h2 => ?_) fun P' h => ?_
  · obtain rfl := only ν hb n h1 h2
    rw [← instance_size_le_iff, map_div₀, b'.1.valuation_eq_one_iff_unit_map_nonzero.1 (unit_valuation_properties_valuation_approximation_integral_closure o).1, div_one, instance_size_le_iff]
    exact (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation.1 (subset_U ν.tr (valuation_subring_from_ball b') hx)).1
  · rcases (polynomial_degree_bound_and_eval_in_ring ν.tr h hu).1.eq_or_lt with i | i
    · rw [map_div₀, i, div_one]; exact (polynomial_degree_bound_and_eval_in_ring ν.tr h hx).1
    · obtain rfl := degree_formula_local_embedding_approximation P' h i
      exact quotient_valuation_le_one ceiling_quotient_formula l'

variable {a : W} {G h p : K[X][Y]} (c : extended_kernel_data_structure f z b a G h) {d : Derivation K L L}
include c ν

theorem generated_subring_valuation_le_one (y : L) (hy : y ∈ gen W.toSubring {f, z}) : b.ring.valuation y ≤ 1 :=
  instance_size_le_iff.2 (subset_U ν.tr (valuation_subring_from_ball b) (integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) c.step_update (adjoin_subset_of_integral_closure c.mem hy)))

theorem clear (hx : x ∈ b.center_subring f) :
    ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧ s * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2, h3⟩ := (mem_iff_exists_s ν.tr (valuation_subring_from_ball b) c.step_update).1 hx
  exact ⟨_, c.denom s h1, by rw [map_mul, c.hunit, h2, one_mul], mul_assoc _ s x ▸ c.denom _ h3⟩

theorem valuation_of_aeval_G_eq_one (n : b ∉ ν.N) : b.ring.valuation (aevalAeval f z (derivative_monomial_map G)) = 1 := by
  obtain ⟨P, e⟩ := (H.h.efficient_chart_covering K L W H.rat f ν.tr b.ring (valuation_subring_from_ball b) (not_transcendental_in_ball b f)).2.1
  have l := integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) c.step_update
  obtain ⟨f1, f2, parametric_hypotheses_imply_cardinality_bound⟩ := remainder_in_ball_with_small_degree ν.tr c.step_update e (l mem_adic_subring)
  obtain ⟨derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := remainder_in_ball_with_small_degree ν.tr c.step_update e (l c.mem)
  have m := (polynomial_degree_bound_and_eval_in_ring ν.tr e (l c.mem)).2
  have o : b.2.to_fin_conversion (b.1.subgroup_map (z - algebraMap K L (P.ev z))) = 1 := by
    rw [approximation_uniqueness_valuation_approximation_integral_closure (a := ⟨_, m⟩) (a' := 0) (integral_closure_mem_V ν.tr c.on c.mem) (valuation_lt_one_iff_mem_and_residue_lt_one.1 power_p_minus_one_in_closure).2
      (by simpa using (unit_valuation_properties_valuation_approximation_integral_closure c.one).2.2)]
    simpa using c.one
  have z0 : z - algebraMap K L (P.ev z) ≠ 0 := fun i => (unit_valuation_properties_valuation_approximation_integral_closure o).1 (i ▸ b.1.extend_valuation_zero)
  obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := clear ν c (quotient_in_ball ν c.on n e derivation_pair_in_closure o total_scale f1 f2)
  exact valuation_aeval_vG_equals_one c.eqn _ (generated_subring_valuation_le_one ν c) s1 main_theorem_chain_2_main_implication_chains (polynomial_degree_bound_and_eval_in_ring ν.tr e (l mem_adic_subring)).2 m s2 parametric_hypotheses_imply_cardinality_bound power_p_minus_one_in_closure (by field_simp)

theorem aeval_in_valuation_ideal (hV : V ∈ relevant_valuations_set W f) (hp : p ∈ subring_polynomial_lift W.toSubring) : aevalAeval f z p ∈ V.V :=
  integral_closure_mem_V ν.tr hV (adjoin_subset_of_integral_closure c.mem (val_poly_in_subring hp))

theorem derivation_aeval_formula_derivation_valuation_approximation (hV : V ∈ relevant_valuations_set W f) {δ} (D : derivation_full_space_bound d x V δ) (hp : p ∈ subring_polynomial_lift W.toSubring) :
    δ (V.subgroup_map (aevalAeval f z p)) = V.subgroup_map (aevalAeval f z (derivative_monomial_map p)) * δ (V.subgroup_map f) +
      V.subgroup_map (aevalAeval f z (derivative p)) * δ (V.subgroup_map z) := by
  obtain ⟨f1, f2⟩ := D.2 f hV.1
  obtain ⟨derivation_pair_in_closure, total_scale⟩ := D.2 z (integral_closure_mem_V ν.tr hV c.mem)
  have m1 := aeval_in_valuation_ideal ν c hV (partial_derivative_preserves_lifted_subring hp)
  have double_poly_map := aeval_in_valuation_ideal ν c hV (derivative_preserves_lifted_subring hp)
  rw [← (D.2 _ (aeval_in_valuation_ideal ν c hV hp)).2, ← f2, ← total_scale, ← V.cast_zmod_mul m1 f1, ← V.cast_zmod_mul double_poly_map derivation_pair_in_closure,
    ← V.cast_zmod_add (mul_mem m1 f1) (mul_mem double_poly_map derivation_pair_in_closure), chain_property, add_div, mul_div_assoc, mul_div_assoc]

theorem derivation_aeval_G_relation (hV : V ∈ relevant_valuations_set W f) {δ} (D : derivation_full_space_bound d x V δ) : V.subgroup_map (aevalAeval f z (derivative_monomial_map G)) * δ (V.subgroup_map f) +
    V.subgroup_map (aevalAeval f z (derivative G)) * δ (V.subgroup_map z) = 0 := by
  rw [← derivation_aeval_formula_derivation_valuation_approximation ν c hV D c.eqn.mem, punctured_nhdb_image_power c.eqn, V.extend_valuation_zero, map_zero]

variable (f z b) in
omit c ν in
def residue_field_eval (p : K[X][Y]) : ResidueField W := b.2.ev (b.1.subgroup_map (aevalAeval f z p))

theorem residue_eval_zero_iff_valuation_lt_one (hp : p ∈ subring_polynomial_lift W.toSubring) : residue_field_eval f z b p = 0 ↔ b.ring.valuation (aevalAeval f z p) < 1 := by
  rw [residue_field_eval, b.2.residue_map_eq_zero_iff (valuation_bound_on_subring_element ν.tr c.step_update (adjoin_subset_of_integral_closure c.mem (val_poly_in_subring hp))), valuation_lt_one_iff_mem_and_residue_lt_one, and_iff_right (aeval_in_valuation_ideal ν c c.on hp)]

theorem value_group_element_nonzero (hp : p ∈ subring_polynomial_lift W.toSubring) : residue_field_eval f z b p ≠ 0 ↔ b.ring.valuation (aevalAeval f z p) = 1 := by
  rw [Ne, residue_eval_zero_iff_valuation_lt_one ν c hp, not_lt, (generated_subring_valuation_le_one ν c _ (val_poly_in_subring hp)).ge_iff_eq]

theorem ratio_mod_p (hd : d ≠ 0) (hb : b'.1 ∈ relevant_valuations_set W f) (e : b.center_subring f = b'.center_subring f)
    (o : b'.2.to_fin_conversion (b'.1.subgroup_map (f - algebraMap K L a)) = 1) : ∃ σ, (b'.2.to_fin_conversion (b'.1.subgroup_map z) = 1 ↔ σ ≠ 0) ∧
    residue_field_eval f z b (derivative_monomial_map G) + residue_field_eval f z b (derivative G) * σ = 0 ∧ (residue_field_eval f z b (derivative G) = 0 →
      residue_field_eval f z b (derivative_monomial_map (derivative_monomial_map G)) + residue_field_eval f z b (derivative_monomial_map (derivative G)) * σ +
        σ * (residue_field_eval f z b (derivative_monomial_map (derivative G)) + residue_field_eval f z b (derivative (derivative G)) * σ) = 0 ∧
      (residue_field_eval f z b (derivative_monomial_map (derivative G)) + residue_field_eval f z b (derivative (derivative G)) * σ ≠ 0 →
        b'.2.to_fin_conversion (b'.1.subgroup_map (aevalAeval f z (derivative G))) = 1)) := by
  obtain ⟨δ, d1, D⟩ := existence_of_compatible_residue_derivation hd hb
  have r := membership_preserved_under_equal_residue_field ν.tr (valuation_subring_from_ball b) (valuation_subring_from_ball b') e c.step_update
  have u : b'.2.1 (δ b'.2.u) = 1 := by
    rw [← (derivation_of_unit_nonzero_val D.1 _ o).2, valuation_sub_algebra_map_valuation_approximation_integral_closure hb.1, map_sub, d1]; simp
  have le {y} (hy : b'.2.1 y ≤ 1) : b'.2.1 (δ y) ≤ 1 := (derivation_val_bound_by_generator δ _ hy).trans u.le
  have one {y} (hy : b'.2.1 y < 1) : b'.2.to_fin_conversion y = 1 ↔ b'.2.ev (δ y) ≠ 0 := by
    rw [height_one_valuation_one D.1 _ hy, u, Ne, b'.2.residue_map_eq_zero_iff (le hy.le), not_lt, (le hy.le).ge_iff_eq]
  have reg {p} (hp : p ∈ subring_polynomial_lift W.toSubring) := valuation_bound_on_subring_element ν.tr r (adjoin_subset_of_integral_closure c.mem (val_poly_in_subring hp))
  have h_ev_submodule_transfer {p} (hp : p ∈ subring_polynomial_lift W.toSubring) : b'.2.ev (b'.1.subgroup_map (aevalAeval f z p)) = residue_field_eval f z b p :=
    (evaluation_agrees_under_equal_residue_field ν.tr c.step_update e (c.ideal_elements_in_valuation_ring ν.tr hp)).symm
  have derivation_pair_in_closure := le (valuation_bound_on_subring_element ν.tr r c.mem)
  have mul {x y} (hx : b'.2.1 x ≤ 1) (hy : b'.2.1 y ≤ 1) : b'.2.1 (x * y) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hx hy
  have ch {p} (hp : p ∈ subring_polynomial_lift W.toSubring) : b'.2.ev (δ (b'.1.subgroup_map (aevalAeval f z p))) =
      residue_field_eval f z b (derivative_monomial_map p) + residue_field_eval f z b (derivative p) * b'.2.ev (δ (b'.1.subgroup_map z)) := by
    rw [derivation_aeval_formula_derivation_valuation_approximation ν c hb D hp, d1, mul_one, b'.2.ev_add_tree_pullback_submodule (reg (partial_derivative_preserves_lifted_subring hp)) (mul (reg (derivative_preserves_lifted_subring hp)) derivation_pair_in_closure),
      b'.2.val_X_multiplicative (reg (derivative_preserves_lifted_subring hp)) derivation_pair_in_closure, h_ev_submodule_transfer (partial_derivative_preserves_lifted_subring hp), h_ev_submodule_transfer (derivative_preserves_lifted_subring hp)]
  have e0 : b'.2.ev 0 = 0 := b'.2.valuation_residue_unique (by simp)
  have variable_inl := partial_derivative_preserves_lifted_subring c.eqn.mem
  have variable_inl_shifted := derivative_preserves_lifted_subring c.eqn.mem
  refine ⟨b'.2.ev (δ (b'.1.subgroup_map z)), one (valuation_lt_one_iff_mem_and_residue_lt_one.1 (valuation_transfer_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) (valuation_subring_from_ball b') e
    (integral_closure_le_valuation_approximation_integral_closure ν.tr (valuation_subring_from_ball b) c.step_update c.mem) c.flat_data_z_valuation_lt_one)).2, ?_, fun residual_vector => ⟨?_, fun n => ?_⟩⟩
  · rw [← ch c.eqn.mem, punctured_nhdb_image_power c.eqn, b'.1.extend_valuation_zero, map_zero, e0]
  · have := congrArg (fun y => b'.2.ev (δ y)) (derivation_aeval_G_relation ν c hb D)
    simp only [d1, mul_one, map_add, δ.leibniz, smul_eq_mul, map_zero, e0] at this
    rwa [b'.2.ev_add_tree_pullback_submodule (le (reg variable_inl)) (b'.2.1.map_add_le (mul (reg variable_inl_shifted) (le derivation_pair_in_closure)) (mul derivation_pair_in_closure (le (reg variable_inl_shifted)))),
      b'.2.ev_add_tree_pullback_submodule (mul (reg variable_inl_shifted) (le derivation_pair_in_closure)) (mul derivation_pair_in_closure (le (reg variable_inl_shifted))), b'.2.val_X_multiplicative (reg variable_inl_shifted) (le derivation_pair_in_closure),
      b'.2.val_X_multiplicative derivation_pair_in_closure (le (reg variable_inl_shifted)), h_ev_submodule_transfer variable_inl_shifted, residual_vector, zero_mul, zero_add, ch variable_inl, ch variable_inl_shifted, partial_derivative_commutes_with_derivative] at this
  · rwa [one ((b'.2.residue_map_eq_zero_iff (reg variable_inl_shifted)).1 ((h_ev_submodule_transfer variable_inl_shifted).trans residual_vector)), ch variable_inl_shifted]

theorem valuation_of_derivative_G_eq_one (hd : d ≠ 0) (n : b ∉ ν.N) (o : b.2.to_fin_conversion (b.1.subgroup_map (f - algebraMap K L a)) = 1) :
    b.ring.valuation (aevalAeval f z (derivative G)) = 1 := by
  obtain ⟨σ, -, k, -⟩ := ratio_mod_p ν c hd c.on rfl o
  exact (value_group_element_nonzero ν c (derivative_preserves_lifted_subring c.eqn.mem)).1 fun e => (value_group_element_nonzero ν c (partial_derivative_preserves_lifted_subring c.eqn.mem)).2 (valuation_of_aeval_G_eq_one ν c n) (by
    simpa [e] using k)

theorem second_derivative_nonzero_in_residue (o : b.2.to_fin_conversion (b.1.subgroup_map (f - algebraMap K L a)) = 1) (residual_vector : residue_field_eval f z b (derivative G) = 0) :
    residue_field_eval f z b (derivative (derivative G)) ≠ 0 := by
  have m := sub_mem c.mem (one_mem _)
  obtain ⟨u, hu, μ, hμ, r, hr, e⟩ := away_eval_at_Xk ν a (mul_mem (mul_mem m c.mem) c.mem) fun b' ceiling_quotient_formula degree_formula_local_embedding_approximation => by
    have k := div_by_val_lt_mem_V degree_formula_local_embedding_approximation
    have derivation_pair_in_closure := valuation_bound_on_subring_element ν.tr k c.mem
    have total_scale := valuation_bound_on_subring_element ν.tr k m
    rw [b'.1.cast_zmod_mul (integral_closure_mem_V ν.tr ceiling_quotient_formula (mul_mem m c.mem)) (integral_closure_mem_V ν.tr ceiling_quotient_formula c.mem),
      b'.1.cast_zmod_mul (integral_closure_mem_V ν.tr ceiling_quotient_formula m) (integral_closure_mem_V ν.tr ceiling_quotient_formula c.mem), map_mul, map_mul]
    by_cases i : b.center_subring f = b'.center_subring f
    · rcases eq_or_ne b' b with rfl | ne
      · rw [(unit_valuation_properties_valuation_approximation_integral_closure o).2.1, ← (unit_valuation_properties_valuation_approximation_integral_closure c.one).2.1]
        exact mul_lt_of_lt_one_left (by simpa [zero_lt_iff] using (unit_valuation_properties_valuation_approximation_integral_closure c.one).1)
          ((mul_le_of_le_one_left' total_scale).trans_lt (unit_valuation_properties_valuation_approximation_integral_closure c.one).2.2)
      · exact (mul_le_of_le_one_left' (mul_le_one' total_scale derivation_pair_in_closure)).trans_lt (c.two b' ceiling_quotient_formula ne i).1
    · rw [c.unit' ceiling_quotient_formula degree_formula_local_embedding_approximation i, mul_one, mul_one, b'.1.red_sub (integral_closure_mem_V ν.tr ceiling_quotient_formula c.mem) (one_mem _), b'.1.red_one_eq_one]
      exact c.unit b' ceiling_quotient_formula degree_formula_local_embedding_approximation i
  have two : b.ring.valuation 2 = 1 := valuation_eq_one_iff_mem_and_residue_eq_one.2 ⟨ofNat_mem _ 2, by
    rw [← one_add_one_eq_two, b.1.cast_zmod_add (one_mem _) (one_mem _), b.1.red_one_eq_one, one_add_one_eq_two,
      ← map_ofNat (algebraMap (ResidueField W) _)]
    exact b.2.2.2 _ two_ne_zero⟩
  refine (value_group_element_nonzero ν c (derivative_preserves_lifted_subring (derivative_preserves_lifted_subring c.eqn.mem))).2 (valuation_second_derivative_G_equals_one c.eqn _ (generated_subring_valuation_le_one ν c) (c.denom _ m) (c.denom _ hu)
    (c.denom _ hr) a.2 μ.2 ?_ c.lt c.flat_data_z_valuation_lt_one ((valuation_algebraMap_lt_one_iff (valuation_subring_from_ball b)).2 hμ) (by linear_combination aevalAeval f z h * e)
    ((residue_eval_zero_iff_valuation_lt_one ν c (derivative_preserves_lifted_subring c.eqn.mem)).1 residual_vector))
  rw [map_mul, map_mul, two, c.hunit, Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ c.flat_data_z_valuation_lt_one, mul_one, mul_one]

theorem pair_index_to_nat (hd : d ≠ 0) (n : b ∈ ν.N) : b.ring.valuation (aevalAeval f z (h_and_x4_coprime G)) = 1 ∧ ∀ b' : tower_solution L W,
    b'.1 ∈ relevant_valuations_set W f → b.center_subring f = b'.center_subring f → b'.2.to_fin_conversion (b'.1.subgroup_map (aevalAeval f z (derivative G))) = 1 ∧
      b'.2.to_fin_conversion (b'.1.subgroup_map (f - algebraMap K L a)) = 1 ∧ b' ∈ ν.N := by
  obtain ⟨b₂, n₂, ne, e⟩ := ν.pair b n
  obtain ⟨l, o₂, o⟩ := c.two b₂ (ν.on _ n₂) ne e.symm
  obtain ⟨σ, s0, s1, s2⟩ := ratio_mod_p ν c hd c.on rfl o
  obtain ⟨τ, t0, t1, t2⟩ := ratio_mod_p ν c hd (ν.on _ n₂) e.symm o₂
  replace s0 := s0.1 c.one
  obtain rfl : τ = 0 := by_contra fun i => l.ne ((unit_valuation_properties_valuation_approximation_integral_closure (t0.2 i)).2.1.trans (unit_valuation_properties_valuation_approximation_integral_closure o₂).2.1.symm)
  have residual_vector : residue_field_eval f z b (derivative G) = 0 := mul_right_cancel₀ s0 (by linear_combination s1 - t1)
  obtain ⟨s2, main_theorem_chain_2_main_implication_chains⟩ := s2 residual_vector
  obtain ⟨t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := t2 residual_vector
  have indexed_scalar_family := second_derivative_nonzero_in_residue ν c o residual_vector
  have par_or_unit : residue_field_eval f z b (derivative_monomial_map (derivative_monomial_map G)) = 0 := by simpa using t2
  have k : residue_field_eval f z b (derivative_monomial_map (derivative G)) + residue_field_eval f z b (derivative (derivative G)) * σ = -residue_field_eval f z b (derivative_monomial_map (derivative G)) :=
    mul_right_cancel₀ s0 (by linear_combination s2 - par_or_unit)
  have image_of_X_in_quotient : residue_field_eval f z b (derivative_monomial_map (derivative G)) ≠ 0 := fun i => mul_ne_zero indexed_scalar_family s0 (by simpa [i] using k)
  refine ⟨?_, fun b' h1 h2 => ?_⟩
  · have u := (value_group_element_nonzero ν c (partial_derivative_preserves_lifted_subring (derivative_preserves_lifted_subring c.eqn.mem))).1 image_of_X_in_quotient
    have := small _ (generated_subring_valuation_le_one ν c) ((residue_eval_zero_iff_valuation_lt_one ν c (partial_derivative_preserves_lifted_subring (partial_derivative_preserves_lifted_subring c.eqn.mem))).1 par_or_unit) (derivative_preserves_lifted_subring (derivative_preserves_lifted_subring c.eqn.mem))
    rw [h_and_x4_coprime, map_sub, map_mul, map_pow, Valuation.map_sub_eq_of_lt_right _ (by rwa [map_pow, u, one_pow]), map_pow, u,
      one_pow]
  · rcases (valuation_pair_separation ν c.on (ν.on _ n₂) e.symm ne.symm).2 b' h1 h2 with rfl | rfl
    · exact ⟨main_theorem_chain_2_main_implication_chains (k ▸ neg_ne_zero.2 image_of_X_in_quotient), o, n⟩
    · exact ⟨bound_on_bind_one_pow_lie_lattice_entry_bounds (by simpa using image_of_X_in_quotient), o₂, n₂⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.derivation_valuation_approximation
