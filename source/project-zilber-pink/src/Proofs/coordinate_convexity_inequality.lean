module
public import Proofs.field_isometry_surjection
public import Proofs.bilinear_pairing_vojta
public import Proofs.quotient_seminorm_projection
public import Proofs.witt_vector_rat_approx
import Proofs.convex_finsum_properties
public import Proofs.weak_dependence_telescoping
public import Proofs.midpoint_variance_bounds
public import Proofs.convex_sum_rearrangement
public import Proofs.finset_sum_pair_ops
public import Proofs.independence_factorization
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.independent_rename_partition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Cone
variable {h : masking_structure L}

theorem zero_in_measurable_set {Γ : Type} (Z : saturation_set → Γ) : convex_cone_with_addition {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring Z y}  where
  zero := ⟨convex_finset_sum_and_digit_independence.zero_is_in_cone, (fixed_set_of_cocycle_nonempty_closed Z).1.zero⟩
  smul a x hx := ⟨h.norm_add_nonneg_smul.2.2 a x hx.1, (fixed_set_of_cocycle_nonempty_closed Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨h.norm_add_nonneg_smul.2.1 x y hx.1 hy.1, (fixed_set_of_cocycle_nonempty_closed Z).1.box x hx.2 y hy.2⟩

theorem scaled_tower_in_set {Γ Δ : Type} {T : saturation_set → Γ} {Z : saturation_set → Δ} (hT : Loc T) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z T) (c : ℝ≥0) :
    c • gamma_condition h.W Z ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring T y} :=
  (zero_in_measurable_set (h := h) T).smul c _ ⟨loc_implies_of_construction (hT.pair_relation_base one_point_weighted_sum_probabilistic_independence_bounds), (W_Z_satisfies_predicate (hT.pair_relation_base one_point_weighted_sum_probabilistic_independence_bounds)).mono one_point_weighted_sum_probabilistic_independence_bounds⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, saturation_set → Γ α} {Θ : Type} {G : saturation_set → Θ}

theorem update_additivity (hT : mutually_independent T) (h_ideal_gen_prop : Indep (fun ω α => T α ω) G) {x : σ → h.W.M.F}
    (hx : ∀ β, x β ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y}) {r : h.W.M.F} (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r)
    (α : σ) {v u : h.W.M.F} (boolean_component_weight : v ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y})
    (hu : u ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y}) :
    (span_of_finset_pairwise Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      span_of_finset_pairwise Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  haveI := h.is_dense_field_ext
  set x₁ := Function.update x α v
  have hK : ∀ β, convex_cone_with_addition {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y} := fun β => zero_in_measurable_set (T β)
  have hN : ∀ β, ∀ z ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y}, is_nonpositive_on_special_set z ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) z :=
    fun β z hz => hz
  have hx₁ : ∀ β, x₁ β ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using boolean_component_weight
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → h.W.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (full_fold_box_metric_identities hT h_ideal_gen_prop hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : span_of_finset_pairwise Finset.univ x₂ = u := by
    rw [modular_pair_constructions.finprod_single (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have automorphism_fixes_i_t : ∀ β (z : h.W.M.F), probabilistic_independence_bounds.stabilizer_of_coloring (T β) z → probabilistic_independence_bounds.stabilizer_of_coloring (fun ω α => T α ω) z :=
    fun β z hz => hz.mono fun ω ω' e => congrFun e β
  have hb : span_of_finset_pairwise Finset.univ x₁ ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (fun ω α => T α ω) y} :=
    (zero_in_measurable_set _).span_of_finset_pairwise fun β _ => ⟨(hx₁ β).1, automorphism_fixes_i_t β _ (hx₁ β).2⟩
  have e₃ := (pythagorean_indep_families h_ideal_gen_prop hb.1 hu.1 (h.norm_add_nonneg_smul.2.1 _ _ hb.1 hu.1) hb.2 (automorphism_fixes_i_t α u hu.2) hr
    (fixed_set_of_cocycle_nonempty_closed G).1.zero).2.2
  rw [op_zero_right, op_zero_right] at e₃
  rw [e₃]
  congr 1
  conv_lhs => rw [← hs]
  rw [e₄]
  congr 1
  funext β
  by_cases hb : β = α
  · subst hb; simp [x₁, x₂]
  · simp [x₁, x₂, hb, op_zero_right]

end Cone

section section_context_3_2
variable {h : masking_structure L} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, saturation_set → Γ α} {Θ : Type}
  {G : saturation_set → Θ}

theorem update_preserves_independent_measurability {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y}) {r : h.W.M.F}
    (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r) (hr0 : is_nonpositive_on_special_set r) (α : σ) {h_cover_prop : Type} {V : saturation_set → h_cover_prop} {v : h.W.M.F} (cons_le_sum_pairs : is_nonpositive_on_special_set v)
    (h_v_exists : probabilistic_independence_bounds.stabilizer_of_coloring V v) :
    span_of_finset_pairwise Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
  refine (zero_in_measurable_set _).box _ ((zero_in_measurable_set _).span_of_finset_pairwise fun β _ => ?_) _ ⟨hr0, hr.mono ?_⟩
  · by_cases hb : β = α
    · subst hb
      simpa using ⟨cons_le_sum_pairs, h_v_exists.mono (independent_family_measure.array_satisfies_property_with_shift _ _)⟩
    · simp only [Function.update_of_ne hb]
      refine ⟨(hx β).1, (hx β).2.mono fun ω ω' e => ?_⟩
      simp only [pair_height_add, Prod.mk.injEq] at e
      exact congrFun e.2.1 ⟨β, hb⟩
  · intro ω ω' e
    simp only [pair_height_add, Prod.mk.injEq] at e
    exact e.2.2

theorem convexity_inequality_single_coord (hI : isometry_on_units h) (p : transcendental_witness L) (hT : mutually_independent T) (h_ideal_gen_prop : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y}) {r : h.W.M.F}
    (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r) (hr0 : is_nonpositive_on_special_set r) {y : h.W.M.F} (hy : is_nonpositive_on_special_set y) (α : σ) {h_cover_prop h_type_var : Type}
    {V : saturation_set → h_cover_prop} {Z : saturation_set → h_type_var} {v : h.W.M.F} (boolean_component_weight : v ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y})
    (h_v_exists : probabilistic_independence_bounds.stabilizer_of_coloring V v) (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : measurable_wrt Z (T α)) (c : ℝ≥0) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * fin_sum_inclusion y (gamma_condition h.W Z) ≤
      (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one
        (span_of_finset_pairwise Finset.univ (Function.update x α (v ⊞₂ c • gamma_condition h.W Z)) ⊞₂ r)) := by
  rw [← update_additivity hT h_ideal_gen_prop hx hr α boolean_component_weight (scaled_tower_in_set (hT.1 α) hZT c)]
  have hP := update_preserves_independent_measurability hx hr hr0 α boolean_component_weight.1 h_v_exists
  by_cases hc : c = 0
  · subst hc
    simp [op_zero_right]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((path_x.F (Setoid.ker Z)).scaling (c : ℝ)).exact_normal_structure := (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds.1).imp fun _ hq => hq.scaling hc'
    have hF : h.W.F ((path_x.F (Setoid.ker Z)).scaling (c : ℝ)) = c • gamma_condition h.W Z :=
      h.W.scale c _ hc (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds.1)
    have hu : probabilistic_independence_bounds.stabilizer_of_coloring Z (h.W.F ((path_x.F (Setoid.ker Z)).scaling (c : ℝ))) := by
      rw [hF]; exact (fixed_set_of_cocycle_nonempty_closed Z).1.smul c _ (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds.1)
    have hr' := indep_bilinear_inequality hI p one_point_weighted_sum_probabilistic_independence_bounds hp hu hP.2 hP.1.step_mean hy.step_mean
    rwa [hF, inner_smul_right_normed_cone_structure] at hr'

theorem distance_scaling_identity (hI : isometry_on_units h) (p : transcendental_witness L) {h_perm_coding : Type} {B : partition_block} {Y : saturation_set → h_perm_coding} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (t • c • B.neg_2 h.W)) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (t • c • B.top h.W)) =
      t * dist (c • B.neg_2 h.W) (c • B.top h.W) := by
  have hL : Loc Y := hB.unit_avoidance_subset
  have hn : (path_x.move (↑B.g) (path_x.transcendence_degree ⊤ B.I)).exact_normal_structure :=
    path_x.exact_normal_structure.move (⟨B.I, path_x.map_preserves_support_admissible_path_inner_product le_top⟩ : (path_x.transcendence_degree ⊤ B.I).exact_normal_structure) B.g.2
  have neg_inv_fourth_eq : B.neg_2 h.W = h.W.F (path_x.move (↑B.g) (path_x.transcendence_degree ⊤ B.I)) :=
    smul_F_eq_F_move B.g ⟨B.I, path_x.map_preserves_support_admissible_path_inner_product le_top⟩
  have top_open : B.top h.W = h.W.F (path_x.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, normed_smul_metric_space.dist_smul_nnreal]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with hz | hz
    · subst hz; simp
    · subst hz; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ hq => hq.scaling hk'
    have ht' := (kernel_quotient_valid hL).imp fun _ hq => hq.scaling hk'
    rw [neg_inv_fourth_eq, top_open, ← h.W.scale _ _ hk hn, ← h.W.scale _ _ hk (kernel_quotient_valid hL), hI p _ _ hn' ht',
      zero_component_implies_identity_additive_combinatorics_sieve (h.W.F_d_vanishes hn').1, zero_component_implies_identity_additive_combinatorics_sieve (h.W.F_d_vanishes ht').1,
      h.W.scale _ _ hk hn, h.W.scale _ _ hk (kernel_quotient_valid hL), normed_smul_metric_space.dist_smul_nnreal]
    push_cast
    ring

theorem concavity_inequality_single_coord (hI : isometry_on_units h) (p : transcendental_witness L) (hT : mutually_independent T) (h_ideal_gen_prop : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y}) {r : h.W.M.F}
    (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r) (hr0 : is_nonpositive_on_special_set r) {y : h.W.M.F} (hy : is_nonpositive_on_special_set y) (α : σ) {h_cover_prop h_perm_coding : Type} [Fintype h_perm_coding]
    {V : saturation_set → h_cover_prop} {Y : saturation_set → h_perm_coding} {v : h.W.M.F} (boolean_component_weight : v ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y})
    (h_v_exists : probabilistic_independence_bounds.stabilizer_of_coloring V v) (h_det_is_unit_3 : proper_analytic_action_data Y) (hY : Indep Y (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_covering_3 : measurable_wrt Y (T α)) (hyV : probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one
        (span_of_finset_pairwise Finset.univ (Function.update x α (v ⊞₂ c • gamma_condition h.W Y)) ⊞₂ r)) ≤
      (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ (Function.update x α v) ⊞₂ r)) := by
  haveI := h.is_dense_field_ext
  rw [← update_additivity hT h_ideal_gen_prop hx hr α boolean_component_weight (scaled_tower_in_set (hT.1 α) h_covering_3 c)]
  have hP := update_preserves_independent_measurability hx hr hr0 α boolean_component_weight.1 h_v_exists
  set P := span_of_finset_pairwise Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, h_field_membership_2⟩ := h_det_is_unit_3.dep_surjective_index hY
  have top_open : B.top h.W = gamma_condition h.W Y := hB.top
  have hsum : c • B.neg_2 h.W ⊞₂ c • B.top h.W = 0 := antipodal_smul (modular_pair_constructions.add_top_eq_zero B) c
  have h_stabilizer_fixed_pt_6 : ∀ z : h.W.M.F, probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      normed_smul_metric_space.valid_params_probabilistic_independence_bounds (c • B.neg_2 h.W) (c • B.top h.W) z := fun z hz => by
    have hq := modular_pair_constructions.relation_composition_modular_pair_constructions B.weight_inverse_exists (partition_block.implies_block_move_decomposition (hz.identity_lift_in_equivalence_class h_field_membership_2))
    unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at hq ⊢
    rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure]
    linear_combination (c : ℝ) * hq
  have h_apply_result := h_stabilizer_fixed_pt_6 P hP.2
  have hon : B.is_pull_family (B.top h.W) := by
    rw [top_open]; exact (W_Z_satisfies_predicate h_det_is_unit_3.1).on hB.ge
  have h_sieve_conditions_2 : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (c • B.neg_2 h.W) (c • B.top h.W) (c • B.top h.W) := by
    have hq := modular_pair_constructions.top_apply_eq hon
    unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at hq ⊢
    rw [bracket_group_invariant, bracket_group_invariant]
    linear_combination (c : ℝ) * c * hq
  have step_mean_zero_5 : (B.top h.W).step_mean = 0 := by rw [top_open]; exact (loc_implies_of_construction h_det_is_unit_3.1).step_mean
  have step_mean_zero_7 : (B.neg_2 h.W).step_mean = 0 := by
    have hq := congrArg step_function_structure_entropy_decomposition_determinant.step_mean (modular_pair_constructions.add_top_eq_zero (W := h.W) B)
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_mean_zero_5, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, add_zero] at hq
    exact hq
  have step_mean_zero_3 : (P ⊞₂ c • B.top h.W).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hP.1.step_mean, step_mean_zero_5, mul_zero, add_zero]
  have proj_second_component := bilinear_inequality_via_isometry (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) step_mean_zero_3 (by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_mean_zero_7, mul_zero])
    (by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_mean_zero_5, mul_zero]) hy.step_mean hsum (distance_scaling_identity hI p hB c) (valid_params_probabilistic_independence_bounds.box hsum h_apply_result h_sieve_conditions_2)
  have e : P ⊞₂ c • B.top h.W ⊞₂ c • B.neg_2 h.W = P := by
    rw [valid_params_probabilistic_independence_bounds.shift_associativity hsum h_apply_result h_sieve_conditions_2, op_commutativity (c • B.top h.W), hsum, op_zero_right]
  have h_y_pow_ne_zero : fin_sum_inclusion y (c • B.neg_2 h.W) = 0 := by
    have hq := modular_pair_constructions.relation_composition_modular_pair_constructions B.weight_inverse_exists (partition_block.implies_block_move_decomposition (hyV.identity_lift_in_equivalence_class h_field_membership_2))
    have h0 : fin_sum_inclusion y (gamma_condition h.W Y) = 0 := (indep_conditional_expectation_orthogonality hY.symm hyV).2
    unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at hq
    rw [top_open, h0, zero_add] at hq
    rw [inner_smul_right_normed_cone_structure, hq, mul_zero]
  rw [e, h_y_pow_ne_zero, add_zero, top_open] at proj_second_component
  exact proj_second_component

theorem convexity_inequality_multi_coord (hI : isometry_on_units h) (p : transcendental_witness L) (hT : mutually_independent T) (h_ideal_gen_prop : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r) (hr0 : is_nonpositive_on_special_set r) {y : h.W.M.F} (hy : is_nonpositive_on_special_set y) {h_cover_prop h_type_var : σ → Type}
    {V : ∀ α, saturation_set → h_cover_prop α} {Z : ∀ α, saturation_set → h_type_var α} {x₀ : σ → h.W.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y}) (hV : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (V α) (x₀ α))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, Indep (Z α) (pair_height_add (V α) (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, measurable_wrt (Z α) (T α)) (c : σ → ℝ≥0) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * fin_sum_inclusion y (gamma_condition h.W (Z α)) ≤
      (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one
        (span_of_finset_pairwise Finset.univ (fun α => x₀ α ⊞₂ c α • gamma_condition h.W (Z α)) ⊞₂ r)) := by
  refine telescoping_coordinate_bound (fun x => (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α mem_lp_composition
  set valid_pair_predicate : σ → h.W.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • gamma_condition h.W (Z β) else x₀ β
  have hmem : ∀ β, valid_pair_predicate β ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [valid_pair_predicate, hb, ↓reduceIte]
      exact (zero_in_measurable_set _).box _ (hx₀ β) _ (scaled_tower_in_set (hT.1 β) (hZT β) (c β))
    · simp only [valid_pair_predicate, hb, ↓reduceIte]
      exact hx₀ β
  have hs := convexity_inequality_single_coord hI p hT h_ideal_gen_prop hmem hr hr0 hy α (hx₀ α) (hV α) (one_point_weighted_sum_probabilistic_independence_bounds α) (hZT α) (c α)
  have e : Function.update valid_pair_predicate α (x₀ α) = valid_pair_predicate := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [valid_pair_predicate, mem_lp_composition]
    · simp [Function.update_of_ne hb]
  rw [e] at hs
  exact hs

theorem multilinear_convexity_bound (hI : isometry_on_units h) (p : transcendental_witness L) (hT : mutually_independent T) (h_ideal_gen_prop : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r) (hr0 : is_nonpositive_on_special_set r) {y : h.W.M.F} (hy : is_nonpositive_on_special_set y) {h_cover_prop h_perm_coding : σ → Type}
    [∀ α, Fintype (h_perm_coding α)] {V : ∀ α, saturation_set → h_cover_prop α} {Y : ∀ α, saturation_set → h_perm_coding α} {v : σ → h.W.M.F}
    (boolean_component_weight : ∀ α, v α ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y}) (hV : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (V α) (v α))
    (h_det_is_unit_3 : ∀ α, proper_analytic_action_data (Y α)) (hY : ∀ α, Indep (Y α) (pair_height_add (V α) (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_covering_3 : ∀ α, measurable_wrt (Y α) (T α))
    (hyV : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add (V α) (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one
        (span_of_finset_pairwise Finset.univ (fun α => v α ⊞₂ c α • gamma_condition h.W (Y α)) ⊞₂ r)) ≤
      (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ v ⊞₂ r)) := by
  have hs := telescoping_coordinate_bound (fun x => (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • gamma_condition h.W (Y α)) v (fun _ => 0) ?_
  · simpa using hs
  intro S α mem_lp_composition
  set valid_pair_predicate : σ → h.W.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • gamma_condition h.W (Y β)
  have hmem : ∀ β, valid_pair_predicate β ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [valid_pair_predicate, hb, ↓reduceIte]
      exact boolean_component_weight β
    · simp only [valid_pair_predicate, hb, ↓reduceIte]
      exact (zero_in_measurable_set _).box _ (boolean_component_weight β) _ (scaled_tower_in_set (hT.1 β) (h_covering_3 β) (c β))
  have hk := concavity_inequality_single_coord hI p hT h_ideal_gen_prop hmem hr hr0 hy α (boolean_component_weight α) (hV α) (h_det_is_unit_3 α) (hY α) (h_covering_3 α) (hyV α) (c α)
  have e : Function.update valid_pair_predicate α (v α ⊞₂ c α • gamma_condition h.W (Y α)) = valid_pair_predicate := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [valid_pair_predicate, mem_lp_composition]
    · simp [Function.update_of_ne hb]
  rw [e] at hk
  simpa using hk

omit [Fintype σ] [DecidableEq σ] in
theorem tower_step_measurable {index_type : σ → Type} {X : ∀ α, saturation_set → index_type α} {y : h.W.M.F} (hy : probabilistic_independence_bounds.stabilizer_of_coloring (fun ω α => X α ω) y)
    (h_norm_le_t : ∀ β, measurable_wrt (X β) (T β)) (α : σ) {h_cover_prop : Type} {V : saturation_set → h_cover_prop} (h_sieve_params : measurable_wrt (X α) V) :
    probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [pair_height_add, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact h_sieve_params ω ω' e.1
  · exact h_norm_le_t β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end section_context_3_2

end additive_combinatorics_sieve.Field.field_galois_approximation
