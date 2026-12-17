module

public import Proofs.independent_poly_bilinear
public import Proofs.midpoint_variance_bounds
public import Proofs.convex_sum_rearrangement
public import Proofs.finset_sum_pair_ops
public import Proofs.independence_factorization
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.independent_rename_partition
public import Proofs.admissible_density_projection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

section Vars
variable {Γ Δ Θ : Type}

theorem measurable_transitivity {Λ : Type} {Z₁ : saturation_set → Γ} {Z₂ : saturation_set → Δ} {Z₃ : saturation_set → Λ} (h : measurable_wrt Z₁ Z₂) (h' : measurable_wrt Z₂ Z₃) :
    measurable_wrt Z₁ Z₃ := fun ω ω' e => h ω ω' (h' ω ω' e)

theorem indep_of_indep_prod {Z : saturation_set → Γ} {B : saturation_set → Δ} {D : saturation_set → Θ} (h : Indep Z B) (h' : Indep (pair_height_add Z B) D) :
    Indep Z (pair_height_add B D) :=
  (Indep.shift_associativity (Z₁ := D) (Z₂ := Z) (Z₃ := B) h'.symm h).2.mono (independent_family_measure.Z_independent_of_itself Z)
    fun ω ω' e => by
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢
      exact ⟨e.2, e.1⟩

theorem eval_indep_distinct_vars {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] [Fintype Θ]
    {T : ∀ α, saturation_set → Γ α} {G : saturation_set → Θ} (h : proper_analytic_action_data (pair_height_add (fun ω α => T α ω) G)) (α : σ) :
    Indep (T α) (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G) := by
  obtain ⟨hT, -, h_ideal_gen_prop⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  have hs := independent_family_measure.equiv_preserves_valid_config hT (Equiv.piSplitAt α Γ)
  have hs' : proper_analytic_action_data (pair_height_add (T α) fun ω (β : {β // β ≠ α}) => T β ω) := hs
  refine indep_of_indep_prod (indep_pair_iff_probabilistic_independence_bounds_3.1 hs').2.2 (h_ideal_gen_prop.mono ?_ (independent_family_measure.Z_independent_of_itself G))
  intro ω ω' e
  simp only [pair_height_add, Prod.mk.injEq]
  exact ⟨congrFun e α, funext fun β => congrFun e β⟩

end Vars

theorem indep_pair_transitivity {Γ Δ Θ : Type} {Z₁ : saturation_set → Γ} {Z₂ : saturation_set → Δ} {Z : saturation_set → Θ} (h₁ : measurable_wrt Z₁ Z) (h₂ : measurable_wrt Z₂ Z) :
    measurable_wrt (pair_height_add Z₁ Z₂) Z := fun ω ω' e => by
  simp only [pair_height_add, Prod.mk.injEq]
  exact ⟨h₁ ω ω' e, h₂ ω ω' e⟩

section Cone
variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem zero_in_measurable_set {Γ : Type} (Z : saturation_set → Γ) : convex_cone_with_addition {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring Z y} where
  zero := ⟨step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, (fixed_set_of_cocycle_nonempty_closed Z).1.zero⟩
  smul a x hx := ⟨by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hx.1, mul_zero], (fixed_set_of_cocycle_nonempty_closed Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx.1, hy.1, add_zero], (fixed_set_of_cocycle_nonempty_closed Z).1.box x hx.2 y hy.2⟩

theorem scaled_tower_in_set {Γ Δ : Type} {T : saturation_set → Γ} {Z : saturation_set → Δ} (hT : Loc T) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z T) (c : ℝ≥0) :
    c • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring T y} :=
  (zero_in_measurable_set T).smul c _ ⟨(loc_implies_of_construction (hT.pair_relation_base one_point_weighted_sum_probabilistic_independence_bounds)).step_mean, (W_Z_satisfies_predicate (hT.pair_relation_base one_point_weighted_sum_probabilistic_independence_bounds)).mono one_point_weighted_sum_probabilistic_independence_bounds⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, saturation_set → Γ α} {Θ : Type} {G : saturation_set → Θ}

theorem update_additivity (hT : mutually_independent T) (h_ideal_gen_prop : Indep (fun ω α => T α ω) G) {x : σ → A.M.F}
    (hx : ∀ β, x β ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y}) {r : A.M.F} (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r)
    (α : σ) {v u : A.M.F} (boolean_component_weight : v ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y})
    (hu : u ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y}) :
    (span_of_finset_pairwise Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      span_of_finset_pairwise Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  set x₁ := Function.update x α v
  have hK : ∀ β, convex_cone_with_addition {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y} := fun β => zero_in_measurable_set (T β)
  have hN : ∀ β, ∀ z ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y}, is_nonpositive_on_special_set z ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) z :=
    fun β z hz => ⟨zero_norm_implies_special_property hz.1, hz.2⟩
  have hx₁ : ∀ β, x₁ β ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using boolean_component_weight
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → A.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (full_fold_box_metric_identities hT h_ideal_gen_prop hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : span_of_finset_pairwise Finset.univ x₂ = u := by
    rw [modular_pair_constructions.finprod_single (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have automorphism_fixes_i_t : ∀ β (z : A.M.F), probabilistic_independence_bounds.stabilizer_of_coloring (T β) z → probabilistic_independence_bounds.stabilizer_of_coloring (fun ω α => T α ω) z :=
    fun β z h => h.mono fun ω ω' e => congrFun e β
  have hb : span_of_finset_pairwise Finset.univ x₁ ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (fun ω α => T α ω) y} :=
    (zero_in_measurable_set _).span_of_finset_pairwise fun β _ => ⟨(hx₁ β).1, automorphism_fixes_i_t β _ (hx₁ β).2⟩
  have e₃ := (pythagorean_indep_families h_ideal_gen_prop (zero_norm_implies_special_property hb.1) (zero_norm_implies_special_property hu.1)
    (zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hb.1, hu.1, add_zero])) hb.2 (automorphism_fixes_i_t α u hu.2) hr (fixed_set_of_cocycle_nonempty_closed G).1.zero).2.2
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

theorem telescoping_coordinate_bound {σ : Type} [Fintype σ] [DecidableEq σ] {X : Type} (ψ : (σ → X) → ℝ) (x₀ x₁ : σ → X)
    (δ : σ → ℝ)
    (h : ∀ (S : Finset σ) (α : σ), α ∉ S → ψ (fun β => if β ∈ S then x₁ β else x₀ β) + δ α ≤
      ψ (Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α))) :
    ψ x₀ + ∑ α, δ α ≤ ψ x₁ := by
  have key : ∀ S : Finset σ, ψ x₀ + ∑ α ∈ S, δ α ≤ ψ (fun β => if β ∈ S then x₁ β else x₀ β) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S ha ih =>
      rw [Finset.sum_insert ha]
      have step := h S α ha
      have e : Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α) =
          fun β => if β ∈ insert α S then x₁ β else x₀ β := by
        funext β
        by_cases hb : β = α
        · subst hb; simp
        · simp [hb]
      rw [e] at step
      linarith
  simpa using key Finset.univ

section section_context_3_2
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, saturation_set → Γ α} {Θ : Type}
  {G : saturation_set → Θ}

theorem update_preserves_independent_measurability {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y}) {r : A.M.F}
    (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r) (hr0 : r.step_mean = 0) (α : σ) {h_cover_prop : Type} {V : saturation_set → h_cover_prop} {v : A.M.F} (cons_le_sum_pairs : v.step_mean = 0)
    (h_v_exists : probabilistic_independence_bounds.stabilizer_of_coloring V v) :
    span_of_finset_pairwise Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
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

theorem convexity_inequality_single_coord (hI : isometry_on_units A) (ℓ : Nat.Primes) (hT : mutually_independent T) (h_ideal_gen_prop : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y}) {r : A.M.F}
    (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r) (hr0 : r.step_mean = 0) {y : A.M.F} (hy : y.step_mean = 0) (α : σ) {h_cover_prop h_type_var : Type}
    {V : saturation_set → h_cover_prop} {Z : saturation_set → h_type_var} {v : A.M.F} (boolean_component_weight : v ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y})
    (h_v_exists : probabilistic_independence_bounds.stabilizer_of_coloring V v) (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : measurable_wrt Z (T α)) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * fin_sum_inclusion y (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one
        (span_of_finset_pairwise Finset.univ (Function.update x α (v ⊞₂ c • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z)) ⊞₂ r)) := by
  rw [← update_additivity hT h_ideal_gen_prop hx hr α boolean_component_weight (scaled_tower_in_set (hT.1 α) hZT c)]
  have hP := update_preserves_independent_measurability hx hr hr0 α boolean_component_weight.1 h_v_exists
  by_cases hc : c = 0
  · subst hc
    simp [op_zero_right]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((path_x.F (Setoid.ker Z)).scaling (c : ℝ)).exact_normal_structure := (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds.1).imp fun _ h => h.scaling hc'
    have hF : A.F ((path_x.F (Setoid.ker Z)).scaling (c : ℝ)) = c • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z :=
      A.toadmissible_structure_entropy_decomposition_determinant.scale c _ hc (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds.1)
    have hu : probabilistic_independence_bounds.stabilizer_of_coloring Z (A.F ((path_x.F (Setoid.ker Z)).scaling (c : ℝ))) := by
      rw [hF]; exact (fixed_set_of_cocycle_nonempty_closed Z).1.smul c _ (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds.1)
    have h := indep_bilinear_inequality hI ℓ one_point_weighted_sum_probabilistic_independence_bounds hp hu hP.2 hP.1 hy
    rwa [hF, inner_smul_right_normed_cone_structure] at h

theorem distance_scaling_identity (hI : isometry_on_units A) (ℓ : Nat.Primes) {h_perm_coding : Type} {B : partition_block} {Y : saturation_set → h_perm_coding} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((A.pl ℓ).nonunit_iff_valuation_lt_one (t • c • B.neg_2 A.toadmissible_structure_entropy_decomposition_determinant)) ((A.pl ℓ).nonunit_iff_valuation_lt_one (t • c • B.top A.toadmissible_structure_entropy_decomposition_determinant)) =
      t * dist (c • B.neg_2 A.toadmissible_structure_entropy_decomposition_determinant) (c • B.top A.toadmissible_structure_entropy_decomposition_determinant) := by
  have hL : Loc Y := hB.unit_avoidance_subset
  have hn : (path_x.move (↑B.g) (path_x.transcendence_degree ⊤ B.I)).exact_normal_structure :=
    path_x.exact_normal_structure.move (⟨B.I, path_x.map_preserves_support_admissible_path_inner_product le_top⟩ : (path_x.transcendence_degree ⊤ B.I).exact_normal_structure) B.g.2
  have neg_inv_fourth_eq : B.neg_2 A.toadmissible_structure_entropy_decomposition_determinant = A.F (path_x.move (↑B.g) (path_x.transcendence_degree ⊤ B.I)) :=
    smul_F_eq_F_move B.g ⟨B.I, path_x.map_preserves_support_admissible_path_inner_product le_top⟩
  have top_open : B.top A.toadmissible_structure_entropy_decomposition_determinant = A.F (path_x.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, normed_smul_metric_space.dist_smul_nnreal]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with h | h
    · subst h; simp
    · subst h; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ h => h.scaling hk'
    have ht' := (kernel_quotient_valid hL).imp fun _ h => h.scaling hk'
    rw [neg_inv_fourth_eq, top_open, ← A.toadmissible_structure_entropy_decomposition_determinant.scale _ _ hk hn, ← A.toadmissible_structure_entropy_decomposition_determinant.scale _ _ hk (kernel_quotient_valid hL), hI ℓ _ _ hn' ht',
      zero_component_implies_identity_additive_combinatorics_sieve (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hn').1, zero_component_implies_identity_additive_combinatorics_sieve (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes ht').1,
      A.toadmissible_structure_entropy_decomposition_determinant.scale _ _ hk hn, A.toadmissible_structure_entropy_decomposition_determinant.scale _ _ hk (kernel_quotient_valid hL), normed_smul_metric_space.dist_smul_nnreal]
    push_cast
    ring

theorem concavity_inequality_single_coord (hI : isometry_on_units A) (ℓ : Nat.Primes) (hT : mutually_independent T) (h_ideal_gen_prop : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y}) {r : A.M.F}
    (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r) (hr0 : r.step_mean = 0) {y : A.M.F} (hy : y.step_mean = 0) (α : σ) {h_cover_prop h_perm_coding : Type} [Fintype h_perm_coding]
    {V : saturation_set → h_cover_prop} {Y : saturation_set → h_perm_coding} {v : A.M.F} (boolean_component_weight : v ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y})
    (h_v_exists : probabilistic_independence_bounds.stabilizer_of_coloring V v) (h_det_is_unit_3 : proper_analytic_action_data Y) (hY : Indep Y (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_covering_3 : measurable_wrt Y (T α)) (hyV : probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one
        (span_of_finset_pairwise Finset.univ (Function.update x α (v ⊞₂ c • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Y)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ (Function.update x α v) ⊞₂ r)) := by
  rw [← update_additivity hT h_ideal_gen_prop hx hr α boolean_component_weight (scaled_tower_in_set (hT.1 α) h_covering_3 c)]
  have hP := update_preserves_independent_measurability hx hr hr0 α boolean_component_weight.1 h_v_exists
  set P := span_of_finset_pairwise Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, h_field_membership_2⟩ := h_det_is_unit_3.dep_surjective_index hY
  have top_open : B.top A.toadmissible_structure_entropy_decomposition_determinant = gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Y := hB.top
  have hsum : c • B.neg_2 A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ c • B.top A.toadmissible_structure_entropy_decomposition_determinant = 0 := antipodal_smul (modular_pair_constructions.add_top_eq_zero B) c
  have h_stabilizer_fixed_pt_6 : ∀ z : A.M.F, probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      normed_smul_metric_space.valid_params_probabilistic_independence_bounds (c • B.neg_2 A.toadmissible_structure_entropy_decomposition_determinant) (c • B.top A.toadmissible_structure_entropy_decomposition_determinant) z := fun z hz => by
    have h := modular_pair_constructions.relation_composition_modular_pair_constructions B.weight_inverse_exists (partition_block.implies_block_move_decomposition (hz.identity_lift_in_equivalence_class h_field_membership_2))
    unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at h ⊢
    rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure]
    linear_combination (c : ℝ) * h
  have h_apply_result := h_stabilizer_fixed_pt_6 P hP.2
  have hon : B.is_pull_family (B.top A.toadmissible_structure_entropy_decomposition_determinant) := by
    rw [top_open]; exact (W_Z_satisfies_predicate h_det_is_unit_3.1).on hB.ge
  have h_sieve_conditions_2 : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (c • B.neg_2 A.toadmissible_structure_entropy_decomposition_determinant) (c • B.top A.toadmissible_structure_entropy_decomposition_determinant) (c • B.top A.toadmissible_structure_entropy_decomposition_determinant) := by
    have h := modular_pair_constructions.top_apply_eq hon
    unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at h ⊢
    rw [bracket_group_invariant, bracket_group_invariant]
    linear_combination (c : ℝ) * c * h
  have step_mean_zero_5 : (B.top A.toadmissible_structure_entropy_decomposition_determinant).step_mean = 0 := by rw [top_open]; exact (loc_implies_of_construction h_det_is_unit_3.1).step_mean
  have step_mean_zero_7 : (B.neg_2 A.toadmissible_structure_entropy_decomposition_determinant).step_mean = 0 := by
    have h := congrArg step_function_structure_entropy_decomposition_determinant.step_mean (modular_pair_constructions.add_top_eq_zero (W := A.toadmissible_structure_entropy_decomposition_determinant) B)
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_mean_zero_5, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, add_zero] at h
    exact h
  have step_mean_zero_3 : (P ⊞₂ c • B.top A.toadmissible_structure_entropy_decomposition_determinant).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hP.1, step_mean_zero_5, mul_zero, add_zero]
  have proj_second_component := bilinear_inequality_via_isometry (A.pl ℓ) step_mean_zero_3 (by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_mean_zero_7, mul_zero]) (by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_mean_zero_5, mul_zero])
    hy hsum (distance_scaling_identity hI ℓ hB c) (valid_params_probabilistic_independence_bounds.box hsum h_apply_result h_sieve_conditions_2)
  have e : P ⊞₂ c • B.top A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ c • B.neg_2 A.toadmissible_structure_entropy_decomposition_determinant = P := by
    rw [valid_params_probabilistic_independence_bounds.shift_associativity hsum h_apply_result h_sieve_conditions_2, op_commutativity (c • B.top A.toadmissible_structure_entropy_decomposition_determinant), hsum, op_zero_right]
  have h_y_pow_ne_zero : fin_sum_inclusion y (c • B.neg_2 A.toadmissible_structure_entropy_decomposition_determinant) = 0 := by
    have h := modular_pair_constructions.relation_composition_modular_pair_constructions B.weight_inverse_exists (partition_block.implies_block_move_decomposition (hyV.identity_lift_in_equivalence_class h_field_membership_2))
    have h0 : fin_sum_inclusion y (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Y) = 0 := (indep_conditional_expectation_orthogonality hY.symm hyV).2
    unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at h
    rw [top_open, h0, zero_add] at h
    rw [inner_smul_right_normed_cone_structure, h, mul_zero]
  rw [e, h_y_pow_ne_zero, add_zero, top_open] at proj_second_component
  exact proj_second_component

theorem convexity_inequality_multi_coord (hI : isometry_on_units A) (ℓ : Nat.Primes) (hT : mutually_independent T) (h_ideal_gen_prop : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r) (hr0 : r.step_mean = 0) {y : A.M.F} (hy : y.step_mean = 0) {h_cover_prop h_type_var : σ → Type}
    {V : ∀ α, saturation_set → h_cover_prop α} {Z : ∀ α, saturation_set → h_type_var α} {x₀ : σ → A.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y}) (hV : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (V α) (x₀ α))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, Indep (Z α) (pair_height_add (V α) (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, measurable_wrt (Z α) (T α)) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * fin_sum_inclusion y (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Z α)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one
        (span_of_finset_pairwise Finset.univ (fun α => x₀ α ⊞₂ c α • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Z α)) ⊞₂ r)) := by
  refine telescoping_coordinate_bound (fun x => (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α mem_lp_composition
  set valid_pair_predicate : σ → A.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Z β) else x₀ β
  have hmem : ∀ β, valid_pair_predicate β ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [valid_pair_predicate, hb, ↓reduceIte]
      exact (zero_in_measurable_set _).box _ (hx₀ β) _ (scaled_tower_in_set (hT.1 β) (hZT β) (c β))
    · simp only [valid_pair_predicate, hb, ↓reduceIte]
      exact hx₀ β
  have h := convexity_inequality_single_coord hI ℓ hT h_ideal_gen_prop hmem hr hr0 hy α (hx₀ α) (hV α) (one_point_weighted_sum_probabilistic_independence_bounds α) (hZT α) (c α)
  have e : Function.update valid_pair_predicate α (x₀ α) = valid_pair_predicate := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [valid_pair_predicate, mem_lp_composition]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  exact h

theorem multilinear_convexity_bound (hI : isometry_on_units A) (ℓ : Nat.Primes) (hT : mutually_independent T) (h_ideal_gen_prop : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : probabilistic_independence_bounds.stabilizer_of_coloring G r) (hr0 : r.step_mean = 0) {y : A.M.F} (hy : y.step_mean = 0) {h_cover_prop h_perm_coding : σ → Type}
    [∀ α, Fintype (h_perm_coding α)] {V : ∀ α, saturation_set → h_cover_prop α} {Y : ∀ α, saturation_set → h_perm_coding α} {v : σ → A.M.F}
    (boolean_component_weight : ∀ α, v α ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T α) y}) (hV : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (V α) (v α))
    (h_det_is_unit_3 : ∀ α, proper_analytic_action_data (Y α)) (hY : ∀ α, Indep (Y α) (pair_height_add (V α) (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_covering_3 : ∀ α, measurable_wrt (Y α) (T α))
    (hyV : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add (V α) (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one
        (span_of_finset_pairwise Finset.univ (fun α => v α ⊞₂ c α • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Y α)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ v ⊞₂ r)) := by
  have h := telescoping_coordinate_bound (fun x => (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Y α)) v (fun _ => 0) ?_
  · simpa using h
  intro S α mem_lp_composition
  set valid_pair_predicate : σ → A.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Y β)
  have hmem : ∀ β, valid_pair_predicate β ∈ {y : A.M.F | y.step_mean = 0 ∧ probabilistic_independence_bounds.stabilizer_of_coloring (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [valid_pair_predicate, hb, ↓reduceIte]
      exact boolean_component_weight β
    · simp only [valid_pair_predicate, hb, ↓reduceIte]
      exact (zero_in_measurable_set _).box _ (boolean_component_weight β) _ (scaled_tower_in_set (hT.1 β) (h_covering_3 β) (c β))
  have h := concavity_inequality_single_coord hI ℓ hT h_ideal_gen_prop hmem hr hr0 hy α (boolean_component_weight α) (hV α) (h_det_is_unit_3 α) (hY α) (h_covering_3 α) (hyV α) (c α)
  have e : Function.update valid_pair_predicate α (v α ⊞₂ c α • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (Y α)) = valid_pair_predicate := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [valid_pair_predicate, mem_lp_composition]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  simpa using h

omit [Fintype σ] [DecidableEq σ] in
theorem tower_step_measurable {index_type : σ → Type} {X : ∀ α, saturation_set → index_type α} {y : A.M.F} (hy : probabilistic_independence_bounds.stabilizer_of_coloring (fun ω α => X α ω) y)
    (h_norm_le_t : ∀ β, measurable_wrt (X β) (T β)) (α : σ) {h_cover_prop : Type} {V : saturation_set → h_cover_prop} (h_sieve_params : measurable_wrt (X α) V) :
    probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add V (pair_height_add (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [pair_height_add, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact h_sieve_params ω ω' e.1
  · exact h_norm_le_t β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end section_context_3_2

end additive_combinatorics_sieve
