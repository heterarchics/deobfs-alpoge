module

public import Proofs.weighted_integral_cone
public import Proofs.convex_sum_rearrangement
public import Proofs.isometry_on_units
public import Proofs.probabilistic_independence_bounds_6
public import Proofs.product_barycenter_decomp
public import Proofs.weighted_counting_cone_bound
public import Proofs.additive_combinatorics_sieve_4

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem sum_of_zero_is_zero_additive_combinatorics_sieve {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (s : Finset ι) :
    span_of_finset_pairwise s (fun _ : ι => (0 : X)) = 0 := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem independent_family_implies_measurable {q : σ → ℕ} [∀ α, NeZero (q α)] {X : ∀ α, saturation_set → ZMod (q α)}
    (hU : proper_analytic_action_data fun ω α => X α ω) : mutually_independent X := by
  refine ⟨fun α => (independent_projection_additive_combinatorics_sieve hU α).1, fun c => ?_⟩
  have h1 : probability_x (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, probability_x (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(independent_projection_additive_combinatorics_sieve hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

private theorem zero_element_in_submodule (A : matroid_structure_entropy_decomposition_determinant_3) : convex_cone_with_addition {x : A.M.F | x.step_mean = 0} where
  zero := step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  smul c x hx := by
    show (c • x).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, show x.step_mean = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, show x.step_mean = 0 from hx, show y.step_mean = 0 from hy, add_zero]

omit [DecidableEq σ] in
private theorem weighted_sum_norm_zero (A : matroid_structure_entropy_decomposition_determinant_3) {Γ : σ → Type} (Z : ∀ α, saturation_set → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : (convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant Z t).step_mean = 0 :=
  (zero_element_in_submodule A).span_of_finset_pairwise fun j _ => (zero_element_in_submodule A).smul _ _ (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid (hL j))).1

omit [Fintype σ] [DecidableEq σ] in
private theorem local_componentwise {Γ : σ → Type} {E : saturation_set → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem butterfly_exchange_law {A : matroid_structure_entropy_decomposition_determinant_3} {Γ : σ → Type} {Z : ∀ α, saturation_set → Γ α} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) {x y : σ → A.M.F}
    (hx : ∀ α, (x α).step_mean = 0 ∧ stabilizer_of_coloring (Z α) (x α)) (hy : ∀ α, (y α).step_mean = 0 ∧ stabilizer_of_coloring (Z α) (y α)) :
    span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ y = span_of_finset_pairwise Finset.univ (fun α => x α ⊞₂ y α) ∧
      p_adic_norm_formula (span_of_finset_pairwise Finset.univ x) ^ 2 = ∑ α, p_adic_norm_formula (x α) ^ 2 ∧
      fin_sum_inclusion (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ y) = ∑ α, fin_sum_inclusion (x α) (y α) := by
  have hx' : ∀ α, stabilizer_of_coloring (Z α) (x α) ∧ (x α).step_mean = 0 := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, stabilizer_of_coloring (Z α) (y α) ∧ (y α).step_mean = 0 := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, stabilizer_of_coloring (Z α) ((fun _ => (0 : A.M.F)) α) ∧ ((fun _ => (0 : A.M.F)) α).step_mean = 0 :=
    fun α => ⟨(fixed_set_of_cocycle_nonempty_closed (Z α)).1.zero, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero⟩
  obtain ⟨-, hip, height_product_bound_height_invariance_and_dependence⟩ := product_dist_and_barycenter A one_point_weighted_sum_probabilistic_independence_bounds hx' hy'
  obtain ⟨hd, -, -⟩ := product_dist_and_barycenter A one_point_weighted_sum_probabilistic_independence_bounds hx' h0
  refine ⟨height_product_bound_height_invariance_and_dependence, ?_, hip⟩
  rw [sum_of_zero_is_zero_additive_combinatorics_sieve] at hd
  simpa [p_adic_norm_formula] using hd

theorem uniform_preservation_under_dependence {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {A : ∀ α, saturation_set → Γ α}
    {B : ∀ α, saturation_set → Δ α} (hA : proper_analytic_action_data fun ω α => A α ω) (hB : ∀ α, measurable_wrt (B α) (A α)) (h_bounded_2 : ∀ α, proper_analytic_action_data (B α)) :
    proper_analytic_action_data fun ω α => B α ω := by
  obtain ⟨g, I, hd, not_indep_x⟩ := mutually_independent.exists_disjoint_pair (indep_pi_iff.mp hA).2
  have d_le_b : ∀ α, DependsOn (loc_action g (B α)) (I α : Set pair_index_type_entropy_decomposition_determinant) := fun α =>
    independent_family_measure.depends_on_rename (not_indep_x α) fun ω ω' h => hB α _ _ h
  have hI : mutually_independent fun α => loc_action g (B α) := independent_family_measure.mutually_indep_of_disjoint_supports d_le_b hd
  have hU : proper_analytic_action_data fun ω α => loc_action g (B α) ω := indep_pi_iff.mpr ⟨fun α => (h_bounded_2 α).loc_action g, hI⟩
  have hU' := hU.loc_action g⁻¹
  convert hU' using 1
  funext ω α
  simp [loc_action, Equiv.Perm.inv_def]

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def main_construction_data_additive_combinatorics_sieve.weighted_operator_sum (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, saturation_set → ZMod (q α)) : w.A.M.F :=
  span_of_finset_pairwise Finset.univ fun α => s α • (J α).Y (X α)

theorem main_construction_data_additive_combinatorics_sieve.operator_sum_equivalence (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : saturation_set → (∀ α, ZMod (q α)) => w.weighted_operator_sum J s fun α ω => E ω α) := by
  intro g E hE
  unfold main_construction_data_additive_combinatorics_sieve.weighted_operator_sum
  rw [smul_finite_sum]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (independent_projection_additive_combinatorics_sieve (X := fun α ω => E ω α) hE α)]
  rfl

theorem main_construction_data_additive_combinatorics_sieve.operator_sum_in_cone (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, saturation_set → ZMod (q α)}
    (hU : proper_analytic_action_data fun ω α => X α ω) : (w.weighted_operator_sum J s X).step_mean = 0 := by
  exact w.sum_component_equals_sum Finset.univ s (fun α => (J α).Y (X α)) fun α _ => (J α).mean (X α) (independent_projection_additive_combinatorics_sieve hU α)

theorem main_construction_data_additive_combinatorics_sieve.weighted_combination_independent (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, saturation_set → ZMod (q α)}
    (hU : proper_analytic_action_data fun ω α => X α ω) : stabilizer_of_coloring (fun ω α => X α ω) (w.weighted_operator_sum J s X) := by
  exact (fixed_set_of_cocycle_nonempty_closed _).1.span_of_finset_pairwise fun α _ => (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _
    (((J α).fix (X α) (independent_projection_additive_combinatorics_sieve hU α)).mono fun ω ω' h => congrFun h α)

theorem main_construction_data_additive_combinatorics_sieve.operator_sum_norm_bound (J : ∀ α, w.field_sieve_data sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, saturation_set → ZMod (q α)} (hU : proper_analytic_action_data fun ω α => X α ω) :
    p_adic_norm_formula (w.weighted_operator_sum J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : mutually_independent X := independent_family_implies_measurable hU
  have hc : ∀ α, (s α • (J α).Y (X α)).step_mean = 0 ∧ stabilizer_of_coloring (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, (J α).mean (X α) (independent_projection_additive_combinatorics_sieve hU α), mul_zero],
      (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((J α).fix (X α) (independent_projection_additive_combinatorics_sieve hU α))⟩
  obtain ⟨-, hn, -⟩ := butterfly_exchange_law hI hc hc
  unfold main_construction_data_additive_combinatorics_sieve.weighted_operator_sum
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w (J α) (independent_projection_additive_combinatorics_sieve hU α))
  have hs' : (s α : ℝ) ≤ s₀ := by exact_mod_cast hs α
  have hs0 : (0 : ℝ) ≤ s α := (s α).2
  have quadratic_form_real_part_nonnegativity : 0 ≤ p_adic_norm_formula ((J α).Y (X α)) ^ 2 := sq_nonneg _
  rw [norm_smul_nnreal, mul_pow]
  have hsq : (s α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs' 2
  have hle : p_adic_norm_formula ((J α).Y (X α)) ^ 2 ≤ weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (a α) + 100 * sc.e * sc.T := by linarith [hb.2]
  calc (s α : ℝ) ^ 2 * p_adic_norm_formula ((J α).Y (X α)) ^ 2 ≤ (s₀ : ℝ) ^ 2 * p_adic_norm_formula ((J α).Y (X α)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq quadratic_form_real_part_nonnegativity
    _ ≤ (s₀ : ℝ) ^ 2 * (weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (a α) + 100 * sc.e * sc.T) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)

theorem interpolation_properties {A : matroid_structure_entropy_decomposition_determinant_3} (s : σ → ℝ≥0) :
    eqv_and_measurable_structure (fun E : saturation_set → (∀ α, ZMod (q α)) => convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold convex_combination_probabilistic_independence_bounds_3
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), W_equivariance g (local_componentwise hE.1 α)]
    rfl
  · exact zero_implies_vanishing_under_hypothesis A.prod (weighted_sum_norm_zero A _ (fun α => local_componentwise hE.1 α) s)

private theorem disjoint_support_decomposition {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} [DecidableEq ι] (I : ι → Finset pair_index_type_entropy_decomposition_determinant)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → path_x pair_index_type_entropy_decomposition_determinant)
    (hy : ∀ a, (y a).is_valid_path (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (l.toFinset.biUnion I) ∧
      A.F x = (l.map fun a => s a • A.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨path_x.integrable_zero_2, path_x.monotone_on_empty, A.toadmissible_structure_entropy_decomposition_determinant.B_F_zero_is_zero⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : path_x pair_index_type_entropy_decomposition_determinant, xa.is_valid_path (I a) ∧ A.F xa = s a • A.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨path_x.integrable_zero_2, path_x.monotone_on_empty, by rw [h0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]; exact A.toadmissible_structure_entropy_decomposition_determinant.B_F_zero_is_zero⟩
      · exact ⟨(y a).scaling (s a), (hy a).scaling (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          A.toadmissible_structure_entropy_decomposition_determinant.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [A.toadmissible_structure_entropy_decomposition_determinant.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem tower_eval_bound {A : matroid_structure_entropy_decomposition_determinant_3} (s : σ → ℝ≥0) {E : saturation_set → (∀ α, ZMod (q α))} (hE : proper_analytic_action_data E) :
    field_surj_onto A (convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => E ω α) s) := by
  classical
  have hI : mutually_independent fun α ω => E ω α := independent_family_implies_measurable (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, not_indep_x⟩ := mutually_independent.exists_disjoint_pair hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => local_componentwise hE.1 α
  have hy : ∀ α, (path_x.F (Setoid.ker (loc_action g fun ω => E ω α))).is_valid_path (I α) :=
    fun α => path_x.map_F_preserves_support (depends_on_iff_ker_partition.mp (not_indep_x α))
  obtain ⟨x, hx, hF⟩ := disjoint_support_decomposition (A := A) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => E ω α) s =
      span_of_finset_pairwise Finset.univ fun α => s α • A.F (path_x.F (Setoid.ker (loc_action g fun ω => E ω α))) := by
    unfold convex_combination_probabilistic_independence_bounds_3
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), W_equivariance g (hL α)]
    rfl
  have hP : x.exact_normal_structure := ⟨_, hx⟩
  have hx' : A.F x = g • convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : is_renaming_perm (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_embedding_admissible_group_action (g⁻¹) hP, ← A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, hx', inv_smul_smul]

private theorem indep_scaled_sum_decomposition {A : matroid_structure_entropy_decomposition_determinant_3} {Γ Δ : Type} {X : saturation_set → Γ} {Y : saturation_set → Δ} (h : Indep X Y)
    (t r : ℝ≥0) :
    t • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ (t + r) • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Y =
      t • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (pair_height_add X Y) ⊞₂ r • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Y := by
  have hX : Loc X := h.1
  have hY : Loc Y := h.2.1
  have hN : is_nonpositive_on_special_set (t • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant X) :=
    zero_implies_vanishing_under_hypothesis A.prod ((zero_element_in_submodule A).smul _ _ (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid hX)).1)
  rw [← op_smul_add, (dist_add_indep_eq h hN ((fixed_set_of_cocycle_nonempty_closed X).1.smul _ _ (W_Z_satisfies_predicate hX))
    ((fixed_set_of_cocycle_nonempty_closed Y).1.smul _ _ (W_Z_satisfies_predicate hY)) ((fixed_set_of_cocycle_nonempty_closed Y).1.smul _ _ (W_Z_satisfies_predicate hY))).2, ← box_equivariant,
    ← (indep_pair_map_add_and_orthogonal h).1]

private theorem weighted_sum_split {A : matroid_structure_entropy_decomposition_determinant_3} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : saturation_set → (∀ α, ZMod (q α))} (hV : proper_analytic_action_data (pair_height_add V E')) :
    convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => V ω α) s ⊞₂ s₀ • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant E' =
      span_of_finset_pairwise Finset.univ fun α => s α • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (pair_height_add (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (fun ω => E' ω α) := by
  have h_k_exists_3 : proper_analytic_action_data E' := proper_analytic_action_data.snd hV
  have h_k_proj : ∀ α, Loc fun ω => E' ω α := fun α => local_componentwise h_k_exists_3.1 α
  have h_lv_zero : ∀ α, Loc fun ω => V ω α := fun α => local_componentwise (proper_analytic_action_data.prod_fst_x hV).1 α
  have mutually_independent_2 : mutually_independent fun α ω => E' ω α := ((indep_pi_iff (E := fun α ω => E' ω α)).mp h_k_exists_3).2
  have h1 : convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => E' ω α) 1 = gamma_condition A.toadmissible_structure_entropy_decomposition_determinant E' := scale_one_gives_second A.toadmissible_structure_entropy_decomposition_determinant mutually_independent_2 h_k_proj
  have hF : s₀ • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant E' =
      span_of_finset_pairwise Finset.univ fun α => s₀ • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (fun ω => E' ω α) := by
    rw [← h1]
    unfold convex_combination_probabilistic_independence_bounds_3
    rw [scalar_mul_diameter]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, ZMod (q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (q α) × ZMod (q α) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : proper_analytic_action_data fun ω α => (V ω α, E' ω α) := independent_family_measure.equiv_preserves_valid_config hV e
  have hIP : mutually_independent fun α ω => (V ω α, E' ω α) :=
    ((indep_pi_iff (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, stabilizer_of_coloring (fun ω => (V ω α, E' ω α)) (s α • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (fun ω => V ω α)) ∧
      (s α • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (fun ω => V ω α)).step_mean = 0 := fun α =>
    ⟨(fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((W_Z_satisfies_predicate (h_lv_zero α)).mono fun ω ω' h => congrArg Prod.fst h),
      (zero_element_in_submodule A).smul _ _ (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid (h_lv_zero α))).1⟩
  have hx' : ∀ α, stabilizer_of_coloring (fun ω => (V ω α, E' ω α)) (s₀ • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (fun ω => E' ω α)) ∧
      (s₀ • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (fun ω => E' ω α)).step_mean = 0 := fun α =>
    ⟨(fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((W_Z_satisfies_predicate (h_k_proj α)).mono fun ω ω' h => congrArg Prod.snd h),
      (zero_element_in_submodule A).smul _ _ (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid (h_k_proj α))).1⟩
  obtain ⟨-, -, hb⟩ := product_dist_and_barycenter A hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (span_of_finset_pairwise Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (proper_analytic_action_data.indep_2 hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := indep_scaled_sum_decomposition (A := A) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem tower_eval_le_scaled {A : matroid_structure_entropy_decomposition_determinant_3} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : saturation_set → (∀ α, ZMod (q α)) => convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => E ω α) s)
      (fun E => s₀ • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant E) := by
  intro E E' h
  have hD : proper_analytic_action_data (pair_height_add (fun ω => E ω + E' ω) E') := proper_analytic_action_data.add_shift h id
  refine (weighted_sum_split hs hD).trans (Eq.trans ?_ (weighted_sum_split hs h).symm)
  refine congrArg (span_of_finset_pairwise Finset.univ) (funext fun α => ?_)
  have f1 : measurable_wrt (pair_height_add (fun ω => (E ω + E' ω) α) fun ω => E' ω α) (pair_height_add (fun ω => E ω α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    exact ⟨by rw [h'.1, h'.2], h'.2⟩
  have f2 : measurable_wrt (pair_height_add (fun ω => E ω α) fun ω => E' ω α) (pair_height_add (fun ω => (E ω + E' ω) α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    refine ⟨?_, h'.2⟩
    have h3 := h'.1
    rw [h'.2] at h3
    exact add_right_cancel h3
  rw [W_eq_of_mutual_equiv f1 f2]

end additive_combinatorics_sieve
