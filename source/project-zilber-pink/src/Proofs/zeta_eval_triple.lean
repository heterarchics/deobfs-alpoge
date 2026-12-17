module
public import Proofs.triple_index_evaluation
import Proofs.zeta_extension_nnreal
import Proofs.vojta_zmod_two_decomposition

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space equidistribution_zeta_properties

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta_eval_triple (ζ : greedy_basis_inductive W n) (E : Fin 2 → saturation_set → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def zeta_eval_pair (ζ : greedy_basis_inductive W n) (E : Fin 2 → saturation_set → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem zeta_expansion_three_term (E : Fin 2 → saturation_set → ZMod (p ^ n)) :
    zeta_eval_triple ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v; fin_cases v <;> rfl

omit [NeZero p] in
private theorem as_zeta_eval (E : Fin 2 → saturation_set → ZMod (p ^ n)) : zeta_eval_pair ζ E = ζ E (extend_nnreal_function n ![2, 1]) := rfl

private theorem diamond_decomposition (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω) :
    zeta_eval_pair ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
  have e : (![2, 1] : Fin 2 → ℝ≥0) = Pi.single 0 1 + 1 := by
    funext v; fin_cases v <;> norm_num
  rw [as_zeta_eval, e, extend_additive, h.add _ _ _ hE, zeta_E_single_eq_zeta h hE, zeta_binary_convolution h hE]

private theorem squared_bound_measure_minkowski_constructions (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω) :
    normed_smul_metric_space.p_adic_norm_formula (zeta_eval_pair ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← normed_smul_metric_space.norm_sq_eq_sq_norm, as_zeta_eval, inner_product_zeta_E_formula h hE]
  simp [Fin.sum_univ_two]
  norm_num

theorem main_lemma_truncated (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω) :
    let hP := mackey_prime_characteristic p (projective_three_points _) (zeta_eval_triple ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (zeta_eval_pair ζ E) ^ 2 ≤ 5 * (n * κ) - normed_smul_metric_space.p_adic_norm_formula hP ^ 2 := by
  intro hP
  have h_proper_action_data : probabilistic_independence_bounds.proper_analytic_action_data (probabilistic_independence_bounds.pair_height_add (E 0) (E 1)) :=
    probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config hE (finTwoArrowEquiv _)
  have three := triangle_inequality_fiber W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  simp only at three
  rw [zeta_additive_convolution h h_proper_action_data, ← zeta_expansion_three_term] at three
  have sup := additive_pairing hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← diamond_decomposition h hE] at sup
  have le : normed_smul_metric_space.p_adic_norm_formula hP ^ 2 ≤ normed_smul_metric_space.fin_sum_inclusion hP (zeta_eval_pair ζ E) := by
    rw [normed_smul_metric_space.hermitian_trace_form_symmetric hP, normed_smul_metric_space.hermitian_trace_form_symmetric hP] at sup
    exact three.trans sup
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, squared_bound_measure_minkowski_constructions h hE]
  linarith

private def three_point_config (q l₁ l₂ : ℕ) : Fin 3 → saturation_set → ℕ := ![index_map_apply q l₁, fun ω => index_map_apply q l₁ ω + index_map_apply q l₂ ω, index_map_apply q l₂]

private theorem three_point_pairing_property {q l₁ l₂ : ℕ} (v : Fin 3) :
    probabilistic_independence_bounds.measurable_wrt (three_point_config q l₁ l₂ v) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [three_point_config, e₁, e₂]

private theorem pair_is_localized (q l₁ l₂ : ℕ) : probabilistic_independence_bounds.Loc (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)) := ⟨_, span_depends_on⟩

omit [NeZero p] in
private theorem reduction_measure_minkowski_constructions {q l₁ l₂ : ℕ} :
    combined_index_element W l q l₁ l₂ = scaled_ker_projection W (3 / 2 * l) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)) := rfl

private def shift (E : Fin 2 → saturation_set → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : saturation_set) : ZMod (p ^ n) :=
  E α ω + ![(index_map_apply q l₁ ω : ZMod (p ^ n)), index_map_apply q l₂ ω] α

omit [Fact p.Prime] in
private theorem three_term_equidistribution_and_pairing {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω) (v : Fin 3) :
    proper_analytic_action_data (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) ∧
      probabilistic_independence_bounds.measurable_wrt (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (fun ω α => E α ω) := by
  have u := probabilistic_independence_bounds.indep_pi_iff.1 hE
  fin_cases v
  · exact ⟨u.1 0, fun ω ω' e => congrFun e 0⟩
  · exact ⟨(probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.1 (equidistribution_zeta_properties.pairwise_indep_sum (equidistribution_zeta_properties.equidistributed_pair_iff.1 hE))).1,
      fun ω ω' e => by
        have e₀ : E 0 ω = E 0 ω' := congrFun e 0
        have e₁ : E 1 ω = E 1 ω' := congrFun e 1
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e₀, e₁]⟩
  · exact ⟨u.1 1, fun ω ω' e => congrFun e 1⟩

omit [Fact p.Prime] in
private theorem add_group_shift_preserves_property {E : Fin 2 → saturation_set → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : proper_analytic_action_data fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂))) :
    (proper_analytic_action_data fun ω α => shift E q l₁ l₂ α ω) ∧
      Indep (fun ω α => shift E q l₁ l₂ α ω) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)) :=
  hi.apply_equiv_x hE fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]

omit [Fact p.Prime] in
private theorem nonvanishing_shift_exists {E : Fin 2 → saturation_set → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : proper_analytic_action_data fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂))) :
    ∃ g : exists_renaming_subgroup, (∀ α, loc_action g (E α) = shift E q l₁ l₂ α) ∧
      loc_action g (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)) = probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂) := by
  obtain ⟨g, h₁, h₂⟩ := probabilistic_independence_bounds.exists_adjusted_element hE hi fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun h₁ ω) α, h₂⟩

private theorem zeta_diamond_sum_equals_two_n_kappa (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂))) :
    normed_smul_metric_space.fin_sum_inclusion (zeta ζ (E 0)) (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) = 2 * (n * κ) := by
  have e := inner_product_orthogonal_decomposition h hE hi (zero_satisfies_equidistribution_zeta_properties _) (scaled_Z_satisfies (3 / 2 * l) (pair_is_localized q l₁ l₂))
    (extend_nnreal_function n (Pi.single 0 1)) (extend_nnreal_function n ![2, 1])
  rw [normed_smul_metric_space.op_zero_right, normed_smul_metric_space.zero_cone_shift_subtraction_properties, add_zero, inner_product_zeta_E_formula h hE, zeta_E_single_eq_zeta h hE] at e
  rw [reduction_measure_minkowski_constructions,
    as_zeta_eval (ζ := ζ) E, e]
  simp [Fin.sum_univ_two]

private theorem generalized_diamond_sum_bound (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
    {Δ : Type} {A : saturation_set → ZMod (p ^ n)} {Z : saturation_set → Δ} (hA : proper_analytic_action_data A) (h_free_eval : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.pair_height_add A Z)) (c : ℝ≥0) :
    normed_smul_metric_space.fin_sum_inclusion (zeta ζ fun ω => A ω + E 0 ω) (zeta_eval_pair ζ E ⊞₂ scaled_ker_projection W c (probabilistic_independence_bounds.pair_height_add A Z)) ≤ c * (n * κ₁) := by
  have u0 : proper_analytic_action_data (E 0) := (probabilistic_independence_bounds.indep_pi_iff.1 hE).1 0
  have i0 : Indep A (E 0) := (hi.mono (fun ω ω' e => congrFun e 0) (probabilistic_independence_bounds.independent_family_measure.array_satisfies_property_with_shift A Z)).symm
  have apply_equiv_x := zeta_additive_convolution h (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, u0, i0⟩)
  have h_loc_shifted_pair : probabilistic_independence_bounds.Loc (probabilistic_independence_bounds.pair_height_add A Z) := hA.1.pair_height_add h_free_eval.2.1
  have theta_composed_with_alpha := zeta_independent_of_z h hA (probabilistic_independence_bounds.independent_family_measure.array_satisfies_property_with_shift A Z)
  have fL := scaled_Z_satisfies (W := W) c h_loc_shifted_pair
  have both := inner_product_orthogonal_decomposition h hE hi theta_composed_with_alpha fL (extend_nnreal_function n (Pi.single 0 1)) (extend_nnreal_function n ![2, 1])
  have one := inner_product_orthogonal_decomposition h hE hi (zero_satisfies_equidistribution_zeta_properties _) fL (extend_nnreal_function n (Pi.single 0 1)) (extend_nnreal_function n ![2, 1])
  rw [zeta_E_single_eq_zeta h hE, ← as_zeta_eval (ζ := ζ) E, zeta_entropy_identity h hA h_free_eval] at both
  rw [zeta_E_single_eq_zeta h hE, ← as_zeta_eval (ζ := ζ) E, normed_smul_metric_space.op_zero_right, normed_smul_metric_space.zero_cone_shift_subtraction_properties, add_zero] at one
  have sup := normed_smul_metric_space.additive_pairing (zeta_eval_pair ζ E ⊞₂ scaled_ker_projection W c (probabilistic_independence_bounds.pair_height_add A Z)) (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0))
  rw [apply_equiv_x, normed_smul_metric_space.op_commutativity (zeta ζ A), normed_smul_metric_space.hermitian_trace_form_symmetric _ (zeta ζ (E 0) ⊞₂ _), both,
    normed_smul_metric_space.hermitian_trace_form_symmetric _ (zeta ζ (E 0)), one, normed_smul_metric_space.hermitian_trace_form_symmetric] at sup
  linarith

omit [NeZero p] in
private theorem distance_sum_bound_measure_minkowski_constructions {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v)) (z v ⊞₂ shifted_value W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have reindex_valuation : ∀ v, dist (z v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v)) (z v ⊞₂ shifted_value W l q l₁ l₂ v) ≤
      dist (scaled_ker_projection W l (three_point_config q l₁ l₂ v)) (scaled_ker_projection W l (triple_index_function q l₁ l₂ v)) := fun v => by
    rw [eval_commutes_with_reduction_measure_minkowski_constructions]
    simpa using normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (z v) (scaled_ker_projection W l (three_point_config q l₁ l₂ v)) (z v) (scaled_ker_projection W l (triple_index_function q l₁ l₂ v))
  have h_index_sum_local : probabilistic_independence_bounds.Loc (fun ω => index_map_apply q l₁ ω + index_map_apply q l₂ ω) := (pair_is_localized q l₁ l₂).pair_relation_base (three_point_pairing_property 1)
  have h_mod_comp : probabilistic_independence_bounds.Loc fun ω => (index_map_apply q l₁ ω + index_map_apply q l₂ ω) % q := h_index_sum_local.comp (· % q)
  have h_lift_preserves_pair : probabilistic_independence_bounds.H (probabilistic_independence_bounds.pair_height_add (fun ω => index_map_apply q l₁ ω + index_map_apply q l₂ ω) fun ω => (index_map_apply q l₁ ω + index_map_apply q l₂ ω) % q) =
      probabilistic_independence_bounds.H (fun ω => index_map_apply q l₁ ω + index_map_apply q l₂ ω) :=
    le_antisymm (probabilistic_independence_bounds.entropy_deterministic_map h_index_sum_local fun _ _ e => by simp only [probabilistic_independence_bounds.pair_height_add, e])
      (probabilistic_independence_bounds.entropy_deterministic_map (h_index_sum_local.pair_height_add h_mod_comp) (probabilistic_independence_bounds.independent_family_measure.array_satisfies_property_with_shift _ _))
  have carry := equidistribution_zeta_properties.entropy_mod_reduction_bound_equidistribution_zeta_properties_3 h_index_sum_local (q := q) fun ω => by
    have := equidistribution_zeta_properties.index_map_apply_bounded_by_q hq l₁ ω; have := equidistribution_zeta_properties.index_map_apply_bounded_by_q hq l₂ ω; omega
  have mid : dist (scaled_ker_projection W l fun ω => index_map_apply q l₁ ω + index_map_apply q l₂ ω) (scaled_ker_projection W l fun ω => (index_map_apply q l₁ ω + index_map_apply q l₂ ω) % q) ≤
      l * √(Real.log 2) := by
    refine (dist_scaled_configurations_bound W l h_index_sum_local h_mod_comp).trans ?_
    rw [h_lift_preserves_pair, sub_self, Real.sqrt_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt carry) l.2
  rw [Fin.sum_univ_three]
  have e0 := reindex_valuation 0
  have e1 := reindex_valuation 1
  have e2 := reindex_valuation 2
  simp only [three_point_config, triple_index_function, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dist_self] at e0 e1 e2 ⊢
  linarith [e1.trans mid]

private theorem group_element_fixes_diamond_sum (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂))) {g : exists_renaming_subgroup}
    (hg : ∀ α, loc_action g (E α) = shift E q l₁ l₂ α)
    (hW : loc_action g (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)) = probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)) (v : Fin 3) :
    g • (zeta_eval_triple ζ E v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v)) = zeta_eval_triple ζ E v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v) := by
  obtain ⟨hu, hf⟩ := three_term_equidistribution_and_pairing hE v
  have equiv_fixes_S_elements : loc_action g (three_point_config q l₁ l₂ v) = three_point_config q l₁ l₂ v := funext fun ω =>
    three_point_pairing_property v _ _ (congrFun hW ω)
  have h_index_sum_local := (pair_is_localized q l₁ l₂).pair_relation_base (three_point_pairing_property (q := q) (l₁ := l₁) (l₂ := l₂) v)
  have ind : Indep (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (three_point_config q l₁ l₂ v) := hi.mono hf (three_point_pairing_property v)
  have exists_structure_with_range_property : loc_action g (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) =
      fun ω => ![E 0, fun ω => E 0 ω + E 1 ω, E 1] v ω + (three_point_config q l₁ l₂ v ω : ZMod (p ^ n)) := by
    have h0 := hg 0
    have h1 := hg 1
    funext ω
    have a0 := congrFun h0 ω
    have a1 := congrFun h1 ω
    simp only [loc_action, Function.comp_apply, shift] at a0 a1
    fin_cases v <;> simp [three_point_config, a0, a1]
    ring
  have evaluate_over_D : ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] v =
      zeta ζ (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) := by fin_cases v <;> rfl
  rw [probabilistic_independence_bounds.smul_add_distributive, zeta_expansion_three_term, equiv_pair_smul_commute W g l h_index_sum_local, equiv_fixes_S_elements, evaluate_over_D, zeta_equivariance h hu g, exists_structure_with_range_property]
  exact zeta_shift_invariance h hu ind fun s : ℕ => (s : ZMod (p ^ n))

private theorem shifted_zeta_distance_bound (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂))) {δ : ℝ}
    (hδ : dist (mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ shifted_value W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ δ) :
    dist (zeta_eval_pair ζ (shift E q l₁ l₂) ⊞₂ combined_index_element W l q l₁ l₂) (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := nonvanishing_shift_exists hE hi
  have Z_satisfies_relation : dist (mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ δ + l * √(Real.log 2) := by
    have minimizer_stability := (lipschitz_and_norm_bound_measure_minkowski_constructions_3 W.mass p injective_of_embedding (fun v => zeta_eval_triple ζ E v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v))
      (fun v => zeta_eval_triple ζ E v ⊞₂ shifted_value W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p))).1.trans
      (distance_sum_bound_measure_minkowski_constructions hq (zeta_eval_triple ζ E))
    linarith [dist_triangle
      (mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ shifted_value W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂)]
  have h_lift_invariant : g • mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) =
      mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) := by
    rw [equivariant_map_commutes_with_smul_measure_minkowski_constructions p W g injective_of_embedding]
    congr 1
    funext v
    exact group_element_fixes_diamond_sum h hE hi hg hW v
  have smul_zeta_eval_pair_eq : g • (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) = zeta_eval_pair ζ (shift E q l₁ l₂) ⊞₂ combined_index_element W l q l₁ l₂ := by
    rw [probabilistic_independence_bounds.smul_add_distributive, as_zeta_eval (ζ := ζ) E, h.r_equivariance_under_sl2z E _ g hE,
      show (fun α => loc_action g (E α)) = shift E q l₁ l₂ from funext hg,
      ← as_zeta_eval (ζ := ζ) (shift E q l₁ l₂), reduction_measure_minkowski_constructions,
      equiv_pair_smul_commute W g _ (pair_is_localized q l₁ l₂), hW]
  rw [← smul_zeta_eval_pair_eq]
  have three_way_shifted_sum := dist_triangle (g • (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂))
    (g • mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
    (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂)
  rw [_root_.dist_smul, h_lift_invariant] at three_way_shifted_sum
  linarith [dist_comm (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂)
    (mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ scaled_ker_projection W l (three_point_config q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))]

private theorem range_ncard_bound {Z : saturation_set → ℕ × ℕ} {q : ℕ} (h : ∀ ω, (Z ω).1 < q ∧ (Z ω).2 < q) :
    (Set.range Z).ncard ≤ q * q := by
  have sub : Set.range Z ⊆ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro _ ⟨ω, rfl⟩
    simp [h ω]
  calc (Set.range Z).ncard ≤ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).ncard :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = q * q := by rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range]

private theorem bin_entropy_linear_bound_measure_minkowski_constructions {π ε a : ℝ} {q : ℕ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε' : ε ≤ 1 / 2) (ha : 0 ≤ a)
    (hab : a ≤ 3 * Real.log q) : Real.binEntropy π + π * a ≤ Real.binEntropy ε + 3 * ε * Real.log q := by
  linarith [equidistribution_zeta_properties.bin_entropy_linear_bound_equidistribution_zeta_properties_3 h0 h hε' ha hab]

private theorem zeta_shift_upper_bound (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)))
    {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    normed_smul_metric_space.fin_sum_inclusion (zeta ζ (shift E q l₁ l₂ 0)) (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have scaling_factor_positive_cone_pullback_descent : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have p_adic_torus_element_property_idempotent_eigenvalue_bounds : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have Npos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hN : p ^ n ≤ q := by
    have : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; nlinarith
    exact_mod_cast this
  have h_div_le : ((p ^ n : ℕ) : ℝ) / q ≤ ε := by rw [div_le_iff₀ scaling_factor_positive_cone_pullback_descent]; push_cast; linarith
  obtain ⟨Y, frobenius_power_eq, hA, h_free_eval, h_winding_integral, hpr⟩ := equidistribution_zeta_properties.exists_modular_approximation_equidistribution_zeta_properties (N := p ^ n) hq hl hN hi
  have product_preserves_finite_family := hpr.trans h_div_le
  have h_pair_localized := pair_is_localized q l₁ l₂
  have loc_y : probabilistic_independence_bounds.Loc (probabilistic_independence_bounds.pair_height_add Y (index_map_apply q l₂)) := h_winding_integral.2.1
  have hi' : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.pair_height_add (fun ω => (Y ω : ZMod (p ^ n)))
      (probabilistic_independence_bounds.pair_height_add (fun ω => Y ω / p ^ n) (index_map_apply q l₂))) :=
    h_winding_integral.mono (probabilistic_independence_bounds.independent_family_measure.Z_independent_of_itself _) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
  have cc : ((3 / 2 * l : ℝ≥0) : ℝ) = 3 / 2 * (l : ℝ) := by push_cast; ring
  have exact := generalized_diamond_sum_bound h hE hA h_free_eval hi' (3 / 2 * l)
  rw [cc] at exact
  have u0 : proper_analytic_action_data (E 0) := (probabilistic_independence_bounds.indep_pi_iff.1 hE).1 0
  have us : proper_analytic_action_data (shift E q l₁ l₂ 0) := (probabilistic_independence_bounds.indep_pi_iff.1 (add_group_shift_preserves_property hE hi).1).1 0
  have i0 : Indep (fun ω => (Y ω : ZMod (p ^ n))) (E 0) :=
    (hi'.mono (fun _ _ e => congrFun e 0) (probabilistic_independence_bounds.independent_family_measure.array_satisfies_property_with_shift _ _)).symm
  have h_sieve_projection : proper_analytic_action_data fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω :=
    (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.1 (equidistribution_zeta_properties.pairwise_indep_sum (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, u0, i0⟩))).1
  set B := Real.binEntropy ε + 3 * ε * Real.log q with hB
  have d₁ : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * √B := by
    refine (zeta_distance_bound h us h_sieve_projection).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    have e : (fun ω => shift E q l₁ l₂ 0 ω - ((Y ω : ZMod (p ^ n)) + E 0 ω)) =
        fun ω => ((index_map_apply q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) := by
      funext ω
      simp only [shift, Matrix.cons_val_zero]
      ring
    have immersion_set_is_measurable : probabilistic_independence_bounds.Loc fun ω => ((index_map_apply q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) :=
      (h_pair_localized.pair_height_add loc_y).comp fun x => ((x.1.1 : ℕ) : ZMod (p ^ n)) - (x.2.1 : ZMod (p ^ n))
    have diag_combine : (probabilistic_independence_bounds.probability_x fun ω => ((index_map_apply q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) ≠ 0) ≤ ε :=
      (equidistribution_zeta_properties.density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero heq => kernel_nonzero (by rw [heq, sub_self])).trans product_preserves_finite_family
    rw [e]
    refine (probabilistic_independence_bounds.entropy_bound_by_cardinality immersion_set_is_measurable 0).trans (bin_entropy_linear_bound_measure_minkowski_constructions (equidistribution_zeta_properties.density_nonneg_equidistribution_zeta_properties_3 _) diag_combine hε' ?_ ?_)
    · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    · rw [ZMod.card]
      have : Real.log ((p ^ n : ℕ) : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast Nat.pos_of_neZero _)
        (by exact_mod_cast hN)
      linarith

  have zeta_eval_sq_id := squared_bound_measure_minkowski_constructions h hE
  have h_nonneg_n_kappa : 0 ≤ (n : ℝ) * κ := by nlinarith [sq_nonneg (normed_smul_metric_space.p_adic_norm_formula (zeta_eval_pair ζ E))]
  have product_sum_eval := (construction_squared_norm_and_inner_product W l hq hl).1
  have h_height_bound_13 := Real.sq_sqrt h_nonneg_n_kappa
  have sq := Real.sq_sqrt p_adic_torus_element_property_idempotent_eigenvalue_bounds
  have prime_count_in_interval : normed_smul_metric_space.p_adic_norm_formula (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have three_way_shifted_sum : normed_smul_metric_space.p_adic_norm_formula (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ normed_smul_metric_space.p_adic_norm_formula (zeta_eval_pair ζ E) + normed_smul_metric_space.p_adic_norm_formula (combined_index_element W l q l₁ l₂) := by
      have := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (zeta_eval_pair ζ E) (combined_index_element W l q l₁ l₂) 0 0
      rwa [normed_smul_metric_space.op_zero_right] at this
    have a : normed_smul_metric_space.p_adic_norm_formula (zeta_eval_pair ζ E) ≤ 3 * √(n * κ) := by
      refine (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 ?_
      rw [zeta_eval_sq_id, mul_pow, h_height_bound_13]
      linarith
    have b : normed_smul_metric_space.p_adic_norm_formula (combined_index_element W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := by
      refine (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 ?_
      rw [product_sum_eval, mul_pow, mul_pow, sq]
      have X := mul_nonneg (sq_nonneg (l : ℝ)) p_adic_torus_element_property_idempotent_eigenvalue_bounds
      linarith
    linarith
  have h_approx_conv_3 : scaled_ker_projection W (3 / 2 * l) (probabilistic_independence_bounds.pair_height_add (fun ω => (Y ω : ZMod (p ^ n)))
      (probabilistic_independence_bounds.pair_height_add (fun ω => Y ω / p ^ n) (index_map_apply q l₂))) = scaled_ker_projection W (3 / 2 * l) (probabilistic_independence_bounds.pair_height_add Y (index_map_apply q l₂)) := by
    unfold scaled_ker_projection
    refine congrArg _ (probabilistic_independence_bounds.W_eq_of_mutual_equiv (fun ω ω' e => ?_) fun ω ω' e => ?_)
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₂
      have v : ((Y ω : ℕ) : ZMod (p ^ n)).val = ((Y ω' : ℕ) : ZMod (p ^ n)).val := congrArg ZMod.val e₁
      simp only [ZMod.val_natCast] at v
      simp only [probabilistic_independence_bounds.pair_height_add, Prod.mk.injEq]
      have e₅ : Y ω / p ^ n = Y ω' / p ^ n := e₃
      exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), ← Nat.div_add_mod (Y ω') (p ^ n), e₅, v], e₄⟩
  have h_prob_neq : (probabilistic_independence_bounds.probability_x fun ω => probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂) ω ≠ probabilistic_independence_bounds.pair_height_add Y (index_map_apply q l₂) ω) ≤ ε :=
    (equidistribution_zeta_properties.density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero heq => kernel_nonzero (by simp [probabilistic_independence_bounds.pair_height_add, heq])).trans product_preserves_finite_family
  have h_prob_neq_bound_2 : (probabilistic_independence_bounds.probability_x fun ω => probabilistic_independence_bounds.pair_height_add Y (index_map_apply q l₂) ω ≠ probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂) ω) ≤ ε :=
    (equidistribution_zeta_properties.density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero heq => kernel_nonzero (by simp [probabilistic_independence_bounds.pair_height_add, heq])).trans product_preserves_finite_family
  have lq : Real.log ((q * q : ℕ) : ℝ) ≤ 3 * Real.log q := by
    push_cast
    rw [Real.log_mul scaling_factor_positive_cone_pullback_descent.ne' scaling_factor_positive_cone_pullback_descent.ne']
    linarith
  have log_house_bound : 0 ≤ Real.log ((q * q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
  have action_on_decomposition := range_ncard_bound (Z := probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)) fun ω =>
    ⟨equidistribution_zeta_properties.index_map_apply_bounded_by_q hq l₁ ω, equidistribution_zeta_properties.index_map_apply_bounded_by_q hq l₂ ω⟩
  have root_threshold := range_ncard_bound (Z := probabilistic_independence_bounds.pair_height_add Y (index_map_apply q l₂)) fun ω => ⟨frobenius_power_eq ω, equidistribution_zeta_properties.index_map_apply_bounded_by_q hq l₂ ω⟩
  have swap : probabilistic_independence_bounds.H (probabilistic_independence_bounds.pair_height_add (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)) (probabilistic_independence_bounds.pair_height_add Y (index_map_apply q l₂))) =
      probabilistic_independence_bounds.H (probabilistic_independence_bounds.pair_height_add (probabilistic_independence_bounds.pair_height_add Y (index_map_apply q l₂)) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂))) :=
    le_antisymm (probabilistic_independence_bounds.entropy_deterministic_map (loc_y.pair_height_add h_pair_localized) fun _ _ e => by
        simp only [probabilistic_independence_bounds.pair_height_add] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
      (probabilistic_independence_bounds.entropy_deterministic_map (h_pair_localized.pair_height_add loc_y) fun _ _ e => by
        simp only [probabilistic_independence_bounds.pair_height_add] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
  have t₁ := (probabilistic_independence_bounds.entropy_difference_bound_probabilistic_independence_bounds h_pair_localized loc_y action_on_decomposition).trans (bin_entropy_linear_bound_measure_minkowski_constructions (equidistribution_zeta_properties.density_nonneg_equidistribution_zeta_properties_3 _) h_prob_neq hε' log_house_bound lq)
  have t₂ := (probabilistic_independence_bounds.entropy_difference_bound_probabilistic_independence_bounds loc_y h_pair_localized root_threshold).trans (bin_entropy_linear_bound_measure_minkowski_constructions (equidistribution_zeta_properties.density_nonneg_equidistribution_zeta_properties_3 _) h_prob_neq_bound_2 hε' log_house_bound lq)
  rw [← swap] at t₂
  have weight_condition_commute_frobenius : dist (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂)
      (zeta_eval_pair ζ E ⊞₂ scaled_ker_projection W (3 / 2 * l) (probabilistic_independence_bounds.pair_height_add (fun ω => (Y ω : ZMod (p ^ n)))
      (probabilistic_independence_bounds.pair_height_add (fun ω => Y ω / p ^ n) (index_map_apply q l₂)))) ≤ 3 * l * √B := by
    refine (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
    rw [dist_self, zero_add, h_approx_conv_3, reduction_measure_minkowski_constructions]
    refine (dist_scaled_configurations_bound W _ h_pair_localized loc_y).trans ?_
    rw [cc]
    have s₁ := Real.sqrt_le_sqrt t₁
    have s₂ := Real.sqrt_le_sqrt t₂
    have : (0 : ℝ) ≤ 3 / 2 * l := by positivity
    calc 3 / 2 * (l : ℝ) * (_ + _) ≤ 3 / 2 * l * (√B + √B) := mul_le_mul_of_nonneg_left (add_le_add s₁ s₂) this
      _ = 3 * l * √B := by ring
  have q₁ := normed_smul_metric_space.inner_mixed_difference_bound (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
    (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) 0
  have q₂ := normed_smul_metric_space.inner_mixed_difference_bound (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂)
    (zeta_eval_pair ζ E ⊞₂ scaled_ker_projection W (3 / 2 * l) (probabilistic_independence_bounds.pair_height_add (fun ω => (Y ω : ZMod (p ^ n)))
      (probabilistic_independence_bounds.pair_height_add (fun ω => Y ω / p ^ n) (index_map_apply q l₂))))
  simp only [normed_smul_metric_space.inner_zero_right_normed_cone_structure_3, normed_smul_metric_space.zero_cone_shift_subtraction_properties, sub_zero, add_zero] at q₁ q₂
  have iterate_99 : dist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 = √(n * κ) := norm_zeta_E_eq_sqrt_n_kappa h h_sieve_projection
  rw [iterate_99] at q₂
  have m₁ := mul_le_mul d₁ prime_count_in_interval (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (by positivity)
  have m₂ := mul_le_mul_of_nonneg_left weight_condition_commute_frobenius (Real.sqrt_nonneg (n * κ))
  have e₁ : 0 ≤ (l : ℝ) * √B * √(n * κ) := by positivity
  have e₂ : 0 ≤ (l : ℝ) * √B * (l * √(Real.log q)) := by positivity
  have hd : dist (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) 0 = normed_smul_metric_space.p_adic_norm_formula (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) := rfl
  rw [hd] at q₁
  have f₁ : normed_smul_metric_space.fin_sum_inclusion (zeta ζ (shift E q l₁ l₂ 0)) (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) := by
    linarith
  have f₂ : 4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) ≤
      30 * l * √B * (√(n * κ) + l * √(Real.log q)) := by
    ring_nf
    ring_nf at e₁ e₂
    linarith
  linarith

theorem main_lower_bound_on_zeta_gap (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.pair_height_add (index_map_apply q l₁) (index_map_apply q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ shifted_value W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hs, his⟩ := add_group_shift_preserves_property hE hi
  have lower := zeta_diamond_sum_equals_two_n_kappa h hs his
  have upper := zeta_shift_upper_bound h hE hq hl hi hε hε'
  have four := shifted_zeta_distance_bound h hE hq hi hδ
  have product_upper_set := normed_smul_metric_space.inner_mixed_difference_bound (zeta ζ (shift E q l₁ l₂ 0)) 0 (zeta_eval_pair ζ (shift E q l₁ l₂) ⊞₂ combined_index_element W l q l₁ l₂)
    (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂)
  simp only [normed_smul_metric_space.zero_cone_shift_subtraction_properties, sub_zero, add_zero] at product_upper_set
  have iterate_99 : dist (zeta ζ (shift E q l₁ l₂ 0)) 0 = √(n * κ) := norm_zeta_E_eq_sqrt_n_kappa h ((probabilistic_independence_bounds.indep_pi_iff.1 hs).1 0)
  rw [iterate_99] at product_upper_set
  have m := mul_le_mul_of_nonneg_left four (Real.sqrt_nonneg (n * κ))
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions
