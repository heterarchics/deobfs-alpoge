module

public import Proofs.equidistribution_independence_4

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (pythagorean_indep_families exists_adjusted_element projection_ignores_independent_summand)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms (predicate_closed_under_addition_sieve_projection_bounds transfer_distance_bound_to_new_variable)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space

variable {Γ Δ Θ : Type}

theorem indep_pair_transitivity {Γ' : Type} {A : saturation_set → Γ} {B : saturation_set → Δ} {Z : saturation_set → Γ'} (hA : measurable_wrt A Z)
    (hB : measurable_wrt B Z) : measurable_wrt (pair_height_add A B) Z :=
  fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem indep_rearrangement_equidistribution_approximation {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {A : saturation_set → Γ}
    {B : saturation_set → Δ} {Z : saturation_set → Θ} (hA : Indep A (pair_height_add B Z)) (hB : Indep B Z) {a b y d : W.M.F}
    (le_add_dup : is_nonpositive_on_special_set a) (fa : stabilizer_of_coloring A a) (nb : is_nonpositive_on_special_set b) (fb : stabilizer_of_coloring B b) (successor_x : stabilizer_of_coloring Z y) (fd : stabilizer_of_coloring Z d) :
    (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have hAB : Indep A B := hA.mono Z_independent_of_itself fun _ _ e => (Prod.mk.inj e).1
  exact (pythagorean_indep_families (hA.shift_associativity hB).1 le_add_dup nb ((indep_box_projection_eq hAB le_add_dup fa fb).2 nb)
    (fa.mono fun _ _ e => (Prod.mk.inj e).1) (fb.mono fun _ _ e => (Prod.mk.inj e).2) successor_x
    fd).2.2.symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : flat_sequence W n lam η} {j : ℕ} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

abbrev epsilon_lift (T : flat_sequence W n lam η) (j : ℕ) (E₁ E₂ : saturation_set → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (height_inv_real_le_two E₁ E₂ s) ⊞₂ epsilon_bound_v2 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem combined_seq_properties {Z : saturation_set → Θ} (h₁ : proper_analytic_action_data E₁) (hi : Indep E₁ (pair_height_add E₂ Z)) (s : ℤ) :
    proper_analytic_action_data (height_inv_real_le_two E₁ E₂ s) ∧ Indep (height_inv_real_le_two E₁ E₂ s) (pair_height_add E₂ Z) :=
  hi.apply_equiv_x h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem uniformity_scaled_pair (h : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : ℤ) : proper_analytic_action_data (pair_height_add (height_inv_real_le_two E₁ E₂ s) E₂) :=
  independent_family_measure.equiv_preserves_valid_config h
    { toFun := fun x => (x.1 + (s : ZMod (p ^ n)) * x.2, x.2)
      invFun := fun x => (x.1 - (s : ZMod (p ^ n)) * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

theorem scaled_element_in_range (hj : j < n) (h : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : ℤ) :
    is_nonpositive_on_special_set (epsilon_lift T j E₁ E₂ s) ∧ stabilizer_of_coloring (pair_height_add E₁ E₂) (epsilon_lift T j E₁ E₂ s) := by
  obtain ⟨hL, h₂, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair h s)
  have scale_integer_matrix := (T.h_eqv_measurable j hj).eqv.span_implies hL
  have constraint_function := measurable_smul_closed ((T.G_satisfies_property j hj.le).eqv.span_implies h₂) (epsilon_bound_v2 η lam)
  refine ⟨(indep_box_projection_eq hi ((T.h_eqv_measurable j hj).valid_implies_well_formed _ hL) scale_integer_matrix constraint_function).2 (((T.G_satisfies_property j hj.le).valid_implies_well_formed _ h₂).smul _),
    predicate_closed_under_addition_sieve_projection_bounds (scale_integer_matrix.mono fun _ _ e => ?_) (constraint_function.mono fun _ _ e => (Prod.mk.inj e).2)⟩
  simp only [height_inv_real_le_two, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (saturation_set → ZMod q) → W.M.F} {X : saturation_set → ZMod q} {Z : saturation_set → Θ}

abbrev lift_zmod_equidistribution_approximation (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem dist_bound_under_translation_equidistribution_approximation_3 (hj : j < n) (h : approx_condition_A T j δ yo) (hX : proper_analytic_action_data X) (hi : Indep X Z)
    {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) (lift_to_zmod_p_pow : measurable_wrt E Z) (h₁ : proper_analytic_action_data E₁) (h₂ : proper_analytic_action_data E₂)
    (i₁ : Indep E₁ (pair_height_add E₂ (pair_height_add X Z))) (i₂ : Indep E₂ (pair_height_add X Z)) {g : equiv_relabeling_as_monodromy_matrix}
    (g₁ : loc_action g E₁ = fun ω => E₁ ω + lift_zmod_equidistribution_approximation p n (X ω))
    (g₂ : loc_action g E₂ = fun ω => E₂ ω + E ω) (seq_toM : loc_action g (pair_height_add X Z) = pair_height_add X Z) (s : ℤ) (f : Θ → ℤ)
    {τ κ : ℝ}
    (wrap : probability_x (fun ω => lift_zmod_equidistribution_approximation p n (X ω) + s * E ω ≠ lift_zmod_equidistribution_approximation p n (coprimality_of_Z_up X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', proper_analytic_action_data L → proper_analytic_action_data L' → probability_x (fun ω => L ω ≠ L' ω) ≤ τ →
      dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (epsilon_lift T j E₁ E₂ s ⊞₂ (yo (coprimality_of_Z_up X fun ω => f (Z ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E)))
      (epsilon_lift T j E₁ E₂ s ⊞₂ (yo (coprimality_of_Z_up X fun ω => f (Z ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E)) ≤ δ + κ := by
  set V := coprimality_of_Z_up X fun ω => f (Z ω)
  set L := height_inv_real_le_two E₁ E₂ s
  set L' : saturation_set → ZMod (p ^ n) := fun ω => L ω + lift_zmod_equidistribution_approximation p n (V ω)
  set c := epsilon_bound_v2 η lam
  have hq := T.h_eqv_measurable j hj
  have hG := T.G_satisfies_property j hj.le
  have h_measurable_13 : measurable_wrt E (pair_height_add X Z) := fun _ _ e => lift_to_zmod_p_pow _ _ (Prod.mk.inj e).2
  obtain ⟨hL, iL⟩ := combined_seq_properties (s := s) h₁ i₁
  obtain ⟨hV, -⟩ := linear_combination_preserves_independence_equidistribution_approximation hX hi f
  have perm_invariant_family_pointwise := (h.eqv.span_implies hV).mono (shifted_sequence_satisfies_property f)
  have h_cond_set_closed := measurable_smul_closed ((hG.eqv.span_implies hE).mono h_measurable_13) c
  have indep_proof : Indep L V := iL.mono Z_independent_of_itself fun _ _ e => shifted_sequence_satisfies_property f _ _ (Prod.mk.inj e).2
  have Z_satisfies_relation : dist (T.q j (loc_action g L)) (T.q j L') ≤ κ := by
    obtain ⟨hL', -⟩ := indep_proof.apply_equiv_x hL fun v => Equiv.addRight (lift_zmod_equidistribution_approximation p n v)
    refine mod _ _ (hL.loc_action g) hL' (le_of_eq_of_le (congrArg probability_x (funext fun ω => propext ?_)) wrap)
    rw [show loc_action g L = height_inv_real_le_two (loc_action g E₁) (loc_action g E₂) s from rfl, g₁, g₂]
    simp only [L', L, height_inv_real_le_two]
    exact not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [epsilon_lift, smul_add_distributive, smul_add_distributive, smul_add_distributive, perm_invariant_family_pointwise g seq_toM, h_cond_set_closed g seq_toM, hq.eqv g L hL, smul_comm, hG.eqv g E₂ h₂,
    indep_rearrangement_equidistribution_approximation (seq_toM ▸ iL.loc_action g) (seq_toM ▸ i₂.loc_action g) (hq.valid_implies_well_formed _ (hL.loc_action g)) (hq.eqv.span_implies (hL.loc_action g))
      ((hG.valid_implies_well_formed _ (h₂.loc_action g)).smul c) (measurable_smul_closed (hG.eqv.span_implies (h₂.loc_action g)) c) perm_invariant_family_pointwise h_cond_set_closed,
    indep_rearrangement_equidistribution_approximation iL i₂ (hq.valid_implies_well_formed _ hL) (hq.eqv.span_implies hL) ((hG.valid_implies_well_formed _ h₂).smul c)
      (measurable_smul_closed (hG.eqv.span_implies h₂) c) perm_invariant_family_pointwise h_cond_set_closed, g₂,
    (T.h_le_refl j hj.le).smul c E₂ E (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h₂, hE, i₂.mono Z_independent_of_itself h_measurable_13⟩)]
  refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  linarith [dist_triangle (T.q j (loc_action g L) ⊞₂ yo V) (T.q j L' ⊞₂ yo V) (T.q j L ⊞₂ yo V),
    shift_preserves_distance_orthogonal_shift_algebra (T.q j (loc_action g L)) (yo V) (T.q j L') (yo V), dist_self (yo V), h.bounded_of_succ V hV L hL indep_proof]

omit [NeZero q] in
theorem dist_bound_shift_comparison (hj : j < n) (h₁ : proper_analytic_action_data E₁) (h₂ : proper_analytic_action_data E₂)
    (i₁ : Indep E₁ (pair_height_add E₂ (pair_height_add X Z))) (i₂ : Indep E₂ (pair_height_add X Z)) {g : equiv_relabeling_as_monodromy_matrix}
    (g₁ : loc_action g E₁ = fun ω => E₁ ω + lift_zmod_equidistribution_approximation p n (X ω))
    (variable_inl : loc_action g X = X) {u : W.M.F} (hu : stabilizer_of_coloring (pair_height_add X Z) u) :
    dist (T.q j (fun ω => E₁ ω + lift_zmod_equidistribution_approximation p n (X ω)) ⊞₂ preserves_truncation X u) (T.q j E₁ ⊞₂ preserves_truncation X u) ≤
      dist (g • (epsilon_lift T j E₁ E₂ 0 ⊞₂ u)) (epsilon_lift T j E₁ E₂ 0 ⊞₂ u) := by
  have hq := T.h_eqv_measurable j hj
  have hG := T.G_satisfies_property j hj.le
  have scale_integer_matrix := hq.eqv.span_implies h₁
  have constraint_function := measurable_smul_closed (hG.eqv.span_implies h₂) (epsilon_bound_v2 η lam)
  have stabilizer_shifted_pair : stabilizer_of_coloring (pair_height_add E₂ (pair_height_add X Z)) (epsilon_bound_v2 η lam • T.G j E₂) :=
    constraint_function.mono fun _ _ e => (Prod.mk.inj e).1
  have triple_y_one_one_y_inv : stabilizer_of_coloring (pair_height_add E₂ (pair_height_add X Z)) u := hu.mono fun _ _ e => (Prod.mk.inj e).2
  have p_adic_prime_nonzero : height_inv_real_le_two E₁ E₂ 0 = E₁ := funext fun ω => by simp [height_inv_real_le_two]
  have split : preserves_truncation (pair_height_add E₁ X) (epsilon_lift T j E₁ E₂ 0 ⊞₂ u) = T.q j E₁ ⊞₂ preserves_truncation X u := by
    rw [epsilon_lift, p_adic_prime_nonzero, ← (dist_add_indep_eq i₁ (hq.valid_implies_well_formed _ h₁) scale_integer_matrix stabilizer_shifted_pair triple_y_one_one_y_inv).2,
      projection_commutes_with_addition i₁ (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1) (hq.valid_implies_well_formed _ h₁) scale_integer_matrix
        (predicate_closed_under_addition_sieve_projection_bounds stabilizer_shifted_pair triple_y_one_one_y_inv),
      projection_ignores_independent_summand i₂ (fun _ _ e => (Prod.mk.inj e).1) ((hG.valid_implies_well_formed _ h₂).smul _) constraint_function hu]
  have shifted_power_bound : loc_action g (pair_height_add E₁ X) = pair_height_add (fun ω => E₁ ω + lift_zmod_equidistribution_approximation p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun variable_inl ω)
  have h_measurable_shifted_2 : measurable_wrt (pair_height_add E₁ X) (loc_action g (pair_height_add E₁ X)) := by
    rw [shifted_power_bound]; intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (by simpa only [e₂, add_left_inj] using e₁) e₂
  have back : measurable_wrt (loc_action g (pair_height_add E₁ X)) (pair_height_add E₁ X) := by rw [shifted_power_bound]; intro ω ω' e; simp_all
  have exists_structure_with_range_property := permutation_distance_nonincrease h_measurable_shifted_2 back (epsilon_lift T j E₁ E₂ 0 ⊞₂ u)
  rwa [split, smul_add_distributive, hq.eqv g E₁ h₁, g₁, holds_for_shifted X u g variable_inl] at exists_structure_with_range_property

theorem main_approximation_transfer_bound (hj : j < n) (h : approx_condition_A T j δ yo) (hX : proper_analytic_action_data X) (hi : Indep X Z)
    {ε : Θ → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ)
    (f : ι → Θ → ℤ) {y : W.M.F}
    {L : term_znkbkc W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i)
    {ϑ R τ τ' κ D : ℝ} {u : W.M.F} (hu : stabilizer_of_coloring (pair_height_add X Z) u)
    (hs : displacement_bound_condition L ν ϑ R τ D (pair_height_add X Z) (fun i => yo (coprimality_of_Z_up X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (epsilon_bound_v2 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, proper_analytic_action_data (pair_height_add E₁ E₂) → dist (epsilon_lift T j E₁ E₂ s) ((epsilon_lift T j E₁ E₂ s).is_rat_trunc a) ≤ τ)
    (base_structure_exists : ∀ E₁ E₂, proper_analytic_action_data (pair_height_add E₁ E₂) → ∃ χ : step_function_structure_entropy_decomposition_determinant L.S, step_function_threshold_probabilistic_independence_bounds χ R ∧ L.integrated_degree χ ≠ ∞ ∧
      ϑ * (L.integrated_degree χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.eval_at_point_integrated_degree_energy (s : AlgebraicClosure (ZMod p)) χ) (epsilon_lift T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, probability_x (fun ω => lift_zmod_equidistribution_approximation p n (X ω) + c i * ε (Z ω) ≠
      lift_zmod_equidistribution_approximation p n (coprimality_of_Z_up X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', proper_analytic_action_data L → proper_analytic_action_data L' → probability_x (fun ω => L ω ≠ L' ω) ≤ τ' →
      dist (T.q j L) (T.q j L') ≤ κ) (X' : saturation_set → ZMod q) (hX' : proper_analytic_action_data X') :
    approx_shift_invariance (δ + κ + 4 * τ + D) (T.q j) X' (lift_zmod_equidistribution_approximation p n) (transport_y_along_coloring X (preserves_truncation X u) X') := by
  obtain ⟨F, hF, residue_field_alg_inst⟩ := integer_module_rank_bound (ZMod (p ^ n) × ZMod (p ^ n)) (hX.1.pair_height_add hi.2.1)
  set F₁ : saturation_set → ZMod (p ^ n) := fun ω => (F ω).1
  set F₂ : saturation_set → ZMod (p ^ n) := fun ω => (F ω).2
  have hF' : proper_analytic_action_data (pair_height_add F₁ F₂) := hF
  have shifted_pair_indep : Indep (pair_height_add F₁ F₂) (pair_height_add X Z) := residue_field_alg_inst
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hF'
  have i₁ : Indep F₁ (pair_height_add F₂ (pair_height_add X Z)) := (shifted_pair_indep.symm.shift_associativity h₁₂).2.mono Z_independent_of_itself
    fun _ _ e => Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  have i₂ : Indep F₂ (pair_height_add X Z) := shifted_pair_indep.mono (fun _ _ e => (Prod.mk.inj e).2) Z_independent_of_itself
  obtain ⟨g, isomorphism_property_F, seq_toM⟩ := exists_adjusted_element hF' shifted_pair_indep fun v => Equiv.addRight (lift_zmod_equidistribution_approximation p n v.1, ε v.2)
  have g₁ : loc_action g F₁ = fun ω => F₁ ω + lift_zmod_equidistribution_approximation p n (X ω) :=
    funext fun ω => congrArg Prod.fst (congrFun isomorphism_property_F ω)
  have g₂ : loc_action g F₂ = fun ω => F₂ ω + ε (Z ω) := funext fun ω => congrArg Prod.snd (congrFun isomorphism_property_F ω)
  obtain ⟨χ, hχ, fin, dg, Z_satisfies_relation⟩ := base_structure_exists F₁ F₂ hF'
  set G := epsilon_bound_v2 η lam • T.G j fun ω => ε (Z ω)
  have move := hs F (fun i => epsilon_lift T j F₁ F₂ (c i)) (fun i => (epsilon_lift T j F₁ F₂ (c i)).is_rat_trunc a)
    (epsilon_lift T j F₁ F₂ 0) χ g (δ + κ + 4 * τ) hF residue_field_alg_inst
    (fun i => ⟨(scaled_element_in_range hj hF' _).1, (scaled_element_in_range hj hF' _).2, (trunc_satisfies_truncation_predicate a _).mono ha,
      by rw [dist_comm]; exact clip F₁ F₂ (c i) hF'⟩)
    (scaled_element_in_range hj hF' 0).1 (scaled_element_in_range hj hF' 0).2 hχ fin dg (fun i => by rw [hν]; exact Z_satisfies_relation (c i))
    (by have := Z_satisfies_relation 0; rwa [Int.cast_zero] at this) fun i => by
      beta_reduce
      set V := yo (coprimality_of_Z_up X fun ω => f i (Z ω))
      set x := epsilon_lift T j F₁ F₂ (c i)
      linarith [isometric_smul_dist_triangle g (x.is_rat_trunc a ⊞₂ (V ⊞₂ y)) (x ⊞₂ (V ⊞₂ G)), dist_self V,
        shift_preserves_distance_orthogonal_shift_algebra (x.is_rat_trunc a) (V ⊞₂ y) x (V ⊞₂ G), shift_preserves_distance_orthogonal_shift_algebra V y V G, dist_comm x (x.is_rat_trunc a),
        clip F₁ F₂ (c i) hF', dist_bound_under_translation_equidistribution_approximation_3 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂
          seq_toM (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := section_action_is_equiv_and_identity hX (holds_for_shifted X u)
  refine transfer_distance_bound_to_new_variable (T.h_eqv_measurable j hj).eqv eqv (E := F₁)
    (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h₁, hX, i₁.mono Z_independent_of_itself fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩)
    ?_ X' hX'
  rw [self]
  linarith [dist_bound_shift_comparison (T := T) hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) seq_toM) hu]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
