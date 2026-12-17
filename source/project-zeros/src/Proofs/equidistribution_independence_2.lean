module

public import Proofs.equidistribution_estimate

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step
open normed_smul_metric_space

variable {Γ Δ Θ : Type}

theorem weak_dependence_of_pair {Γ' : Type} {A : product_finite_type → Γ} {B : product_finite_type → Δ} {Z : product_finite_type → Γ'} (hA : measurable_wrt A Z)
    (hB : measurable_wrt B Z) : measurable_wrt (shifted_pair A B) Z :=
  fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem indep_rearrangement_equidistribution_approximation {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {A : product_finite_type → Γ}
    {B : product_finite_type → Δ} {Z : product_finite_type → Θ} (hA : Indep A (shifted_pair B Z)) (hB : Indep B Z) {a b y d : W.M.F}
    (le_add_dup : is_nonpositive_on_special_set a) (fa : stabilizer_of_coloring A a) (nb : is_nonpositive_on_special_set b) (fb : stabilizer_of_coloring B b) (successor_x : stabilizer_of_coloring Z y) (fd : stabilizer_of_coloring Z d) :
    (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have hAB : Indep A B := hA.mono indep_self fun _ _ e => (Prod.mk.inj e).1
  exact (pythagorean_indep_families (hA.associativity_x hB).1 le_add_dup nb ((indep_box_projection_eq hAB le_add_dup fa fb).2 nb)
    (fa.mono fun _ _ e => (Prod.mk.inj e).1) (fb.mono fun _ _ e => (Prod.mk.inj e).2) successor_x
    fd).2.2.symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : flat_sequence W n lam η} {j : ℕ} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

abbrev product_over_j (T : flat_sequence W n lam η) (j : ℕ) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (span_scaled_element E₁ E₂ s) ⊞₂ epsilon_bound_v2 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem combined_seq_properties {Z : product_finite_type → Θ} (h₁ : uniform_random_variable E₁) (hi : Indep E₁ (shifted_pair E₂ Z)) (s : ℤ) :
    uniform_random_variable (span_scaled_element E₁ E₂ s) ∧ Indep (span_scaled_element E₁ E₂ s) (shifted_pair E₂ Z) :=
  hi.rel_update h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem uniformity_scaled_pair (h : uniform_random_variable (shifted_pair E₁ E₂)) (s : ℤ) : uniform_random_variable (shifted_pair (span_scaled_element E₁ E₂ s) E₂) :=
  independent_family_measure.indep_equiv_map h
    { toFun := fun x => (x.1 + (s : ZMod (p ^ n)) * x.2, x.2)
      invFun := fun x => (x.1 - (s : ZMod (p ^ n)) * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

theorem scaled_element_in_range (hj : j < n) (h : uniform_random_variable (shifted_pair E₁ E₂)) (s : ℤ) :
    is_nonpositive_on_special_set (product_over_j T j E₁ E₂ s) ∧ stabilizer_of_coloring (shifted_pair E₁ E₂) (product_over_j T j E₁ E₂ s) := by
  obtain ⟨hL, h₂, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair h s)
  have scale_integer_matrix := (T.h_eqv_measurable j hj).eqv.span_implies hL
  have constraint_function := scalar_mul_preserves_vanishing ((T.G_satisfies_property j hj.le).eqv.span_implies h₂) (epsilon_bound_v2 η lam)
  refine ⟨(indep_box_projection_eq hi ((T.h_eqv_measurable j hj).apply_satisfies _ hL) scale_integer_matrix constraint_function).2 (((T.G_satisfies_property j hj.le).apply_satisfies _ h₂).smul _),
    indep_add_mem (scale_integer_matrix.mono fun _ _ e => ?_) (constraint_function.mono fun _ _ e => (Prod.mk.inj e).2)⟩
  simp only [span_scaled_element, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (product_finite_type → ZMod q) → W.M.F} {X : product_finite_type → ZMod q} {Z : product_finite_type → Θ}

abbrev lift_to_power (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem dist_bound_under_translation_equidistribution_approximation_3 (hj : j < n) (h : approx_condition_A T j δ yo) (hX : uniform_random_variable X) (hi : Indep X Z)
    {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (lift_to_zmod_p_pow : measurable_wrt E Z) (h₁ : uniform_random_variable E₁) (h₂ : uniform_random_variable E₂)
    (i₁ : Indep E₁ (shifted_pair E₂ (shifted_pair X Z))) (i₂ : Indep E₂ (shifted_pair X Z)) {g : equiv_relabeling_as_monodromy_matrix}
    (g₁ : loc_action g E₁ = fun ω => E₁ ω + lift_to_power p n (X ω))
    (g₂ : loc_action g E₂ = fun ω => E₂ ω + E ω) (seq_toM : loc_action g (shifted_pair X Z) = shifted_pair X Z) (s : ℤ) (f : Θ → ℤ)
    {τ κ : ℝ}
    (wrap : probability_x (fun ω => lift_to_power p n (X ω) + s * E ω ≠ lift_to_power p n (shift_label X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', uniform_random_variable L → uniform_random_variable L' → probability_x (fun ω => L ω ≠ L' ω) ≤ τ →
      dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (product_over_j T j E₁ E₂ s ⊞₂ (yo (shift_label X fun ω => f (Z ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E)))
      (product_over_j T j E₁ E₂ s ⊞₂ (yo (shift_label X fun ω => f (Z ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E)) ≤ δ + κ := by
  set V := shift_label X fun ω => f (Z ω)
  set L := span_scaled_element E₁ E₂ s
  set L' : product_finite_type → ZMod (p ^ n) := fun ω => L ω + lift_to_power p n (V ω)
  set c := epsilon_bound_v2 η lam
  have hq := T.h_eqv_measurable j hj
  have hG := T.G_satisfies_property j hj.le
  have h_measurable_19 : measurable_wrt E (shifted_pair X Z) := fun _ _ e => lift_to_zmod_p_pow _ _ (Prod.mk.inj e).2
  obtain ⟨hL, iL⟩ := combined_seq_properties (s := s) h₁ i₁
  obtain ⟨hV, -⟩ := linear_combination_preserves_independence_equidistribution_approximation hX hi f
  have perm_invariant_family_pointwise := (h.eqv.span_implies hV).mono (shifted_sequence_satisfies_property f)
  have h_cond_set_closed := scalar_mul_preserves_vanishing ((hG.eqv.span_implies hE).mono h_measurable_19) c
  have indep_proof_2 : Indep L V := iL.mono indep_self fun _ _ e => shifted_sequence_satisfies_property f _ _ (Prod.mk.inj e).2
  have Z_satisfies_relation : dist (T.q j (loc_action g L)) (T.q j L') ≤ κ := by
    obtain ⟨hL', -⟩ := indep_proof_2.rel_update hL fun v => Equiv.addRight (lift_to_power p n v)
    refine mod _ _ (hL.loc_action g) hL' (le_of_eq_of_le (congrArg probability_x (funext fun ω => propext ?_)) wrap)
    rw [show loc_action g L = span_scaled_element (loc_action g E₁) (loc_action g E₂) s from rfl, g₁, g₂]
    simp only [L', L, span_scaled_element]
    exact not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [product_over_j, smul_add_distributive, smul_add_distributive, smul_add_distributive, perm_invariant_family_pointwise g seq_toM, h_cond_set_closed g seq_toM, hq.eqv g L hL, smul_comm, hG.eqv g E₂ h₂,
    indep_rearrangement_equidistribution_approximation (seq_toM ▸ iL.loc_action g) (seq_toM ▸ i₂.loc_action g) (hq.apply_satisfies _ (hL.loc_action g)) (hq.eqv.span_implies (hL.loc_action g))
      ((hG.apply_satisfies _ (h₂.loc_action g)).smul c) (scalar_mul_preserves_vanishing (hG.eqv.span_implies (h₂.loc_action g)) c) perm_invariant_family_pointwise h_cond_set_closed,
    indep_rearrangement_equidistribution_approximation iL i₂ (hq.apply_satisfies _ hL) (hq.eqv.span_implies hL) ((hG.apply_satisfies _ h₂).smul c)
      (scalar_mul_preserves_vanishing (hG.eqv.span_implies h₂) c) perm_invariant_family_pointwise h_cond_set_closed, g₂,
    (T.h_le_refl j hj.le).smul c E₂ E (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h₂, hE, i₂.mono indep_self h_measurable_19⟩)]
  refine (op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  linarith [dist_triangle (T.q j (loc_action g L) ⊞₂ yo V) (T.q j L' ⊞₂ yo V) (T.q j L ⊞₂ yo V),
    op_lipschitz (T.q j (loc_action g L)) (yo V) (T.q j L') (yo V), dist_self (yo V), h.eval_composed_with_w_nonzero V hV L hL indep_proof_2]

omit [NeZero q] in
theorem dist_bound_shift_comparison (hj : j < n) (h₁ : uniform_random_variable E₁) (h₂ : uniform_random_variable E₂)
    (i₁ : Indep E₁ (shifted_pair E₂ (shifted_pair X Z))) (i₂ : Indep E₂ (shifted_pair X Z)) {g : equiv_relabeling_as_monodromy_matrix}
    (g₁ : loc_action g E₁ = fun ω => E₁ ω + lift_to_power p n (X ω))
    (variable_inl : loc_action g X = X) {u : W.M.F} (hu : stabilizer_of_coloring (shifted_pair X Z) u) :
    dist (T.q j (fun ω => E₁ ω + lift_to_power p n (X ω)) ⊞₂ preserves_truncation X u) (T.q j E₁ ⊞₂ preserves_truncation X u) ≤
      dist (g • (product_over_j T j E₁ E₂ 0 ⊞₂ u)) (product_over_j T j E₁ E₂ 0 ⊞₂ u) := by
  have hq := T.h_eqv_measurable j hj
  have hG := T.G_satisfies_property j hj.le
  have scale_integer_matrix := hq.eqv.span_implies h₁
  have constraint_function := scalar_mul_preserves_vanishing (hG.eqv.span_implies h₂) (epsilon_bound_v2 η lam)
  have stabilizer_shifted_pair : stabilizer_of_coloring (shifted_pair E₂ (shifted_pair X Z)) (epsilon_bound_v2 η lam • T.G j E₂) :=
    constraint_function.mono fun _ _ e => (Prod.mk.inj e).1
  have triple_y_one_one_y_inv : stabilizer_of_coloring (shifted_pair E₂ (shifted_pair X Z)) u := hu.mono fun _ _ e => (Prod.mk.inj e).2
  have relative_measure_of_cell_submodule : span_scaled_element E₁ E₂ 0 = E₁ := funext fun ω => by simp [span_scaled_element]
  have split : preserves_truncation (shifted_pair E₁ X) (product_over_j T j E₁ E₂ 0 ⊞₂ u) = T.q j E₁ ⊞₂ preserves_truncation X u := by
    rw [product_over_j, relative_measure_of_cell_submodule, ← (dist_add_indep_eq i₁ (hq.apply_satisfies _ h₁) scale_integer_matrix stabilizer_shifted_pair triple_y_one_one_y_inv).2,
      projection_commutes_with_addition i₁ (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1) (hq.apply_satisfies _ h₁) scale_integer_matrix
        (indep_add_mem stabilizer_shifted_pair triple_y_one_one_y_inv),
      projection_ignores_independent_summand i₂ (fun _ _ e => (Prod.mk.inj e).1) ((hG.apply_satisfies _ h₂).smul _) constraint_function hu]
  have variable_inl_shifted : loc_action g (shifted_pair E₁ X) = shifted_pair (fun ω => E₁ ω + lift_to_power p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun variable_inl ω)
  have h_measurable_shifted_2 : measurable_wrt (shifted_pair E₁ X) (loc_action g (shifted_pair E₁ X)) := by
    rw [variable_inl_shifted]; intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (by simpa only [e₂, add_left_inj] using e₁) e₂
  have back : measurable_wrt (loc_action g (shifted_pair E₁ X)) (shifted_pair E₁ X) := by rw [variable_inl_shifted]; intro ω ω' e; simp_all
  have quotient_shifted_product := permutation_distance_nonincrease h_measurable_shifted_2 back (product_over_j T j E₁ E₂ 0 ⊞₂ u)
  rwa [split, smul_add_distributive, hq.eqv g E₁ h₁, g₁, holds_for_shifted X u g variable_inl] at quotient_shifted_product

theorem main_approximation_transfer_bound (hj : j < n) (h : approx_condition_A T j δ yo) (hX : uniform_random_variable X) (hi : Indep X Z)
    {ε : Θ → ZMod (p ^ n)} (hE : uniform_random_variable fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ)
    (f : ι → Θ → ℤ) {y : W.M.F}
    {L : term_znkbkc W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i)
    {ϑ R τ τ' κ D : ℝ} {u : W.M.F} (hu : stabilizer_of_coloring (shifted_pair X Z) u)
    (hs : tensor_rank_existence L ν ϑ R τ D (shifted_pair X Z) (fun i => yo (shift_label X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (epsilon_bound_v2 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, uniform_random_variable (shifted_pair E₁ E₂) → dist (product_over_j T j E₁ E₂ s) ((product_over_j T j E₁ E₂ s).is_rat_trunc a) ≤ τ)
    (to_multilinear_map : ∀ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) → ∃ χ : step_function_structure_entropy_decomposition_determinant L.S, step_function_threshold_probabilistic_independence_bounds χ R ∧ L.integrated_degree χ ≠ ∞ ∧
      ϑ * (L.integrated_degree χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.eval_at_point_integrated_degree_energy (s : AlgebraicClosure (ZMod p)) χ) (product_over_j T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, probability_x (fun ω => lift_to_power p n (X ω) + c i * ε (Z ω) ≠
      lift_to_power p n (shift_label X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', uniform_random_variable L → uniform_random_variable L' → probability_x (fun ω => L ω ≠ L' ω) ≤ τ' →
      dist (T.q j L) (T.q j L') ≤ κ) (X' : product_finite_type → ZMod q) (hX' : uniform_random_variable X') :
    approx_shift_invariance (δ + κ + 4 * τ + D) (T.q j) X' (lift_to_power p n) (transport_y_along_coloring X (preserves_truncation X u) X') := by
  obtain ⟨F, hF, residue_field_alg_inst⟩ := exists_independent_rename (ZMod (p ^ n) × ZMod (p ^ n)) (hX.1.shifted_pair hi.2.1)
  set F₁ : product_finite_type → ZMod (p ^ n) := fun ω => (F ω).1
  set F₂ : product_finite_type → ZMod (p ^ n) := fun ω => (F ω).2
  have hF' : uniform_random_variable (shifted_pair F₁ F₂) := hF
  have shifted_pair_indep : Indep (shifted_pair F₁ F₂) (shifted_pair X Z) := residue_field_alg_inst
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hF'
  have i₁ : Indep F₁ (shifted_pair F₂ (shifted_pair X Z)) := (shifted_pair_indep.symm.associativity_x h₁₂).2.mono indep_self
    fun _ _ e => Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  have i₂ : Indep F₂ (shifted_pair X Z) := shifted_pair_indep.mono (fun _ _ e => (Prod.mk.inj e).2) indep_self
  obtain ⟨g, monomial_basis_function, seq_toM⟩ := exists_adjusted_element hF' shifted_pair_indep fun v => Equiv.addRight (lift_to_power p n v.1, ε v.2)
  have g₁ : loc_action g F₁ = fun ω => F₁ ω + lift_to_power p n (X ω) :=
    funext fun ω => congrArg Prod.fst (congrFun monomial_basis_function ω)
  have g₂ : loc_action g F₂ = fun ω => F₂ ω + ε (Z ω) := funext fun ω => congrArg Prod.snd (congrFun monomial_basis_function ω)
  obtain ⟨χ, hχ, fin, dg, Z_satisfies_relation⟩ := to_multilinear_map F₁ F₂ hF'
  set G := epsilon_bound_v2 η lam • T.G j fun ω => ε (Z ω)
  have move := hs F (fun i => product_over_j T j F₁ F₂ (c i)) (fun i => (product_over_j T j F₁ F₂ (c i)).is_rat_trunc a)
    (product_over_j T j F₁ F₂ 0) χ g (δ + κ + 4 * τ) hF residue_field_alg_inst
    (fun i => ⟨(scaled_element_in_range hj hF' _).1, (scaled_element_in_range hj hF' _).2, (trunc_satisfies_truncation_predicate a _).mono ha,
      by rw [dist_comm]; exact clip F₁ F₂ (c i) hF'⟩)
    (scaled_element_in_range hj hF' 0).1 (scaled_element_in_range hj hF' 0).2 hχ fin dg (fun i => by rw [hν]; exact Z_satisfies_relation (c i))
    (by have := Z_satisfies_relation 0; rwa [Int.cast_zero] at this) fun i => by
      beta_reduce
      set V := yo (shift_label X fun ω => f i (Z ω))
      set x := product_over_j T j F₁ F₂ (c i)
      linarith [isometric_smul_dist_triangle g (x.is_rat_trunc a ⊞₂ (V ⊞₂ y)) (x ⊞₂ (V ⊞₂ G)), dist_self V,
        op_lipschitz (x.is_rat_trunc a) (V ⊞₂ y) x (V ⊞₂ G), op_lipschitz V y V G, dist_comm x (x.is_rat_trunc a),
        clip F₁ F₂ (c i) hF', dist_bound_under_translation_equidistribution_approximation_3 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂
          seq_toM (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := section_action_is_equiv_and_identity hX (holds_for_shifted X u)
  refine transfer_distance_bound_to_new_variable (T.h_eqv_measurable j hj).eqv eqv (E := F₁)
    (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h₁, hX, i₁.mono indep_self fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩)
    ?_ X' hX'
  rw [self]
  linarith [dist_bound_shift_comparison (T := T) hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) seq_toM) hu]

end entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step
