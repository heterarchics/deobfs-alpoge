module
public import Proofs.modular_gauss_sum_operations
public import Proofs.energy_residual_bounds
public import Proofs.inner_product_boxplus_ops
public import Proofs.inner_product_identities
public import Proofs.modular_transform_preservation
public import Proofs.backward_recurrence
public import Proofs.reduction_map_monotonicity
public import Proofs.equivariant_lattice_pairing
public import Proofs.modular_reduction_crt
public import Proofs.mod_reduction_counting
public import Proofs.elliptic_curve_reduction_bound
public import Proofs.crt_independence_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence
namespace siegel_lemma_core

theorem zmod_val_sum_lt_product {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) (a : ZMod k) (b : ZMod M) :
    a.val + k * b.val < N := by
  have h1 := ZMod.val_lt a
  have h2 := ZMod.val_lt b
  rw [← hN]
  calc a.val + k * b.val < k + k * b.val := by omega
    _ = k * (b.val + 1) := by ring
    _ ≤ k * M := Nat.mul_le_mul_left _ h2

theorem zmod_crt_injective_siegel_lemma_core {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) {x x' : ZMod k} {y y' : ZMod M}
    (h : (((x.val + k * y.val : ℕ)) : ZMod N) = (((x'.val + k * y'.val : ℕ)) : ZMod N)) : x = x' ∧ y = y' := by
  have e := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (zmod_val_sum_lt_product hN x y), ZMod.val_cast_of_lt (zmod_val_sum_lt_product hN x' y')] at e
  have hx := ZMod.val_lt x
  have hx' := ZMod.val_lt x'
  have hB : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hxv : x.val = x'.val := by
    have e2 := congrArg (· % k) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at e2
    exact e2
  have hyv : y.val = y'.val := by
    have e2 := congrArg (· / k) e
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', zero_add] at e2
    exact e2
  exact ⟨ZMod.val_injective _ hxv, ZMod.val_injective _ hyv⟩

theorem siegel_lemma_main_conclusion (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {bounded_rat_expr : ι → ℕ} [∀ i, NeZero (bounded_rat_expr i)] (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)) (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r))
    (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hD : ∀ i, E.P ^ r ∣ bounded_rat_expr i) (hG : G.det = 1)
    (h : uniform_random_variable (fun ω => ((fun i => D i ω), (fun i => H i ω)))) : E.family_independence (modular_linear_combination E G r D H) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  let ρ : (∀ i, vec_mod_q E.w.D (bounded_rat_expr i)) →+ (ι → vec_mod_q E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom (hD i) (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_add _ _ }
  let type_g : (ι → vec_mod_q E.w.D (E.P ^ r)) →+ (ι → vec_mod_q E.w.D (E.P ^ r)) :=
    { toFun := fun v i j => ∑ l, G i l • v l j
      map_zero' := by funext i j; simp
      map_add' := by intro a b; funext i j; simp [smul_add, Finset.sum_add_distrib] }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  have measurable_g : Function.Surjective type_g := by
    intro w
    refine ⟨fun l j => ∑ k, G.adjugate l k • w k j, ?_⟩
    funext i j
    have house_one_le_one_house_function_and_theta_polynomials : ∀ k, (∑ l, G i l * G.adjugate l k) = (1 : Matrix ι ι ℤ) i k := fun k => by
      rw [← Matrix.mul_apply, Matrix.mul_adjugate, hG, one_smul]
    show ∑ l, G i l • ∑ k, G.adjugate l k • w k j = w i j
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, house_one_le_one_house_function_and_theta_polynomials, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  let f := (type_g.comp ρ).prodMap (AddMonoidHom.id (ι → vec_mod_q E.w.D (E.complement_power r)))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨u, hu⟩ := measurable_g y
    obtain ⟨d, hd⟩ := hρ u
    exact ⟨(d, v), by simp [f, hd, hu]⟩
  have h1 := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.comp h (entropy_decomposition_determinant.probabilistic_independence_bounds.surjective_add_hom_is_measurable f hf)
  let φ : (ι → vec_mod_q E.w.D (E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r)) → (ι → vec_mod_q E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have h_phi : Function.Injective φ := by
    intro p p' hp
    have hh := fun i j => zmod_crt_injective_siegel_lemma_core (modular_reduction_crt_lift.P_pow_r_times_inverse_eq_top E hr) (congrFun (congrFun hp i) j)
    exact Prod.ext (funext fun i => funext fun j => (hh i j).1) (funext fun i => funext fun j => (hh i j).2)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨h_phi, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← mul_pow, modular_reduction_crt_lift.P_pow_r_times_inverse_eq_top E hr]
  have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.comp h1 (entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid (Equiv.ofBijective φ hφ))
  show uniform_random_variable (fun o i => modular_linear_combination E G r D H i o)
  convert h2 using 1
  funext ω i j
  have hres : E.matrix_transformed_family G r D i ω j = ∑ l, G i l • ZMod.castHom (hD l) (ZMod (E.P ^ r)) (D l ω j) := by
    simp only [main_structure_spectral_character_approximation.matrix_transformed_family, Finset.sum_apply, Pi.smul_apply, modular_reduction_crt_lift.reduce_mod_cast, ZMod.castHom_apply,
      ZMod.cast_eq_val, Int.cast_natCast]
  simp only [modular_linear_combination, hres]
  rfl

theorem siegel_lemma_evaluation (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {bounded_rat_expr : ι → ℕ}
    [∀ i, NeZero (bounded_rat_expr i)] (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)) (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ bounded_rat_expr i) (i : ι) : E.lift_to_power r (modular_linear_combination E G r D H i) = E.matrix_transformed_family G r D i := by
  have h := evaluation_identity_modular_reduction_counting_independence E G r D D H hr hD hD i
  have e : modular_matrix_action E G (modular_linear_combination E G r D H) (fun l => modular_subtraction (D l) (D l)) = modular_linear_combination E G r D H := by
    funext i' ω j
    simp [modular_matrix_action, modular_subtraction]
  rwa [e] at h

theorem siegel_lemma_measure_bound (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (κ : ℕ) (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' bounded_rat_expr : ι → ℕ} (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (W : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i))
    (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)) (hcard : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hW : ∀ i, probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.matrix_transformed_family G r X i ω) ≤ E.sc.τ / 16)
    (hD : ∀ i, probability_x (fun ω => E.lift_to_power r (D i) ω ≠ E.lift_to_power r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) (i : ι) :
    probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.matrix_transformed_family G r D i ω) ≤ E.sc.τ / 8 := by
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith [E.lower_bound_z]
  have hτ : 0 ≤ E.sc.τ := by
    have := (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.nonneg_modular_update_probability _).trans (hW i)
    linarith
  have hsub : probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.matrix_transformed_family G r D i ω) ≤
      probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.matrix_transformed_family G r X i ω) +
        probability_x (fun ω => ∃ j ∈ (Finset.univ : Finset ι), E.lift_to_power r (D j) ω ≠ E.lift_to_power r (X j) ω) := by
    refine entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union fun ω hB hC hA => hA ?_
    have hB' : E.lift_to_power r (W i) ω = E.matrix_transformed_family G r X i ω := not_not.mp hB
    rw [hB']
    unfold main_structure_spectral_character_approximation.matrix_transformed_family
    refine Finset.sum_congr rfl fun j _ => ?_
    by_contra kernel_nonzero_2
    exact hC ⟨j, Finset.mem_univ j, fun h => kernel_nonzero_2 (by rw [h])⟩
  have hsum := additive_combinatorics_sieve.outer_measure_subadditivity_finite_independence_outer_measure (Finset.univ : Finset ι)
    (fun j ω => E.lift_to_power r (D j) ω ≠ E.lift_to_power r (X j) ω)
  have hbound : ∑ j ∈ (Finset.univ : Finset ι), probability_x (fun ω => E.lift_to_power r (D j) ω ≠ E.lift_to_power r (X j) ω) ≤
      (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ => hD j
    simpa using this
  have hκ : (0 : ℝ) < E.Z ^ κ := pow_pos h_z_nonneg _
  have hc : (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [hW i]

theorem bilinear_form_perturbation_bound {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x x' y y' : X) :
    inner_product_form x y ≤ inner_product_form x' y' + dist x x' * norm_from_origin y + norm_from_origin x' * dist y y' := by
  have h1 := entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.inner_mixed_difference_bound x x' y 0
  have h2 := entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.inner_mixed_difference_bound y y' x' 0
  simp only [entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.inner_zero_right_normed_cone_structure_3] at h1 h2
  rw [entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.inner_symm_normed_cone_structure y x', entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.inner_symm_normed_cone_structure y' x'] at h2
  have e1 : dist y 0 = norm_from_origin y := rfl
  have e2 : dist x' 0 = norm_from_origin x' := rfl
  rw [e1] at h1
  rw [e2, mul_comm] at h2
  linarith

theorem X_z_satisfies (E : main_structure_spectral_character_approximation L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (h : E.family_independence X) (i : ν) : uniform_random_variable (X i) :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.comp h (f := fun x : (∀ j, vec_mod_q E.w.D (q j)) => x i)
    (entropy_decomposition_determinant.probabilistic_independence_bounds.surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun j => vec_mod_q E.w.D (q j)) i) (Function.surjective_eval i))

theorem pairing_invariance_under_D_H_swap : ∃ c₀ : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c₀ →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (G : Matrix ι ι ℤ) (s : bounded_measurable_function L) (c : ι → bounded_measurable_function L)
    (bounded_rat_expr : ι → ℕ) [∀ i, NeZero (bounded_rat_expr i)] (D D' : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i))
    (H H' : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (bounded_rat_expr i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) E.top) →
    G.det = 1 → r ≤ ⌈E.Z ^ 5⌉₊ → (∀ i, E.P ^ r ∣ bounded_rat_expr i) →
    uniform_random_variable (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
    uniform_random_variable (fun ω => ((fun i => D' i ω), (fun i => H' i ω))) →
    inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r D H))) =
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D')) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r D' H'))) := by
  refine ⟨0, fun E _ ι _ _ m r G s c bounded_rat_expr _ D D' H H' hFs hFc det_bound_divisibility hr log_height_division_bound hU hU' => ?_⟩
  obtain ⟨g, hg⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.conj hU hU'
  have hD' : D' = fun i => loc_action g (D i) := by
    funext i ω
    exact (congrArg (fun p => p.1 i) (congrFun hg ω)).symm
  have h_apply_3 : H' = fun i => loc_action g (H i) := by
    funext i ω
    exact (congrArg (fun p => p.2 i) (congrFun hg ω)).symm
  subst hD' h_apply_3
  have scaled_result : E.family_independence D := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.fst_2 hU
  have h_mul_le_succ : E.family_independence (modular_linear_combination E G r D H) := siegel_lemma_main_conclusion E G r D H hr log_height_division_bound det_bound_divisibility hU
  have to_witness : ∀ {a : bounded_measurable_function L} {q : ℕ}, E.parameter_size_constraints_complexity_degree_bounds m a q → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := fun h =>
    ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩
  have hs : ∀ i, E.ℛ.sieve_map_definition s (bounded_rat_expr i) (loc_action g (D i)) = g • E.ℛ.sieve_map_definition s (bounded_rat_expr i) (D i) := fun i =>
    ((E.ℛ.eqv (to_witness (hFs i)) (hFs i).2.2.2.2) g (D i) (X_z_satisfies E D scaled_result i)).symm
  have hc : ∀ i, E.ℛ.sieve_map_definition (c i) E.top (loc_action g (modular_linear_combination E G r D H i)) = g • E.ℛ.sieve_map_definition (c i) E.top (modular_linear_combination E G r D H i) :=
    fun i => ((E.ℛ.eqv (to_witness (hFc i)) (hFc i).2.2.2.2) g (modular_linear_combination E G r D H i)
      (X_z_satisfies E (modular_linear_combination E G r D H) h_mul_le_succ i)).symm
  have hl : modular_linear_combination E G r (fun i => loc_action g (D i)) (fun i => loc_action g (H i)) = fun i => loc_action g (modular_linear_combination E G r D H i) := rfl
  have e1 : E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr (fun i => loc_action g (D i)) = g • E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D := by
    unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.smul_finite_sum]
    exact congrArg _ (funext hs)
  have e2 : E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (fun i => loc_action g (modular_linear_combination E G r D H i)) =
      g • E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r D H) := by
    unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.smul_finite_sum]
    exact congrArg _ (funext hc)
  rw [hl, e1, e2, spectral_character_approximation.dense_embedding_data.projection_commutes_with_group_action E.S, spectral_character_approximation.dense_embedding_data.projection_commutes_with_group_action E.S, entropy_decomposition_determinant.probabilistic_independence_bounds.smul_preserves_distance]

theorem sum_bound_by_Z_pow : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      E.family_independence X → norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, h⟩ := exists_multi_dimensional_residual_bound (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard hF hX => ?_⟩
  rw [(E.S.res.restriction_preserves_invariants _).2]
  exact h E hE m a q X hcard hF (X_z_satisfies E X hX)

theorem nonempty_realization : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q bounded_rat_expr : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (bounded_rat_expr i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (D₀ : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)) (H₀ : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      (∀ i, E.P ^ r ∣ bounded_rat_expr i) → E.family_independence X → uniform_random_variable (fun ω => ((fun i => D₀ i ω), (fun i => H₀ i ω))) →
      ∃ (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)) (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
        uniform_random_variable (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        ∀ i, probability_x (fun ω => E.lift_to_power r (D i) ω ≠ E.lift_to_power r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  intro κ
  obtain ⟨c₁, hF⟩ := exists_power_r_divisors (L := L) κ
  obtain ⟨c₂, hS⟩ := ite_equiv (L := L)
  refine ⟨max c₁ c₂, fun E hE ι _ _ r q bounded_rat_expr _ _ X D₀ H₀ hcard hr hq log_height_division_bound hX _ => ?_⟩
  obtain ⟨weighted_max_norm, -, -, h_weighted_norm, h_log_height_bound_7, -⟩ := hF E (hE.mono (le_max_left _ _)) r q q X X hcard hr hq hX hX
  have theorem_aux := hS E (hE.mono (le_max_right _ _)) 0 r (by rw [Nat.cast_zero]; linarith [E.lower_bound_z]) hr
  have modular_difference_expression_derivative : E.P ^ r ∣ energy_power_bound E 2 := theorem_aux.2.2.2.1
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hB : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hM : ∀ i, NeZero (bounded_rat_expr i / E.P ^ r) := fun i =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (log_height_division_bound i)) hB).ne'⟩
  have hN : ∀ i, E.P ^ r * (bounded_rat_expr i / E.P ^ r) = bounded_rat_expr i := fun i => Nat.mul_div_cancel' (log_height_division_bound i)
  obtain ⟨W, hW, h_ae_linear⟩ := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.exists_independent_witness (fun i => weighted_max_norm i)
    (fun i => (X_z_satisfies E weighted_max_norm h_weighted_norm i).1)
    ((∀ i, vec_mod_q E.w.D (bounded_rat_expr i / E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r)))
  have hP : uniform_random_variable (shifted_pair (fun o i => weighted_max_norm i o) W) := entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_weighted_norm, hW, h_ae_linear⟩
  let ρ : (ι → vec_mod_q E.w.D (energy_power_bound E 2)) →+ (ι → vec_mod_q E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r))).map_add _ _ }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  let f := ρ.prodMap (AddMonoidHom.id ((∀ i, vec_mod_q E.w.D (bounded_rat_expr i / E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r))))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨d, hd⟩ := hρ y
    exact ⟨(d, v), by simp [f, hd]⟩
  have h1 := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.comp hP (entropy_decomposition_determinant.probabilistic_independence_bounds.surjective_add_hom_is_measurable f hf)
  let φ : (ι → vec_mod_q E.w.D (E.P ^ r)) × ((∀ i, vec_mod_q E.w.D (bounded_rat_expr i / E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r))) →
      (∀ i, vec_mod_q E.w.D (bounded_rat_expr i)) × (ι → vec_mod_q E.w.D (E.complement_power r)) :=
    fun p => (fun i j => (((p.1 i j).val + E.P ^ r * (p.2.1 i j).val : ℕ) : ZMod (bounded_rat_expr i)), p.2.2)
  have h_phi : Function.Injective φ := by
    rintro ⟨a, v, h⟩ ⟨a', v', h'⟩ hp
    have hh := fun i j => zmod_crt_injective_siegel_lemma_core (hN i) (congrFun (congrFun (congrArg Prod.fst hp) i) j)
    have h2' : h = h' := congrArg Prod.snd hp
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => funext fun j => (hh i j).1, funext fun i => funext fun j => (hh i j).2, h2'⟩
  have key : (∏ i, bounded_rat_expr i ^ Fintype.card E.w.D) =
      ((E.P ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι * ∏ i, (bounded_rat_expr i / E.P ^ r) ^ Fintype.card E.w.D := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hN i]
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨h_phi, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [key]
    ring
  have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.comp h1 (entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid (Equiv.ofBijective φ hφ))
  refine ⟨fun i ω => (φ (f ((fun i => weighted_max_norm i ω), W ω))).1 i, fun i ω => (W ω).2 i, h2, fun i => ?_⟩
  have hres : ∀ ω, E.lift_to_power r (fun ω => (φ (f ((fun i => weighted_max_norm i ω), W ω))).1 i) ω = E.lift_to_power r (weighted_max_norm i) ω := by
    intro ω
    funext j
    rw [modular_reduction_crt_lift.reduce_mod_cast, modular_reduction_crt_lift.reduce_mod_cast]
    have hlt := zmod_val_sum_lt_product (hN i) (ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r)) (weighted_max_norm i ω j)) ((W ω).1 i j)
    show ((((((ZMod.castHom modular_difference_expression_derivative (ZMod (E.P ^ r)) (weighted_max_norm i ω j)).val + E.P ^ r * ((W ω).1 i j).val : ℕ) :
      ZMod (bounded_rat_expr i)).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  calc probability_x (fun ω => E.lift_to_power r (fun ω => (φ (f ((fun i => weighted_max_norm i ω), W ω))).1 i) ω ≠ E.lift_to_power r (X i) ω)
      = probability_x (fun ω => E.lift_to_power r (weighted_max_norm i) ω ≠ E.lift_to_power r (X i) ω) := by
        congr 1
        funext ω
        rw [hres ω]
    _ ≤ _ := h_log_height_bound_7 i

theorem monotone_top (E : main_structure_spectral_character_approximation L) {m r q : ℕ} (h : E.good_norm_condition m r q) : E.good_norm_condition m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have lo_sq_bound : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q lo_sq_bound) h3
    · exact h3.le
  refine ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

end siegel_lemma_core
end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
