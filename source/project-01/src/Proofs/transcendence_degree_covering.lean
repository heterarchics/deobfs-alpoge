import Proofs.transcendence_witness
import Proofs.vanishing_ideal_properties
import Proofs.generic_point_encard_bound

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.mv_poly_degree_and_algebraic_closure
open MvPolynomial IntermediateField special_subvariety_dynamical_conjectures Set
open derivation_approximation_framework.field_data (main_sieve_estimate morphism_group)
open derivation_approximation_framework.derivation_vanishing_ideal (vanishing_ideal_derivation_vanishing_ideal vanishing_ideal_iff_eval vanishing_ideal_is_prime_derivation_vanishing_ideal vanishing_ideal_height_le_N Z_subset_X monotone_fiber_count_bounds encard_union_bounded_by_card_times_bound)
variable {k : Type} [Field k] {N : ℕ}

theorem tag_of {K : Type} [Field K] [Algebra k K] {δ δ' : ℕ} (h : δ ≤ δ') (c : bounded_by_iterate_transcendence_lift_instances δ k K) : bounded_by_iterate_transcendence_lift_instances δ' k K := by
  obtain ⟨n, z, D, m, g, h1, h2, h3, h4, h5⟩ := c
  exact ⟨n, z, D, m, g, h1, h2, h3, h4.trans h, h5⟩

theorem pad_prefix {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} {L : Type} [Field L] [Algebra k L] {ξ : Fin N → L} {a : Fin δ → MvPolynomial (Fin N) k}
    {b : MvPolynomial (Fin N) k} {W : IntermediateField k L} (h1 : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (h2 : ∀ i, (a i).totalDegree ≤ δ')
    (h3 : b.totalDegree ≤ δ') (h4 : W = adjoin k (range fun i => aeval ξ (a i) / aeval ξ b)) (h5 : W ≠ ⊥) (reduction_coordinate_height_dichotomy : bounded_by_iterate_transcendence_lift_instances δ' k W) : valuation_dominance_condition_main_multivariable_approximation δ' X := by
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3, h4.trans (le_antisymm ?_ ?_), h5, reduction_coordinate_height_dichotomy⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using h2 _
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem affine_set {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : valuation_dominance_condition_main_multivariable_approximation δ X) : valuation_dominance_condition_main_multivariable_approximation δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := c
  exact pad_prefix h h1 (fun i => (h2 i).trans h) (h3.trans h) h4 h5 (tag_of h reduction_coordinate_height_dichotomy)

theorem is_unit_of_is_unit_submodule {σ : ℕ} {s : ℕ → ℕ} (s0 : ∀ δ, δ ≤ s δ) {D : ℕ → Set (Fin N → k) → Prop} {K : Set k}
    (st : ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), main_sieve_estimate δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ s δ ∧ ⋃₀ 𝒵 = X ∧
      ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s δ ∧ main_sieve_estimate e Z ∧ (D e Z → prime_ideal_approximation (s δ) K Z)) (n : ℕ) :
    ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), main_sieve_estimate δ X → (∀ Z, is_prime_variety X Z → (N : ℕ∞) < (vanishing_ideal_derivation_vanishing_ideal Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ((s^[n] δ + 1) ^ n : ℕ) ∧ morphism_group K X ⊆ ⋃₀ 𝒵 ∧
        ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s^[n] δ ∧ main_sieve_estimate e Z ∧ ¬ D e Z := by
  induction n with
  | zero =>
    intro δ l X c h
    obtain ⟨𝒵, -, h2, h3⟩ := st δ l X c
    refine ⟨∅, by simp, fun x hx => ?_, fun Z morphism_evaluation_at_points => morphism_evaluation_at_points.elim⟩
    obtain ⟨Z, morphism_evaluation_at_points, -⟩ := h2.ge hx.1
    refine ((h Z (h3 Z morphism_evaluation_at_points).1).not_ge ?_).elim
    simpa using vanishing_ideal_height_le_N (h3 Z morphism_evaluation_at_points).1
  | succ n ih =>
    intro δ l X c h
    have h₃ := ih (s δ) (l.trans (s0 δ))
    have le : s δ ≤ s^[n] (s δ) := Function.id_le_iterate_of_id_le s0 n (s δ)
    rw [Function.iterate_succ_apply]
    generalize s^[n] (s δ) = M at h₃ le ⊢
    obtain ⟨𝒵, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := st δ l X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ ((M + 1) ^ n : ℕ) ∧ morphism_group K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, is_prime_variety X Y ∧ ∃ e, σ ≤ e ∧ e ≤ M ∧ main_sieve_estimate e Y ∧ ¬ D e Y := fun Z morphism_evaluation_at_points => by
      obtain ⟨iZ, e, e1, e2, int_to_complex_embedding_multivariate_system_framework, t⟩ := power_p_minus_one_in_closure Z morphism_evaluation_at_points
      by_cases q : D e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, main_composite_result_height_bounds⟩ := t q
        obtain ⟨𝒴, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := h₃ {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := int_to_complex_embedding_multivariate_system_framework
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans e2⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := vanishing_ideal_is_prime_derivation_vanishing_ideal iZ
            have := vanishing_ideal_is_prime_derivation_vanishing_ideal iY
            have lt : vanishing_ideal_derivation_vanishing_ideal Z < vanishing_ideal_derivation_vanishing_ideal Y := ⟨fun A hA => vanishing_ideal_iff_eval.2 fun y hy => vanishing_ideal_iff_eval.1 hA y (Z_subset_X iY hy).1,
              fun le => p2 (vanishing_ideal_iff_eval.1 (le (vanishing_ideal_iff_eval.2 fun y hy => (Z_subset_X iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, parameter_y_at_least_one, fun y hy => y2 ⟨⟨hy.1, main_composite_result_height_bounds y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, coroot_commutes_with_other_e, discriminant_coeff, aux_expression⟩ := h_zero_set_cover Y hY
        refine ⟨⟨?_, iY.2⟩, e, he, coroot_commutes_with_other_e, discriminant_coeff, aux_expression⟩
        obtain ⟨T, -, hT⟩ := discriminant_coeff
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨Z_subset_X iZ (Z_subset_X iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 (Nat.one_le_pow _ _ M.succ_pos), fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, e, e1, e2.trans le, int_to_complex_embedding_multivariate_system_framework, q⟩
    choose! f f1 f2 pair_three_eq_not using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encard_union_bounded_by_card_times_bound (finite_of_encard_le_coe term_one_x) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' term_one_x le_rfl).trans ?_
      rw [← Nat.cast_mul, pow_succ']
      exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (le.trans M.le_succ))
    · obtain ⟨Z, morphism_evaluation_at_points, x_left_var⟩ := total_scale.ge hx.1
      obtain ⟨Y, hY, combined_right_adjustment⟩ := f2 Z morphism_evaluation_at_points ⟨x_left_var, hx.2⟩
      exact ⟨Y, mem_biUnion morphism_evaluation_at_points hY, combined_right_adjustment⟩
    · obtain ⟨Z, morphism_evaluation_at_points, hY⟩ := mem_iUnion₂.1 hY
      exact pair_three_eq_not Z morphism_evaluation_at_points Y hY

theorem computable_iterated_function {s : ℕ → ℕ} (c : Computable s) : Computable fun σ => s^[σ + 1] σ :=
  (Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × ℕ) => s p.2) Computable.succ Computable.id
    (c.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => by
    have : ∀ n : ℕ, Nat.rec (motive := fun _ => ℕ) σ (fun _ ih => s ih) n = s^[n] σ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg s ih).trans (Function.iterate_succ_apply' s n σ).symm
    exact this (σ + 1)

theorem valuation_and_sum_condition (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) (cmp : transcendence_main_conjectures.bounded_height_difference) (teichm_ller_lift : separating_polynomial_property_bounded_degree_variety_conjectures) {μ : ℕ → ℕ} (h_homogeneous_dynamics : Computable μ) : uniform_degree_bound_scheme fun σ B K X =>
    ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ morphism_group K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ ∃ e, σ ≤ e ∧ e ≤ B ∧ main_sieve_estimate e Z ∧ ¬ valuation_dominance_condition_main_multivariable_approximation (μ e) Z := by
  obtain ⟨c, cc, hc⟩ := cmp
  obtain ⟨G, cG, hG⟩ := teichm_ller_lift
  have c1 : Computable fun δ => δ + c δ := ((pair_eliminate id c).2 Computable.id cc).1
  have c2 : Computable fun δ => δ + c δ + μ (δ + c δ) := ((pair_eliminate _ fun δ => μ (δ + c δ)).2 c1 (h_homogeneous_dynamics.comp c1)).1
  have matrix_divisibility_implies_subspace_preservation : Computable fun δ => δ + c δ + G (δ + c δ + μ (δ + c δ)) := ((pair_eliminate _ fun δ => G (δ + c δ + μ (δ + c δ))).2 c1 (cG.comp c2)).1
  obtain ⟨s, cs, hs⟩ : ∃ s : ℕ → ℕ, Computable s ∧ ∀ δ, s δ = δ + c δ + G (δ + c δ + μ (δ + c δ)) := ⟨_, matrix_divisibility_implies_subspace_preservation, fun _ => rfl⟩
  refine ⟨fun σ => (s^[σ + 1] σ + 1) ^ (σ + 1), ((pair_eliminate (fun σ => s^[σ + 1] σ + 1) fun σ => σ + 1).2 (Computable.succ.comp (computable_iterated_function cs)) Computable.succ).2.2.1,
    fun k _ _ _ σ N l t ht K hK X variable_in_iterated_poly_has_degree_one => ?_⟩
  obtain ⟨𝒵, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := is_unit_of_is_unit_submodule (σ := σ) (s := s) (fun δ => by rw [hs]; omega) (D := fun e Z => valuation_dominance_condition_main_multivariable_approximation (μ e) Z) (K := (K : Set k)) (fun δ d Y discriminant_coeff => by
    obtain ⟨𝒴, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := hc δ k N (l.trans d) Y discriminant_coeff
    refine ⟨𝒴, parameter_y_at_least_one.trans (Nat.cast_le.2 (by rw [hs]; omega)), y2, fun Z m => ⟨(h_zero_set_cover Z m).1, δ + c δ, by omega, by rw [hs]; omega,
      monotone_fiber_count_bounds (by omega) (h_zero_set_cover Z m).2, fun q => ?_⟩⟩
    obtain ⟨P, p, r⟩ := hG k (δ + c δ + μ (δ + c δ)) N (by omega) t ht K (hK.trans (Nat.cast_le.2 (by omega))) Z
      (monotone_fiber_count_bounds (by omega) (h_zero_set_cover Z m).2) (affine_set (by omega) q)
    exact ⟨P, p.trans (by rw [hs]; omega), r⟩) (σ + 1) σ le_rfl X variable_in_iterated_poly_has_degree_one fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le l)).trans_le le_add_self
  refine ⟨𝒵, term_one_x, total_scale, fun Z m => ⟨(power_p_minus_one_in_closure Z m).1, ?_⟩⟩
  obtain ⟨e, e1, e2, phi_preserves_sum_condition⟩ := (power_p_minus_one_in_closure Z m).2
  exact ⟨e, e1, (e2.trans (Nat.le_succ _)).trans (Nat.le_self_pow σ.succ_ne_zero _), phi_preserves_sum_condition⟩

theorem val_compatibility (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) : transcendence_main_conjectures.iteration_data_exists := by
  intro cmp teichm_ller_lift
  refine ⟨fun μ h_homogeneous_dynamics => ?_, ?_⟩
  · obtain ⟨G, cG, h⟩ := valuation_and_sum_condition pair_eliminate cmp teichm_ller_lift h_homogeneous_dynamics
    refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X variable_in_iterated_poly_has_degree_one => ?_⟩
    obtain ⟨𝒵, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := h k σ N l t ht K hK X variable_in_iterated_poly_has_degree_one
    exact ⟨𝒵, term_one_x, total_scale, fun Z m => ⟨(power_p_minus_one_in_closure Z m).1, (power_p_minus_one_in_closure Z m).2.imp fun _ q => q.2⟩⟩
  obtain ⟨G, cG, h⟩ := valuation_and_sum_condition pair_eliminate cmp teichm_ller_lift Computable.id
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X variable_in_iterated_poly_has_degree_one hg => ?_⟩
  obtain ⟨𝒵, hc, hu, hz⟩ := h k σ N l t ht K hK X variable_in_iterated_poly_has_degree_one
  refine (derivation_approximation_framework.weighted_order_power_series.homogeneous_independent_count_bound 𝒵 _ hu fun Z morphism_evaluation_at_points => ?_).trans hc
  obtain ⟨iZ, e, e1, -, -, hd⟩ := hz Z morphism_evaluation_at_points
  obtain ⟨L, _, _, ξ, hξ⟩ := derivation_approximation_framework.weighted_order_power_series.gen Z iZ.2.1 iZ.2.2
  have hb : adjoin k (range ξ) = ⊥ := by
    by_contra hb
    refine hd (pad_prefix (δ' := e) (l.trans e1) (a := MvPolynomial.X) (b := 1) hξ (fun i => ?_) ?_ ?_ hb
      (tag_of e1 (hg L ξ fun P hP => (hξ P).2 fun x hx => hP x (Z_subset_X iZ hx))))
    · rw [totalDegree_X]
      exact i.pos.trans_le (l.trans e1)
    · rw [totalDegree_one]
      exact Nat.zero_le _
    · simp only [aeval_X, map_one, div_one]
  intro x hx y hy
  funext i
  have hi : ξ i ∈ (⊥ : IntermediateField k L) := hb ▸ subset_adjoin k _ (mem_range_self i)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hi
  have h0 := (hξ (MvPolynomial.X i - C c)).1 (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  have h1 := h0 x hx
  have h2 := h0 y hy
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at h1 h2
  rw [h1, h2]

end transcendence_main_conjectures.mv_poly_degree_and_algebraic_closure
