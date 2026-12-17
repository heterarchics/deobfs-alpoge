import Proofs.valuation_order_scaling
import Proofs.lie_algebra_group_action
import Proofs.frobenius_norm_quadratic_form
import Proofs.height_theta_series_approximation
import Proofs.thue_siegel_bad_reduction
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem finite_indexed_assignment_existence (g r M : ℕ) : ∃ (m : ℕ) (I : extended_configuration_data g r M m), ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : coefficient_sum_type g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (coefficient_sum_type g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem integer_rounding_bound_valuation_equivalence_asymptotics {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
theorem rational_inequality_bound_valuation_equivalence_asymptotics {h A : ℝ} {a n w P : ℕ} (h0 : 0 ≤ h) (A2 : 2 ≤ A) (a1 : A ≤ a) (hP : 2 * a * (n * w) < P) :
    n * (w * (h + 1) / P) ≤ h / A / 2 + 1 := by
  have p1 : (2 * a * (n * w) : ℝ) < P := by exact_mod_cast hP
  have perturbation_weight : (0 : ℝ) ≤ n * w := by positivity
  have p2 : 2 * A * (n * w) ≤ P := by nlinarith
  have P0 : (0 : ℝ) < P := lt_of_le_of_lt (by positivity) p1
  have e : h / A / 2 + 1 = (h + 2 * A) / (2 * A) := by field_simp
  rw [e, ← mul_div_assoc, div_le_div_iff₀ P0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ h + 1), mul_nonneg P0.le (by linarith : 0 ≤ 2 * A - 1)]

section
variable {k : vector_field_and_frame_conditions} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' H : ℝ} {x y : k} {w w' : ℕ}
theorem wt_monotone (h : p_adic_condition k P t) (e : ∀ O, Q O → P O) (ht : t ≤ t') : p_adic_condition k Q t' := fun S hS =>
  (h S fun v boolean_component_weight => let ⟨O, a, b⟩ := hS v boolean_component_weight; ⟨O, e O a, b⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem predicate_empty_satisfaction (ht : 0 ≤ t) (h : ∀ O, ¬ P O) : p_adic_condition k P t := fun S hS => by
  rw [Finset.eq_empty_of_forall_notMem fun v boolean_component_weight => let ⟨O, a, _⟩ := hS v boolean_component_weight; h O a, Finset.sum_empty]; positivity
theorem ht_nonneg_height_degree_bounds_3 {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
def height_bound_condition_valuation_equivalence_asymptotics (H : ℝ) (x : k) (w : ℕ) : Prop := (Module.finrank ℚ k : ℝ) ≤ H ∧ Height.logHeight₁ x ≤ w * H
theorem height_bound_condition_valuation_equivalence_asymptotics.mono (h : height_bound_condition_valuation_equivalence_asymptotics H x w) (e : w ≤ w') : height_bound_condition_valuation_equivalence_asymptotics H x w' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 e) ((Nat.cast_nonneg _).trans h.1))⟩
theorem height_bound_condition_valuation_equivalence_asymptotics.weight_split_cross_positive (h : height_bound_condition_valuation_equivalence_asymptotics H x w) (e : Height.logHeight₁ y = 0) (w' : ℕ) : height_bound_condition_valuation_equivalence_asymptotics H y w' :=
  ⟨h.1, e ▸ mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.1)⟩
theorem height_bound_condition_valuation_equivalence_asymptotics.mul (h : height_bound_condition_valuation_equivalence_asymptotics H x w) (h' : height_bound_condition_valuation_equivalence_asymptotics H y w') : height_bound_condition_valuation_equivalence_asymptotics H (x * y) (w + w') :=
  ⟨h.1, (Height.logHeight₁_mul_le _ _).trans (by push_cast; linarith [h.2, h'.2])⟩
theorem height_bound_condition_valuation_equivalence_asymptotics.action_preserves_membership (h : height_bound_condition_valuation_equivalence_asymptotics H x w) : height_bound_condition_valuation_equivalence_asymptotics H x⁻¹ w := ⟨h.1, (Height.logHeight₁_inv x).trans_le h.2⟩
theorem height_bound_condition_valuation_equivalence_asymptotics.bounded_div_instance (h : height_bound_condition_valuation_equivalence_asymptotics H x w) (h' : height_bound_condition_valuation_equivalence_asymptotics H y w') : height_bound_condition_valuation_equivalence_asymptotics H (x / y) (w + w') := div_eq_mul_inv x y ▸ h.mul h'.action_preserves_membership
theorem height_bound_condition_valuation_equivalence_asymptotics.pow (h : height_bound_condition_valuation_equivalence_asymptotics H x w) (n : ℕ) : height_bound_condition_valuation_equivalence_asymptotics H (x ^ n) (n * w) := ⟨h.1, by
  rw [Height.logHeight₁_pow, Nat.cast_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩
theorem height_bound_condition_valuation_equivalence_asymptotics.sub_2 (h : height_bound_condition_valuation_equivalence_asymptotics H x w) (h' : height_bound_condition_valuation_equivalence_asymptotics H y w') : height_bound_condition_valuation_equivalence_asymptotics H (x - y) (w + w' + 1) := ⟨h.1, by
  have a := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at a
  have choice_q_H_pi_bound : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)) choice_q_H_pi_bound
  push_cast; linarith [h.1, h.2, h'.2]⟩
theorem height_bound_condition_valuation_equivalence_asymptotics.height_prod_le {ι : Type} (h : height_bound_condition_valuation_equivalence_asymptotics H x w) (s : Finset ι) {f : ι → k} (hf : ∀ i, height_bound_condition_valuation_equivalence_asymptotics H (f i) 1) : height_bound_condition_valuation_equivalence_asymptotics H (∏ i ∈ s, f i) s.card :=
  ⟨h.1, by simpa using (Height.logHeight₁_prod_le s f).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (hf i).2)⟩
theorem exists_height_bound_for_finite_family {κ : Type} [Fintype κ] (y : κ → k) : ∃ H, (∀ i, height_bound_condition_valuation_equivalence_asymptotics H (y i) 1) ∧
    ∀ (m w : ℕ) (ξ : Fin m → k), (∀ i, height_bound_condition_valuation_equivalence_asymptotics H (ξ i) w) → ht ξ ≤ (m * w : ℕ) * (ht y + 1) := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have s : ∀ i, Height.logHeight₁ (y i) ≤ ∑ i, Height.logHeight₁ (y i) := fun i => Finset.single_le_sum
    (f := fun i => Height.logHeight₁ (y i)) (fun _ _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ i)
  refine ⟨∑ i, Height.logHeight₁ (y i) + Module.finrank ℚ k, fun i => ⟨?_, ?_⟩, fun m w ξ h => ?_⟩
  · linarith [s i, Height.zero_le_logHeight₁ (y i)]
  · push_cast; linarith [s i]
  · rw [ht, ht, div_add_one d.ne', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (h i).2).trans_eq ?_) d.le
    simp [mul_assoc]
theorem height_bound_under_sigma (h0 : quotient_ker_one_minus_sigma_mod_range) (σ : ℂ ≃+* ℂ) (e : σ x = y) : Height.logHeight₁ y = Height.logHeight₁ x := by
  have d : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have real_to_complex : ∀ x : k, minimal_height_height_bounds_and_theta_series_approximation ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun e => one_ne_zero (congrFun e 1),
      fun i => by fin_cases i <;> simp, by rw [← Height.logHeight₁_eq_logHeight, div_mul_cancel₀ _ d]⟩).1
  have := (h0.1 _ ![(x : ℂ), 1]).2.2.1 σ
  rw [show (fun i => σ (![(x : ℂ), 1] i)) = ![(y : ℂ), 1] from funext fun i => by fin_cases i <;> simp [e], real_to_complex, real_to_complex] at this
  exact (div_left_inj' d).1 this
omit [NumberField k] in
theorem joint_condition_transfer {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) :
    (O.valuation.comap (algebraMap k ℂ)).IsEquiv (O'.valuation.comap (algebraMap k ℂ)) :=
  valuations_are_equivalent _ _ fun a => by rw [← ValuationSubring.mem_comap, ← e, ValuationSubring.mem_comap]
omit [NumberField k] in
theorem valuation_one_preserved_under_comap_eq {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ))
    (h : O.valuation (M : ℂ) = 1) : O'.valuation (M : ℂ) = 1 := by
  simpa using (joint_condition_transfer e).eq_one_iff_eq_one (x := (M : k)).1 (by simpa using h)
theorem discrete_valuation_generator_exists_valuation_equivalence_asymptotics {O : ValuationSubring ℂ} {p : ℕ} (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) : ∃ π : k, π ≠ 0 ∧
    O.valuation (π : ℂ) < 1 ∧ (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ x : k, x ≠ 0 → ∃ b : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ b := by
  obtain ⟨π, pi_ne_zero_3, h_valuation_lt_one, max_bound_bounded_arithmetic_instances_3_2, ord⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.equiv_extension_preserves_injectivity _ (Nat.cast_ne_zero.2 pp.ne_zero)
    ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.valuation_lt_one_comap_iff (algebraMap k ℂ) O (p : k)).2 (by simpa using vp))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ a : ℕ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := fun x h x0 => by
    obtain ⟨a, e⟩ := ord x h x0
    rw [← map_pow] at e
    have := le_antisymm ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.valuation_le_comap_iff _ O _ _).1 e.le) ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.valuation_le_comap_iff _ O _ _).1 e.ge)
    rw [map_pow, map_pow] at this
    exact ⟨a, this⟩
  refine ⟨π, pi_ne_zero_3, (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.valuation_lt_one_comap_iff _ O _).1 h_valuation_lt_one, fun x h => (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.valuation_le_comap_iff _ O x π).1
    (max_bound_bounded_arithmetic_instances_3_2 _ ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.valuation_lt_one_comap_iff _ O _).2 h)), fun x x0 => ?_⟩
  rcases (O.comap (algebraMap k ℂ)).mem_or_inv_mem x with h | h
  · obtain ⟨a, e⟩ := key x h x0
    exact ⟨a, by rw [e, _root_.zpow_natCast]⟩
  · obtain ⟨a, e⟩ := key _ h (inv_ne_zero x0)
    refine ⟨-a, ?_⟩
    rw [_root_.zpow_neg, _root_.zpow_natCast, ← e, ← map_inv₀]; simp
end

theorem sub_object_satisfies_condition : automorphic_data_structure_automorphic_equivariance_bounds (symmetric_submodule r) := fun S h => by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem gamma_action_preserves_relation (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) (𝔲 : Sub r) {T T₁ : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r)
    (e : T₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T) : multiplicative_action_instance γ.1 T₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) (multiplicative_action_instance γ.1 T) :=
  ((approx_trace_zero dominates_via l h ((l.h_symplectic_axioms g r _ ((l.symplectic_embedding_axioms_2 g r).2.2.1 γ h).1).2.1 𝔲)).2.2 T hT).2.2.1 ▸ Set.mem_image_of_mem _ e
theorem sub_object_invariant_on_related_elements (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} (hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {p T : triplet_structure (g + r)} (hp : p ∈ extended_siegel_domain g r) (h : T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p) :
    combined_lie_algebra 𝔲 T = combined_lie_algebra 𝔲 p := by
  have a := (((l.orbit_stabilizer_axioms_2 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.orbit_stabilizer_axioms_2 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset le_sup_right p h)
  have b' := b.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  exact le_antisymm (sup_le (a'.point_stabilizer_le_submodule l) le_sup_right) (sup_le (b'.point_stabilizer_le_submodule l) le_sup_right)
theorem monotone_bound_transfer_valuation_equivalence_asymptotics (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {X X' : ℝ} {T T₁ : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r)
    (e : T₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g (symmetric_submodule r)) T) (h : bounded_by_X X T₁) (hX : X ≤ X') : bounded_by_X X' T := by
  obtain ⟨γ, N, h1, h2, h3⟩ := h
  refine ⟨γ, N, h1, h2.trans hX, ?_⟩
  have e' := gamma_action_preserves_relation dominates_via l h1 _ hT e
  have m := group_action_preserves_subset dominates_via l h1 hT
  generalize multiplicative_action_instance γ.1 T = p at e' m
  generalize multiplicative_action_instance γ.1 T₁ = p₁ at e' h3
  have g_inverse_lipschitz := sub_object_invariant_on_related_elements l sub_object_satisfies_condition m e'
  rw [(((l.orbit_stabilizer_axioms_2 g r).2.2 p m).2.2.2.2.2 _ sub_object_satisfies_condition).2.2.2] at e'
  obtain ⟨S, hS, rfl⟩ := e'
  have witt_trunc_lift : S.IsSymm := by
    clear h3 g_inverse_lipschitz
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (sub_object_satisfies_condition A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.orbit_decomposition_axioms_2 g r).1 p m
  obtain ⟨-, e1, e2, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 (delta_i p) m.2 (abs_ev p) _ (s.add witt_trunc_lift)
  rw [← e S] at e1 e2
  unfold involutive_structure at h3 ⊢
  rwa [e1, e2, g_inverse_lipschitz] at h3
theorem uniform_threshold_exists_valuation_equivalence_asymptotics (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (g r : ℕ) : ∃ N : ℕ, ∀ (𝔲 : Sub r) (γ : multiplicative_submultiplicative (g + r)) (X : ℝ), fixes_low_vectors γ → N ≤ X →
    ∀ T ∈ extended_siegel_domain g r, lie_algebra_approximation_property 𝔲 X T (multiplicative_action_instance γ.1 T) := by
  obtain ⟨𝔭, p1, p2⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨𝔥, hh⟩ := (l.pair_product_compat g r g r).2.2.2 𝔭 ⊥ 𝔭 (fun A => (p1 A).1) bot_le (fun A _ =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => by
      rw [(LieSubalgebra.mem_bot _).1 hy, lie_zero]; exact zero_mem _) le_rfl
  obtain ⟨N, hN⟩ := (l.approx_eigen_valuation (g + g) (r + r)).1 𝔥
  refine ⟨N, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.pair_product_compat g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [gl_rep_one] at d2
  obtain ⟨witness_lie, matrix_conjugate⟩ := exists_equivariant_conjugate (g := g + g) (r := r + r) dominates_via δ 𝔥
  obtain ⟨s1, -, cancellation_mod_three⟩ := approx_trace_zero dominates_via l d1 matrix_conjugate
  have a0 : theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals T T) := (hh _).2 ⟨T, T, rfl, (p2 T hT).1, (p2 T hT).1, y_in _ hT⟩
  obtain ⟨-, a1, a2, -⟩ := cancellation_mod_three _ a0.1
  refine ⟨witness_lie, N, hX, d2 T hT T hT ▸ a1 a0, s1 N hN, fun T₀ h₀ T'' _ h => ?_⟩
  obtain ⟨Y, one_le_y_x, y2⟩ := a2.ge ((a1 a0).kernel_membership_iff_stability.2 h)
  obtain ⟨S, S', rfl, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (hh _).1 (a0.kernel_membership_iff_stability.1 one_le_y_x)
  rw [d2 S bound_iterated.1 S' k_leq_R_bound.1] at y2
  have c := fun j => (submatrix_of_block_matrix j S (multiplicative_action_instance γ.1 S')).symm.trans ((congrArg (fun A => A.submatrix (fintype_index j) (fintype_index j)) y2).trans
    (submatrix_of_block_matrix j T₀ T''))
  obtain rfl : S = T₀ := c false
  obtain rfl : multiplicative_action_instance γ.1 S' = T'' := c true
  refine ((approx_trace_zero dominates_via l hγ (subalgebra_action_compatibility dominates_via l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨k_leq_R_bound.1, ?_⟩)
  rw [← sub_add_sub_cancel _ (to_onnf_abbrev S)]
  exact add_mem (orthogonal_antitone bot_le card_le_two_pow_T.2) (orthogonal_antitone le_sup_right h₀.2)
theorem bounded_natural_valued_function_exists (r : ℕ) : ∃ approx_norm : optional_ordered_pair r → ℕ, approx_norm none = 0 ∧ ∀ o, (approx_norm o : ℚ) = fin_enum_to_poly_ring o ⬝ᵥ fin_enum_to_poly_ring o ∧ approx_norm o ≤ r ∧ (o ≠ none → 0 < approx_norm o) := by
  refine ⟨fun o => o.elim 0 fun p => (Finset.univ.filter fun j => j = p.1.1 ∨ j = p.1.2).card, rfl, ?_⟩
  rintro (_ | p)
  · simp [fin_enum_to_poly_ring, dotProduct]
  refine ⟨?_, (Finset.card_filter_le _ _).trans (by simp), fun _ => Finset.card_pos.2 ⟨p.1.1, by simp⟩⟩
  simp only [Option.elim, fin_enum_to_poly_ring, dotProduct, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
