import Proofs.zariski_closure_saturation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
open MvPolynomial hiding funext
open Matrix Complex almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.galois_descent_framework.K
open almost_complex_lattice_automorphic.transfer_structure_congruence (set_antitone_in_M action_inv_right congruent_mod_N_iff_map_zmod)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (action_composition_group_action_height_bounds_2 gl_rep_one)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.galois_descent_framework (fiber_set_bounded_dependence_structure)
open almost_complex_lattice_automorphic.W (embedding_data_automorphic_transfer_framework)
open almost_complex_lattice_automorphic.H (map_submodule_by_linear)
open matrix_quadratic_form_bounds.F (theta_specialization)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {M N w r Δ s : ℕ} {x y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {z : vec_2 D.n ℝ → Fin r → ℂ}

theorem dimension_monotone_in_submodule : D.product_height U x ≤ D.n :=
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem auxiliary_diophantine_approximation_main (dg : cocycle_vanishing) (ind : interpolation_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (E : embedding_data_automorphic_transfer_framework D 3 w z Δ) (L : filtration_pair D Γ M) (h : D.compatible_tau_lie U x) {δ₀ C₀ : ℕ}
    (b : ∀ k, dependent_on_Z (F_S_inverse D Γ k) (D.shifted_set U x) (δ₀ * (k + C₀) ^ D.product_height U x)) : ∃ δ C, δ ≤ (Δ + D.n) ^ (2 * D.n) * δ₀ ∧ schmidt_subspace_conditions D Γ U x δ ∧
    (∀ k, independent_on_Z (F_S_inverse D Γ (w * (k + C))) (D.shifted_set U x) (δ * (k + D.product_height U x).choose (D.product_height U x))) ∧
    ∀ k j (g : Fin (δ * (k + 1) ^ D.product_height U x + 1) → vec_2 D.n ℝ → ℂ), ∀ h ∈ F_S_inverse D Γ j, (∃ y ∈ D.shifted_set U x, h y ≠ 0) →
      (∀ i, g i ∈ F_S_inverse D Γ (j + w * k) ∧ ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ y ∈ D.shifted_set U x, ∀ t : ℂ, h y ≠ 0 →
        P.eval₂ (eval (t • z y)) (t ^ k * g i y / h y) = 0) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.shifted_set U x, ∑ i, a i * g i y = 0 := by
  obtain ⟨-, -, -, w_is_grade_zero, wd⟩ := E.pos
  obtain ⟨δ, C, -, a, c⟩ := dg _ _ (F_S_inverse D Γ) _ z w _ δ₀ C₀ (to_onnf_abbrev D Γ) (from_nonempty (le_H_plus_one_times_pi D U x h).2.2.2.2.2.2.2.1 ⟨x, element_in_universe_set h.1⟩) w_is_grade_zero
    (fun i => subset_reverses_with_subgroup_order L.2.2.2 (E.theta_specialization i)) (fun k f a => (E.int M k f L.1 (subset_reverses_with_subgroup_order L.2.2.1 a)).imp fun P p =>
      ⟨p.1, fun m => (p.2.1 m).1, fun y m => p.2.2 y m.1⟩) (ind D 3 w r z Δ U x E h) b
  have k : ∀ t ≤ Δ + D.n, t ^ D.product_height U x ≤ (Δ + D.n) ^ D.n := fun t a =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) dimension_monotone_in_submodule)
  exact ⟨δ, C, a.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (k _ (dimension_monotone_in_submodule.trans
    (Nat.le_add_left _ _)))) (k w (by omega))).trans_eq (by rw [two_mul, pow_add]))), c⟩

theorem congruence_lifting (ub : level_raising_bound) (dg : cocycle_vanishing) (ind : interpolation_property) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (box_projection_property : F.local_orbit_stability) : vanishing_order_growth := by
  intro D w r z Δ Γ M U x d s E L h dl block_to_move_alt
  classical
  obtain ⟨y₀, -, y0_in_domain_X, gen⟩ := box_projection_property D U x _ h isOpen_univ ⟨x, trivial, element_in_universe_set h.1⟩
  obtain ⟨M0, block_matrix_type, l1, choice_q_H_pi_bound⟩ := id L
  obtain ⟨Q, _, ρ, r1, r2, -⟩ := exists_separated_finite_subset M0 le_rfl (le_refl (D.tag_of 3))
  obtain ⟨P, hP⟩ : ∃ P : gl_int D.n → Prop, ∀ γ, P γ ↔ ∃ g ∈ Γ, multiplicative_action_instance (g * γ) '' D.shifted_set U x = D.shifted_set U x := ⟨_, fun _ => Iff.rfl⟩
  have p1 : ∀ g ∈ Γ, ∀ γ, P (g * γ) → P γ := fun g a γ p =>
    let ⟨g', b, e⟩ := (hP _).1 p; (hP _).2 ⟨g' * g, mul_mem b a, by rwa [mul_assoc]⟩
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : Set (vec_2 D.n ℝ), ∀ y, y ∈ Z ↔ ∃ γ ∈ D.tag_of 3, ¬ P γ ∧ y ∈ multiplicative_action_instance γ '' D.shifted_set U x :=
    ⟨{y | ∃ γ ∈ D.tag_of 3, ¬ P γ ∧ y ∈ multiplicative_action_instance γ '' D.shifted_set U x}, fun _ => Iff.rfl⟩
  have integer_matrix_one : ∀ g ∈ Γ, ∀ y ∈ Z, multiplicative_action_instance g y ∈ Z := fun g a y m => by
    obtain ⟨γ, b, n, y', m', rfl⟩ := (one_point_weighted_sum_probabilistic_independence_bounds _).1 m
    exact (one_point_weighted_sum_probabilistic_independence_bounds _).2 ⟨g * γ, mul_mem (choice_q_H_pi_bound a) b, mt (p1 g a γ) n, y', m', action_composition_group_action_height_bounds_2 _ _ _⟩
  have total_scale : ∀ Λ ≤ Γ, jet_universe_contains_special_set Λ Z = Z := fun Λ l => Set.Subset.antisymm (by rintro _ ⟨g, a, y, m, rfl⟩; exact integer_matrix_one g (l a) y m)
    fun _ => element_in_closure
  have power_p_minus_one_in_closure : ∀ a ∈ D.tag_of 3, P a → multiplicative_action_instance a y₀ ∉ Z := fun a b p m => by
    obtain ⟨γ, c, n, y, m, e⟩ := (one_point_weighted_sum_probabilistic_independence_bounds _).1 m
    obtain ⟨g, u, v⟩ := (hP _).1 p
    refine n ((hP _).2 ⟨g, u, Eq.trans ?_ v⟩)
    rw [show g * a = g * γ * (γ⁻¹ * a) by group, almost_complex_lattice_automorphic.L.action_composition_group_action_height_bounds_2 (g * γ),
      gen (γ⁻¹ * a) (mul_mem (inv_mem c) b) (by rwa [action_composition_group_action_height_bounds_2, ← e, action_inv_right])]
  obtain ⟨C, hC⟩ := ub D Γ (D.tag_of 3) M _ Z y₀ (s.filter fun a => a ∈ D.tag_of 3 ∧ P a) L ⟨M0, block_matrix_type, l1.trans choice_q_H_pi_bound, le_rfl⟩ choice_q_H_pi_bound
    (fun _ a => a.1) (from_nonempty (le_H_plus_one_times_pi D U x h).2.2.2.2.2.2.2.1 ⟨_, y0_in_domain_X⟩) y0_in_domain_X ⟨separation_property_iff.2 ⟨fun y m => by
      obtain ⟨γ, b, -, y', m', rfl⟩ := (one_point_weighted_sum_probabilistic_independence_bounds _).1 m
      exact scaled_sum_in_lattice b m'.1, fun y m n => by
      obtain ⟨j, f, a, b, c⟩ := exists_close_index (to_onnf_abbrev D (D.tag_of M)) (y := y) ((Set.toFinite {q | ¬ P (ρ q)}).image fun q =>
        jet_universe_contains_special_set (D.tag_of M) (multiplicative_action_instance (ρ q) '' D.shifted_set U x)) (by
          rintro _ ⟨q, v, rfl⟩
          obtain ⟨U', a, b⟩ := iterated_power_tower_bounded_height_finiteness (r1 q) h
          beta_reduce
          rw [b]
          refine exists_function_vanishing_on_support mul_e2_eq_self al M0 block_matrix_type a m ?_
          rintro ⟨g, u, y', m', rfl⟩
          exact n (integer_matrix_one g (l1 u) y' ((one_point_weighted_sum_probabilistic_independence_bounds _).2 ⟨_, r1 q, v, b.ge m'⟩)))
      refine ⟨f, a.1, fun y m => b y ?_, c⟩
      obtain ⟨γ, u, n, y', m', rfl⟩ := (one_point_weighted_sum_probabilistic_independence_bounds _).1 m
      obtain ⟨q, v⟩ := r2 γ u
      exact ⟨_, ⟨q, fun p => n (p1 _ (inv_mem (l1 v)) γ (by rwa [show (γ * (ρ q)⁻¹)⁻¹ * γ = ρ q by group])), rfl⟩, _, v, _,
        ⟨y', m', rfl⟩, by rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel_right]⟩⟩, total_scale _ l1⟩ (total_scale _ le_rfl)
    (fun a m => let ⟨u, v⟩ := (Finset.mem_filter.1 m).2; ⟨u, power_p_minus_one_in_closure a u v⟩)
    (fun m => power_p_minus_one_in_closure 1 (one_mem _) ((hP _).2 ⟨1, one_mem _, by rw [one_mul, almost_complex_lattice_automorphic.L.gl_rep_one]⟩) (by rwa [gl_rep_one]))
    fun γ u => (em (P γ)).symm.imp (fun n y m => (one_point_weighted_sum_probabilistic_independence_bounds _).2 ⟨γ, u, n, m⟩) fun p => by
      obtain ⟨g, a, e⟩ := (hP _).1 p
      obtain ⟨t, t1, t2⟩ := block_to_move_alt _ (mul_mem (choice_q_H_pi_bound a) u) e
      exact ⟨t, Finset.mem_filter.2 ⟨t1, inv_mem_iff.1 ((mul_mem_cancel_left (mul_mem (choice_q_H_pi_bound a) u)).1 (choice_q_H_pi_bound t2)),
        (hP _).2 ⟨_, t2, by rwa [inv_mul_cancel_right]⟩⟩, (mul_mem_cancel_left a).1 (by rwa [← mul_assoc])⟩
  obtain ⟨δ, -, a, b, -⟩ := auxiliary_diophantine_approximation_main dg ind le_H_plus_one_times_pi E L h (δ₀ := s.card * d) (C₀ := C + 1) fun k => separates_monotone (hC k _ (dl _))
    subset_rfl subset_rfl ((Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)).trans_eq (mul_assoc _ _ _).symm)
  exact fun k => separates_monotone (b k) subset_rfl subset_rfl (Nat.mul_le_mul_right _ (a.trans_eq (mul_assoc _ _ _).symm))

theorem finsupp_of_tuple (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (h : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯)
    (s : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) {𝒞 : Set (Set A)} (c : 𝒞.Countable) (cl : ∀ Y ∈ 𝒞, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) Y) (le : W ⊆ ⋃₀ 𝒞) :
    ∃ Y ∈ 𝒞, W ⊆ Y := by
  choose! t ht using fun Y m => ((unit_shift_lemma A κ X θ).1 Y (cl Y m)).1
  obtain ⟨p, m, e⟩ := (p2 A κ X θ 𝒯 h).1 W _ s (c.biUnion fun Y _ => show (Subfield.closure (t Y : Set ℂ) : Set ℂ).Countable from
    Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨Y, a, b⟩ := le m
  refine ⟨Y, a, fun y n => by_contra fun u => ?_⟩
  obtain ⟨_, ⟨k, P, p1, p2, rfl⟩, v, v'⟩ := (separation_property_iff.1 (ht Y a)).2 y (e n).1 u
  exact v' ((e n).2 _ ⟨k, P, p1, fun m => Set.mem_biUnion a (p2 m), rfl⟩ (v p b))

section
variable {δ δ' : Fin s → sq_matrix D.n ℚ}
theorem fixed_points_iff_every_element_fixes {v : vec_2 D.n ℚ} : v ∈ fixed_point_subgroup δ ↔ ∀ j, δ j *ᵥ v = v := by
  simp only [fixed_point_subgroup, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem mem_fixed_set_iff : y ∈ real_span_lie (fixed_point_subgroup δ) ↔ ∀ j, map_submodule_by_linear D (δ j) y = y :=
  ⟨fun h j => (L.real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x (δ j)).mulVecLin .id)).2 (fun v a => (L.coe_matrix_vecMul_commute _ v).trans
    (congrArg int_to_rat_coe (fixed_points_iff_every_element_fixes.1 a j))) h, fun h => L.toR_mem_span_toR.2 fun φ => fixed_points_iff_every_element_fixes.2 fun j =>
      (L.qlinear_map_matrix_vecMul_commute φ _ y).symm.trans (congrArg (φ ∘ ·) (h j))⟩
theorem fixed_point_in_special_set (i : ∀ j, D.matroid_isomorphism D (δ j)) (m : x ∈ D.X) (h : ∀ j, map_submodule_by_linear D (δ j) x = x) : D.good_sequence_properties (fixed_point_subgroup δ) x :=
  ⟨m, fun v a v' a' => fixed_points_iff_every_element_fixes.2 fun j => (L.parabolic_automorphism_structure.commutator_x (i j).2.2.1 v v').trans (by rw [fixed_points_iff_every_element_fixes.1 a j, fixed_points_iff_every_element_fixes.1 a' j]), mem_fixed_set_iff.2 h⟩
theorem mem_fixed_set_char (h : ∀ j, map_submodule_by_linear D (δ j) x = x) : y ∈ D.shifted_set (fixed_point_subgroup δ) x ↔ y ∈ D.X ∧ ∀ j, map_submodule_by_linear D (δ j) y = y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (mem_fixed_set_iff.2 h)).trans mem_fixed_set_iff
def definable_by_bounded_degree_polynomials (δ : Fin s → sq_matrix D.n ℚ) : Set (vec_2 D.n ℝ) := {y ∈ D.X | ∀ j, ∃ γ ∈ D.tag_of 3, map_submodule_by_linear D (δ j) y = multiplicative_action_instance γ y}
theorem special_set_monotone (h : ∀ j, ∃ β ∈ D.tag_of 3, δ' j = int_vec_to_rat β * δ j) : definable_by_bounded_degree_polynomials δ ⊆ definable_by_bounded_degree_polynomials δ' := fun y m => ⟨m.1, fun j =>
  let ⟨β, b, e⟩ := h j; let ⟨γ, c, e'⟩ := m.2 j; ⟨β * γ, mul_mem b c, by rw [e, transitivity_of, e', of_scalar_gamma, action_composition_group_action_height_bounds_2]⟩⟩
variable (i : ∀ j, D.matroid_isomorphism D (δ j)) (l : ∀ j, ∀ γ ∈ D.tag_of M, ∃ β ∈ D.tag_of 3, δ j * int_vec_to_rat γ = int_vec_to_rat β * δ j)
include i l
theorem special_set_as_common_zeros (cn : image_density_property) (c : chart_data_structure D) (E : embedding_data_automorphic_transfer_framework D 3 w z Δ) (block_matrix_type : 3 ∣ M) : ∃ T ⊆ F_S_inverse D (D.tag_of M) (w + w),
    {y ∈ D.X | ∀ f ∈ T, f y = 0} = definable_by_bounded_degree_polynomials δ := by
  have f := fun j a b => mul (to_onnf_abbrev D (D.tag_of M)) (subset_reverses_with_subgroup_order (set_antitone_in_M block_matrix_type) (E.theta_specialization a)) (agrees_with_f_on_D_M cn c (i j) (l j) (E.theta_specialization b)) rfl
  have n : ∀ y ∈ D.X, z y ≠ 0 := fun y m e => (E.uniform_bound_product_norm y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
  refine ⟨Set.range fun p : Fin s × Fin r × Fin r => (fun y => z y p.2.1 * fiber_set_bounded_dependence_structure D (map_to_real_x (δ p.1)) w (z · p.2.2) y) -
    fun y => z y p.2.2 * fiber_set_bounded_dependence_structure D (map_to_real_x (δ p.1)) w (z · p.2.1) y, Set.range_subset_iff.2 fun p =>
      (sub_2 (to_onnf_abbrev D (D.tag_of M)) _).sub_mem (f _ _ _) (f _ _ _), Set.ext fun y => and_congr_right fun m => ?_⟩
  simp only [Set.forall_mem_range, Prod.forall, Pi.sub_apply, sub_eq_zero, fiber_set_bounded_dependence_structure, mul_div_assoc']
  refine forall_congr' fun j => ?_
  simp only [div_left_inj' (pow_ne_zero w (cocycle_property cn (rational_matrix_to_real_group (i j)) m).1)]
  refine ⟨fun h => E.sep _ m _ (matvec_mem_S (i j) m) ?_, fun ⟨γ, g, e⟩ a b => ?_⟩
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 (n y m)
    have a1 : z (map_submodule_by_linear D (δ j) y) a ≠ 0 := fun e => n _ (matvec_mem_S (i j) m) (funext fun b =>
      (mul_eq_zero.1 ((h a b).trans (mul_eq_zero_of_right _ e))).resolve_left a0)
    exact rel_from_commuting_products a0 a1 fun b => (div_eq_div_iff a1 a0).2 ((mul_comm _ _).trans (h a b))
  · rw [show map_to_real_x (δ j) *ᵥ y = _ from e, show z (multiplicative_action_instance γ y) a = _ from (E.theta_specialization a).2 γ g y m,
      show z (multiplicative_action_instance γ y) b = _ from (E.theta_specialization b).2 γ g y m]
    ring
theorem maximal_special_set_exists (al : master_axioms) (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) {κ : Type} [Fintype κ]
    {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) (m : x ∈ D.X) (h : ∀ j, map_submodule_by_linear D (δ j) x = x) :
    Maximal (fun W => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) W ∧ W ⊆ definable_by_bounded_degree_polynomials δ) (jet_universe_contains_special_set (D.tag_of M) (D.shifted_set (fixed_point_subgroup δ) x)) := by
  have A := al D M _ θ 𝒯 M0 block_matrix_type b
  have local_transfer : ∀ j β γ y, δ j * int_vec_to_rat β = int_vec_to_rat γ * δ j → map_submodule_by_linear D (δ j) (multiplicative_action_instance β y) = multiplicative_action_instance γ (map_submodule_by_linear D (δ j) y) := fun j β γ y e => by
    rw [← of_scalar_gamma, ← of_scalar_gamma, ← transitivity_of, e, transitivity_of]
  refine ⟨⟨(A _ _ (L.strong_implies_weak_condition (fixed_point_in_special_set i m h))).1, ?_⟩, fun W ⟨sigma_mem_W_iff, le⟩ ge => ?_⟩
  · rintro _ ⟨β, u, y, n, rfl⟩
    refine ⟨scaled_sum_in_lattice u n.1, fun j => ?_⟩
    obtain ⟨γ, g, e⟩ := l j β u
    exact ⟨γ * β⁻¹, mul_mem g (inv_mem (set_antitone_in_M block_matrix_type u)), by rw [local_transfer j β γ y e, ((mem_fixed_set_char h).1 n).2, action_composition_group_action_height_bounds_2, action_inv_right]⟩
  haveI : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (gl_int D.n) := Units.val_injective.countable
  obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := finsupp_of_tuple unit_shift_lemma p2 b.model sigma_mem_W_iff ((Set.to_countable {γ : Fin s → gl_int D.n | (∀ j, γ j ∈ D.tag_of 3) ∧
      ∃ y ∈ D.X, ∀ j, map_submodule_by_linear D (int_vec_to_rat (γ j) * δ j) y = y}).image fun γ => jet_universe_contains_special_set (D.tag_of M) {y ∈ D.X | ∀ j, map_submodule_by_linear D (int_vec_to_rat (γ j) * δ j) y = y}) (by
    rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
    beta_reduce
    rw [← show D.shifted_set (fixed_point_subgroup fun j => int_vec_to_rat (γ j) * δ j) y = _ from Set.ext fun _ => mem_fixed_set_char e]
    exact (A _ _ (L.strong_implies_weak_condition (fixed_point_in_special_set (fun j => unit_mul_closed (group_element_gives_hom (g j)) (i j)) n e))).1.1) fun y n => by
    choose γ g e using (le n).2
    have : ∀ j, map_submodule_by_linear D (int_vec_to_rat (γ j)⁻¹ * δ j) y = y := fun j => by rw [transitivity_of, e, of_scalar_gamma, action_inv_right]
    exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, (le n).1, this⟩, rfl⟩, element_in_closure ⟨(le n).1, this⟩⟩
  obtain ⟨β, u, x, n, rfl⟩ := sub (ge (element_in_closure (element_in_universe_set m)))
  refine sub.trans ?_
  rintro _ ⟨β', u', y, n', rfl⟩
  refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, (mem_fixed_set_char h).2 ⟨scaled_sum_in_lattice u n'.1, fun j => ?_⟩, by rw [action_composition_group_action_height_bounds_2, action_inv_right]⟩
  obtain ⟨ε, v, e⟩ := l j β u
  have k : ∀ y, map_submodule_by_linear D (int_vec_to_rat (γ j) * δ j) y = y → multiplicative_action_instance (β * γ j) (map_submodule_by_linear D (δ j) y) = multiplicative_action_instance β y := fun y a => by
    rw [action_composition_group_action_height_bounds_2, ← of_scalar_gamma (γ j), ← transitivity_of, a]
  rw [local_transfer j β ε y e, action_separates_elements v (mul_mem (set_antitone_in_M block_matrix_type u) (g j)) (matvec_mem_S (i j) n.1)
    ((local_transfer j β ε x e).symm.trans ((h j).trans (k x (n.2 j)).symm)), k y (n'.2 j)]
end

theorem six_zero_instance (ad : independence_union_theorem) {A κ ι : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯 𝓕 k₀} (G : homogeneous_eval_condition X θ 𝒯 𝓕 k₀) (S : Finset ι)
    {W : ι → Set A} {d C : ι → ℕ} {e δ₀ : ℕ} (h : ∀ i ∈ S, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (W i) ∧ W i ⊆ Y ∧ (∀ j ∈ S, W i ⊆ W j → i = j) ∧
      ∀ k, independent_on_Z (𝓕 (w * (k + C i))) (W i) (d i * (k + e).choose e)) (u : cyclic_vector_property_cartan_subalgebra_spectral 𝓕 Y e δ₀) :
    ∑ i ∈ S, d i ≤ e.factorial * (2 * w + 1) ^ e * δ₀ := by
  obtain ⟨C₁, a⟩ := ad A κ X θ 𝒯 𝓕 k₀ G _ (fun t => W (S.equivFin.symm t)) (fun t => (h _ (Subtype.mem _)).1) fun t t' b =>
    S.equivFin.symm.injective (Subtype.ext ((h _ (Subtype.mem _)).2.2.1 _ (Subtype.mem _) b))
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse⟩ : ∃ K, C₁ ≤ K ∧ ∀ i ∈ S, C i ≤ K := ⟨C₁ + S.sup C, Nat.le_add_right _ _, fun i m =>
    (Finset.le_sup m).trans (Nat.le_add_left _ _)⟩
  have b := m_le_mprime (a (w * (2 * K)) (fun t => d (S.equivFin.symm t) * (2 * K - C (S.equivFin.symm t) + e).choose e) fun t => by
    have := (h _ (S.equivFin.symm t).2).2.2.2 (2 * K - C (S.equivFin.symm t))
    rwa [Nat.sub_add_cancel ((matrix_left_inverse _ (Subtype.mem _)).trans (by omega))] at this)
    (separates_monotone (u _) subset_rfl (Set.iUnion_subset fun t => (h _ (Subtype.mem _)).2.1) le_rfl)
  rw [S.equivFin.symm.sum_comp fun i : S => d i * (2 * K - C i + e).choose e,
    Finset.sum_coe_sort S fun i => d i * (2 * K - C i + e).choose e] at b
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos K.succ_pos e)
  calc _ ≤ e.factorial * ∑ i ∈ S, d i * (2 * K - C i + e).choose e := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i m => ?_
        rw [mul_left_comm, ← Nat.ascFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by have := matrix_left_inverse i m; omega) _).trans (Nat.pow_succ_le_ascFactorial _ _))
    _ ≤ e.factorial * (δ₀ * ((2 * w + 1) * (K + 1)) ^ e) := Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by nlinarith) _)))
    _ = _ := by rw [mul_pow, Nat.succ_eq_add_one]; ring

theorem invariant_fixed_under (cn : image_density_property) (ch : group_action_analytic_solution.domain_topology_conditions) (fin2_to_int_embedding : base_case_zero_polys) (ad : independence_union_theorem) (dg : cocycle_vanishing) (ind : interpolation_property) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (le_H_plus_one_times_pi : F.gram_matrix_determinant)
    (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) : T_property_with_injective_weight_bound := by
  refine fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), fun D w r z Δ N M m x δ nn E M0 dvd_map h inj => ?_⟩
  classical
  obtain ⟨c, -⟩ := ch D
  have block_matrix_type := (dvd_mul_right 3 _).trans dvd_map
  obtain ⟨-, -, -, w_is_grade_zero, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := mul_e2_eq_self D M M0 block_matrix_type
  obtain ⟨K, G⟩ := existence_of_k_zero_for_base b
  have I := fun i j => equiv_bounded_iff ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, matrix_int_cast _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ matrix_Z_def D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.tag_of M, ∃ β ∈ D.tag_of 3, δ i j * int_vec_to_rat γ = int_vec_to_rat β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := galois_image_membership (I i j) ⟨_, a1 i j⟩ (a2 i j) dvd_map (unit_in_set_implies_coprime g)
    obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (unit_mul_closed (unit_mul_closed (I i j) (group_element_gives_hom g)) (inv_unit_closed (I i j))) s1 s2
    exact ⟨β, bound_iterated, by rw [k_leq_R_bound, nonsing_inv_mul_cancel_right _ _ (det_unit_of (I i j))]⟩
  have am := fun i => fixed_point_in_special_set (I i) (h i).1 fun j => ((h i).2 j).2.2
  have max_bound_bounded_arithmetic_instances_3_2 := fun i => maximal_special_set_exists (I i) (l i) al unit_shift_lemma p2 M0 block_matrix_type b (h i).1 fun j => ((h i).2 j).2.2
  have good_dim := fun i => (al D M _ θ 𝒯 M0 block_matrix_type b _ _ (L.strong_implies_weak_condition (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 block_matrix_type b ⊤ D.y₀ ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
  rw [show jet_universe_contains_special_set (D.tag_of M) (D.shifted_set ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact scaled_sum_in_lattice g n.1)
    fun y n => element_in_closure ⟨n, L.mem_real_span_top⟩] at t1 t2
  have de : D.product_height ⊤ D.y₀ = W.derivation_as_end D := by rw [data_bundle_almost_complex_lattice_automorphic.product_height, inf_eq_right.2 fun _ _ => L.mem_real_span_top]; rfl
  have auxiliary_existence_result : ∀ i e, cyclic_vector_property_cartan_subalgebra_spectral (F_S_inverse D (D.tag_of M)) (⋃₀ {W | matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) W = e ∧ Maximal (fun W => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) W ∧ W ⊆ definable_by_bounded_degree_polynomials (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.product_height ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := special_set_as_common_zeros (I i) (l i) cn c E block_matrix_type
    rw [← v, ← t2]
    refine fin2_to_int_embedding _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) w_is_grade_zero fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.uniform_bound_product_norm y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, subset_reverses_with_subgroup_order (set_antitone_in_M block_matrix_type) (E.theta_specialization a), a0⟩
  choose d C _ d1 d2 _ using fun i => auxiliary_diophantine_approximation_main dg ind le_H_plus_one_times_pi E ⟨M0, block_matrix_type, le_rfl, set_antitone_in_M block_matrix_type⟩ (L.strong_implies_weak_condition (am i)) fun k =>
    separates_monotone (auxiliary_existence_result i _ k) subset_rfl (fun y n => ⟨_, ⟨good_dim i, max_bound_bounded_arithmetic_instances_3_2 i⟩, element_in_closure n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have two_pow_le_ack_three : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.product_height (fixed_point_subgroup (δ i)) (x i),
    Nat.lt_succ_of_le (dimension_monotone_in_submodule.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (two_pow_le_ack_three _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have zeta_eval_triple : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → definable_by_bounded_degree_polynomials (δ i') ⊆ definable_by_bounded_degree_polynomials (δ i) :=
    fun i i' e => special_set_monotone fun j => by
      obtain ⟨S, s1, s2⟩ := congruent_mod_integer_matrix_subring.1 (transfer_structure_congruence.approx_cong_of_dvd dvd_map (congruent_mod_N_iff_map_zmod.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := rat_matrix_smul_cancel ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (M := 3) (unit_mul_closed (I i j) (inv_unit_closed (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (det_unit_of (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, bound_iterated, by rw [k_leq_R_bound, nonsing_inv_mul_cancel_right _ _ (det_unit_of (I i' j))]⟩
  have k : ∀ i, _ → D.product_height (fixed_point_subgroup (δ i)) (x i) = D.product_height (fixed_point_subgroup (δ i₀)) (x i₀) ∧ definable_by_bounded_degree_polynomials (δ i) = definable_by_bounded_degree_polynomials (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (zeta_eval_triple _ _ u.1.symm).antisymm (zeta_eval_triple _ _ u.1)⟩
  refine (six_zero_instance (w := w) (C := C) ad G _ (fun i u => ?_) (auxiliary_existence_result i₀ (D.product_height (fixed_point_subgroup (δ i₀)) (x i₀)))
    (W := fun i => jet_universe_contains_special_set (D.tag_of M) (D.shifted_set (fixed_point_subgroup (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(max_bound_bounded_arithmetic_instances_3_2 i).1.1, Set.subset_sUnion_of_mem ⟨(good_dim i).trans e1, e2 ▸ max_bound_bounded_arithmetic_instances_3_2 i⟩, fun j v le => inj (le.antisymm ((max_bound_bounded_arithmetic_instances_3_2 i).2
      ⟨(max_bound_bounded_arithmetic_instances_3_2 j).1.1, (max_bound_bounded_arithmetic_instances_3_2 j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (element_in_closure n)⟩
  · have lift_map_x : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left lift_map_x t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (dimension_monotone_in_submodule.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (dimension_monotone_in_submodule.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (two_pow_le_ack_three _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (dimension_monotone_in_submodule.trans nn) 2)))

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
