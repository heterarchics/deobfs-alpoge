import Proofs.group_action_eigenspace
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.Ab
open Matrix
open L (parabolic_automorphism_structure gl_int_to_matrix_R field_property_instance)
open frobenius_lift_framework (is_clearable_by_scaling map_int_to_rat)
open W (integrality_conditions_main embedding_data_automorphic_transfer_framework irreducibility_and_nonzero)
open lie_adjugation_intertwining (filtration_pair covering_by_dependence torus_chart_compatibility schmidt_subspace_conditions cyclic_vector_property_cartan_subalgebra_spectral F_S_inverse fixed_point_subgroup dependent_on_Z T_property_with_injective_weight_bound vanishing_order_growth modular_forms_axiom)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {M N d d' : ℕ} {x y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {a g : algebraic_group_decomposition D.n} {γ : gl_int D.n}
  {Ξ h_dense_subspace : Set (vec_2 D.n ℝ)} {δ : algebraic_group_decomposition D.n × algebraic_group_decomposition D.n}
variable (cn : image_density_property)
include cn
variable (up : vanishing_order_growth) (theta_specialization : modular_forms_axiom) {w r Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (E : embedding_data_automorphic_transfer_framework D 3 w z Δ) (lv : filtration_pair D Γ M)
include up theta_specialization E lv
section
variable (n : D.compatible_tau_lie U x) (pr : D.product_height U x < good_dim D.L D.y₀) (dg : schmidt_subspace_conditions D (D.tag_of 3) U x d)
include n pr dg
end
omit E lv
theorem smoothness_transfer_to_T_property [fast_growing_bounds_algebraic.T.Sc] (fx : almost_complex_lattice_automorphic.lie_adjugation_intertwining.T.T_property_with_injective_weight_bound) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.orbit_covering_bound := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | triangular_action_conditions
  · exact dim_monotone_subset empty_set_zero_dim (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have two_pow_le_ack_three : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ symplectic_structure (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => jet_universe_contains_special_set (D.tag_of (3 * N ^ 2)) (D.shifted_set (fixed_point_subgroup (evaluate_group_homomorphism_at_point (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.good_sequence_properties (fixed_point_subgroup (evaluate_group_homomorphism_at_point (δ i))) (x i) ∧ schmidt_subspace_conditions D (D.tag_of 3) (fixed_point_subgroup (evaluate_group_homomorphism_at_point (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => evaluate_group_homomorphism_at_point (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨Q_leq_hom_subgroup (h1 _ g t).1, (h1 _ g t).2, v.1⟩, Q_leq_hom_subgroup (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (set_antitone_in_M (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, covering_by_dependence D Γ {y | ∃ δ, symplectic_structure δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ integrality_conditions_main g⁻¹.1 '' D.shifted_set (fixed_point_subgroup (evaluate_group_homomorphism_at_point δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := few_optimal_unfold cn m triangular_action_conditions
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, symplectic_structure δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (Q_leq_hom_subgroup (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (Q_leq_hom_subgroup (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine dim_monotone_subset (dim_finite_union_bound ((t ×ˢ t).filter fun δ => symplectic_structure δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ integrality_conditions_main g⁻¹.1 '' D.shifted_set (fixed_point_subgroup (evaluate_group_homomorphism_at_point δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have fiber_norm_scaling := L.strong_implies_weak_condition (d2 0).1
    refine dim_monotone_subset (recursive_finset cn up theta_specialization E lv fiber_norm_scaling (compact_preimage_extraction E.pos.1 (Q_leq_hom_subgroup (h1 _ _ u₀).1) (h _ _ u₀).2.1 fiber_norm_scaling fun _ a => fixed_points_iff_every_element_fixes.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨Q_leq_hom_subgroup (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ two_pow_le_ack_three (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, one_le_y_x, y2⟩ := v.2.ge ((mem_fixed_set_char f).2 ⟨m, f⟩)
    have := ((mem_fixed_set_char f).1 one_le_y_x).2.matrix_conjugate (parameterized_level_map γ)
    rw [action_eq_scalar_map, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (vec_2 D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ symplectic_structure δ x ∧ (𝒢 δ).Nonempty) ∧
      jet_universe_contains_special_set (D.tag_of (3 * N ^ 2)) (D.shifted_set (fixed_point_subgroup (evaluate_group_homomorphism_at_point δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 c0_prime_bound using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (vec_2 D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((c0_prime_bound _ (v i)).symm.trans (e.trans (c0_prime_bound _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((theta_specialization D).1 _).ring_hom_agreement_on_vanishing_elements 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((mem_fixed_set_char (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine dim_monotone_subset (dim_finite_union_bound fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : symplectic_structure δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (c0_prime_bound _ v).le ⟨1, one_mem _, _, (mem_fixed_set_char (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one _).symm⟩
  have := ((mem_fixed_set_char f).1 b).2.matrix_conjugate (parameterized_level_map γ)
  rw [action_eq_scalar_map, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, set_antitone_in_M (dvd_mul_right _ _) a, rfl⟩, _,
    (mem_fixed_set_char this).2 ⟨action_eq_scalar_map γ x ▸ group_action_preserves_subset a m, f.matrix_conjugate _⟩, by rw [_root_.mul_inv_rev, matrix_product_composition_filtered_ring_approximation, inverse_matrix_apply_cancel]⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.Ab
