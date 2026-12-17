import Proofs.symplectic_diagonal_extension

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def lie_algebra_set_construction (𝔥 : Lie g) (B : Submodule ℚ (fin_g_coproduct g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Set (triplet_structure (g + (n + 1))) :=
  {T | ∃ τ ∈ h_omega_set 𝔥, ∃ v ∈ span_rational_set ℝ (B : Set (fin_g_coproduct g → ℚ)), ∃ w ∈ span_rational_set ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = scaled_y0 τ (matrix_map_subtype n v) (digit_weighted_with_piecewise_gamma a w)}
def bounded_strip_region (𝔥 : Lie g) (B : Submodule ℚ (fin_g_coproduct g → ℚ)) (v₀ : fin_g_coproduct g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (triplet_structure (g + (n + 1))) :=
  {T | ∃ τ ∈ h_omega_set 𝔥, ∃ v ∈ span_rational_set ℝ (B : Set (fin_g_coproduct g → ℚ)), ∃ w ∈ span_rational_set ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = scaled_y0 τ (matrix_map_subtype n fun i => (v₀ i : ℝ) + v i) (digit_weighted_with_piecewise_gamma a fun j => (w₀ j : ℂ) + w j)}
abbrev integral_extension_automorphism (𝔥 : Lie g) (B : Submodule ℚ (fin_g_coproduct g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Lie (g + (n + 1)) :=
  mk true 𝔥 (B.map (linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n)) (bounded_valuation_data L)
theorem membership_iff_satisfaction {𝔪 : Lie (g + r)} {T₀ : triplet_structure (g + r)} (h : good_sequence_properties 𝔪 T₀) (T : triplet_structure (g + r)) : T ∈ shifted_set 𝔪 T₀ ↔ good_sequence_properties 𝔪 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using add_mem a.2 h.2.2⟩, fun a => ⟨a.1, sub_mem a.2.2 h.2.2⟩⟩
theorem mem_complexify_cone_iff (l1 : inverse_sq_list) {𝔥 : Lie g} {τ : triplet_structure g} : τ ∈ h_omega_set 𝔥 ↔ τ ∈ symm_implies g ∧ cast_to_complex τ ∈ real_span_lie 𝔥 :=
  and_congr_right fun h => ⟨fun ⟨J, a, b⟩ => ((((l1 g).1 τ h).2.2.2.2 J).1 b) ▸ a,
    fun a => ⟨_, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩
theorem subset_of_symplectic_diagonal_extension {𝔥 : Lie g} {B v₀ L w₀} : exists_decomposition (n := n) 𝔥 B v₀ L w₀ ⊆ convex_set_univ g n := by
  rintro p ⟨a, -, w, -, e⟩
  exact ⟨a.1, fun j => by rw [e]; exact exp_ne_zero _⟩

structure good_element_structure_graded_factorization_step : Prop where
  H : derivation_basis_structure
  l1 : inverse_sq_list
  choice_cp_log_q_bound : analytic_coordinate_subalgebra
  lie_algebra_decomp : axiom_dimension_formula
  action_preserves_subspace_and_rank : axiom_equivariance
  transfer_integral_closure : orbit_stabilizer_axioms
  galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra
  stabilizer_axioms : stabilizer_classification_axioms
  chart_existence_3 : chart_existence_theta_series_lie_algebra
  analytic_range_cont : analytic_range_containment
  bound_iterated : germ_valuation_axioms
namespace good_element_structure_graded_factorization_step
variable (Y : good_element_structure_graded_factorization_step)
include Y
theorem of_symm_c (b : is_product_function g r ℚ) {c : neighborhood_structure r ℚ} (h : c.IsSymm) : stabilizes_low_vectors (six_zero_instance 1 b c) :=
  (((Y.H.double_poly_map g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem spiece_action_decomposition {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : is_product_function g r ℝ) {s : triplet_structure r} (hs : s.IsSymm) (b : is_product_function g r ℚ) {c : neighborhood_structure r ℚ}
    (h : c.IsSymm) : mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c) (scaled_y0 τ v s) = scaled_y0 τ (v + map_to_real_x b) (s + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) v)) ∧
      (s + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) v)).IsSymm := by
  have e : toR (1 : matrix_over g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have a := ((Y.H.ad_J_is_idempotent_cubed g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h
  have b' := Y.H.quadratic_form_symmetry_parabolic_decomposition 1 b h v
  rw [coprimality_of_Z_up] at b'
  rw [e, Matrix.one_mul] at a b'
  rw [((Y.H.choice_q_H_pi_bound g).2.2.1 τ).1] at a
  exact ⟨a, hs.add (preserves_symmetry_siegel_parabolic_covering b')⟩
theorem trans {α : matrix_over (g + r) ℚ} (p : stabilizes_low_vectors α) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : good_sequence_properties 𝔩 T) (u : pair_well_formed g 𝔲 ≤ 𝔩) :
    ∃ coset_elem, good_sequence_properties coset_elem (mobius_transform_matrix_quadratic_form_bounds α T) ∧ pair_well_formed g 𝔲 ≤ coset_elem ∧ mobius_transform_matrix_quadratic_form_bounds α '' shifted_set 𝔩 T = shifted_set coset_elem (mobius_transform_matrix_quadratic_form_bounds α T) ∧ product_height coset_elem (mobius_transform_matrix_quadratic_form_bounds α T) = product_height 𝔩 T := by
  obtain ⟨coset_elem, j⟩ := (Y.action_preserves_subspace_and_rank _ _ p.1).1 𝔩
  obtain ⟨-, x, y, z⟩ := ((Y.galois_analytic_div g r _ p).2.2.2 𝔩 coset_elem j).2.2 T a.1
  refine ⟨coset_elem, x a, fun A hA => ?_, y, z⟩
  have d := SymplecticGroup.symplectic_det p.1
  have e : α * (α⁻¹ * A * α) * α⁻¹ = A := by
    rw [Matrix.mul_assoc α⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ d, Matrix.mul_nonsing_inv_cancel_right _ _ d]
  have k := (j _).1 (u (((Y.galois_analytic_div g r _ p).2.1 𝔲 (α⁻¹ * A * α)).2 (by rw [e]; exact hA)))
  rwa [e] at k
theorem complex_shift_existence {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) (v₀ : fin_g_coproduct g → ℚ) (a₀ : ℚ) (w₀ : Fin n → ℚ) : ∃ t : ℂ, ∀ a w,
    mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 (matrix_map_subtype n v₀) (digit_weighted_with_piecewise_gamma a₀ w₀)) (scaled_y0 τ (matrix_map_subtype n v) (digit_weighted_with_piecewise_gamma a w)) =
      scaled_y0 τ (matrix_map_subtype n fun i => (v₀ i : ℝ) + v i) (digit_weighted_with_piecewise_gamma (a + t) fun j => (w₀ j : ℂ) + w j) := by
  obtain ⟨t, ht⟩ := mul_is (n := n) (fun i => (v₀ i : ℝ)) v
  have e1 : map_to_real_x (matrix_map_subtype n v₀) = matrix_map_subtype n fun i => (v₀ i : ℝ) := hankel_matrix_map_commutes _ Rat.cast_zero v₀
  have e2 : map_to_real_x (digit_weighted_with_piecewise_gamma a₀ w₀) = digit_weighted_with_piecewise_gamma (a₀ : ℝ) fun j => (w₀ j : ℝ) := matrix_map_compat (Rat.castHom ℝ) a₀ w₀
  have g_inverse_lipschitz : ∀ (a : ℝ) (w : Fin n → ℝ), real_cast_bound_at_level (digit_weighted_with_piecewise_gamma a w) = digit_weighted_with_piecewise_gamma (a : ℂ) fun j => (w j : ℂ) := matrix_map_compat ofRealHom
  refine ⟨(((a₀ : ℝ) + 2⁻¹ * t : ℝ) : ℂ), fun a w => ?_⟩
  rw [(Y.spiece_action_decomposition hτ _ (is_symm_symplectic_diagonal_extension a w) _ (is_symm_symplectic_diagonal_extension a₀ w₀)).1, e1, e2, ht, scaling_commutes_with_operator, additive_zmod_telemetry_and_teichmuller_units, g_inverse_lipschitz, additive_zmod_telemetry_and_teichmuller_units, ← hankel_matrix_additive]
  congr 2
  · exact add_comm _ _
  · funext j
    simp [add_comm]
theorem move (𝔥 : Lie g) (B) (v₀ : fin_g_coproduct g → ℚ) (L) (a₀ : ℚ) (w₀ : Fin n → ℚ) :
    mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 (matrix_map_subtype n v₀) (digit_weighted_with_piecewise_gamma a₀ w₀)) '' lie_algebra_set_construction 𝔥 B L = bounded_strip_region 𝔥 B v₀ L w₀ := by
  ext T
  constructor
  · rintro ⟨_, ⟨τ, hτ, v, boolean_component_weight, w, hw, a, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := Y.complex_shift_existence hτ.1 v v₀ a₀ w₀
    exact ⟨τ, hτ, v, boolean_component_weight, w, hw, _, ht a w⟩
  · rintro ⟨τ, hτ, v, boolean_component_weight, w, hw, a, rfl⟩
    obtain ⟨t, ht⟩ := Y.complex_shift_existence hτ.1 v v₀ a₀ w₀
    exact ⟨_, ⟨τ, hτ, v, boolean_component_weight, w, hw, a - t, rfl⟩, by rw [ht, sub_add_cancel]⟩
theorem membership_in_extended_lie {𝔥 : Lie g} {B L} (t : principal_element_conditions (r := r) 𝔥 B L) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : is_product_function g r ℝ) {s : triplet_structure r}
    (hs : s.IsSymm) : good_sequence_properties (theta_series_lie_algebra.mk true 𝔥 B L) (scaled_y0 τ v s) ↔ τ ∈ h_omega_set 𝔥 ∧ v ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ s ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L := by
  rw [((Y.stabilizer_axioms g r _ (Y.H.lift_zero_mem hτ v hs)).2.1 𝔥 B L t).1, Y.H.proj_left_inverse hτ v hs, Y.H.representative_v_projection hτ v hs, Y.H.representative_s_projection hτ v hs,
    mem_complexify_cone_iff Y.l1]
  exact and_congr_left' ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, t.1, a.2⟩⟩
theorem satisfaction_iff_in {𝔥 : Lie g} {B : Submodule ℚ (fin_g_coproduct g → ℚ)} {L : Submodule ℚ (Fin n → ℚ)}
    (t : principal_element_conditions 𝔥 (B.map (linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n)) (bounded_valuation_data L)) (T) : good_sequence_properties (integral_extension_automorphism 𝔥 B L) T ↔ T ∈ lie_algebra_set_construction 𝔥 B L := by
  constructor
  · intro a
    obtain ⟨τ, hτ, v, s, hs, rfl⟩ := Y.H.rep a.1
    obtain ⟨x, y, z⟩ := (Y.membership_in_extended_lie t hτ v hs).1 a
    obtain ⟨v', boolean_component_weight, rfl⟩ := mem_real_image_iff.1 y
    obtain ⟨w, hw, a', rfl⟩ := mem_complex_extend_submodule_iff.1 z
    exact ⟨τ, x, v', boolean_component_weight, w, hw, a', rfl⟩
  · rintro ⟨τ, hτ, v, boolean_component_weight, w, hw, a, rfl⟩
    exact (Y.membership_in_extended_lie t hτ.1 _ (is_symm_symplectic_diagonal_extension a w)).2 ⟨hτ, mem_real_image_iff.2 ⟨v, boolean_component_weight, rfl⟩, mem_complex_extend_submodule_iff.2 ⟨w, hw, a, rfl⟩⟩
theorem main_existence_with_rank {𝔥 : Lie g} (h : anti_commuting_with_J 𝔥) {B : Submodule ℚ (fin_g_coproduct g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) (v₀)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀) {τ} (hτ : τ ∈ h_omega_set 𝔥) : ∃ 𝔪 T, good_sequence_properties 𝔪 T ∧ pair_well_formed g (sub_zero_one n) ≤ 𝔪 ∧
    shifted_set 𝔪 T = bounded_strip_region 𝔥 B v₀ L w₀ ∧ 2 * product_height 𝔪 T = 2 * matrix_quadratic_form_bounds.product_height 𝔥 τ + Module.finrank ℚ (B.map (linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n)) +
      2 * Module.finrank ℚ (bounded_valuation_data L) := by
  have t := three_way_shifted_sum h hB L
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := (Y.H.m1 g (n + 1)).2.2.2 true _ _ _ t
  have a := (Y.satisfaction_iff_in t _).2 ⟨τ, hτ, 0, zero_mem _, 0, zero_mem _, 0, rfl⟩
  obtain ⟨𝔪, x, y, z, d⟩ := Y.trans (Y.of_symm_c (matrix_map_subtype n v₀) (is_symm_symplectic_diagonal_extension 0 w₀)) (𝔲 := sub_zero_one n) a fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((Y.H.m1 g (n + 1)).2.2.1 _ A).1 hA
    exact (matrix_right_inverse _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_left hS, rfl⟩
  refine ⟨𝔪, _, x, y, ?_, ?_⟩
  · rw [← z, ← Y.move 𝔥 B v₀ L 0 w₀]
    exact congrArg _ (Set.ext fun T => (membership_iff_satisfaction a T).trans (Y.satisfaction_iff_in t T))
  · have := (((Y.stabilizer_axioms g (n + 1) _ a.1).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ ((matrix_right_inverse _).2
      ⟨1, fun e => absurd e (by decide), 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2
      (((Y.transfer_integral_closure g (n + 1)).2.2 _ a.1).2.2.1 _ a).1).2.2
    rw [matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, Y.H.proj_left_inverse hτ.1 _ (is_symm_symplectic_diagonal_extension 0 0)] at this
    rw [d]
    exact this
theorem co_eval_formula (M : ℕ) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (x : fin_g_coproduct g → ℝ) (u : Fin n → ℂ) :
    co M (reindexed_product_function (τ, affine_transform τ x, fun j => exp_decay_factor (u j))) = co M (scaled_y0 τ (matrix_map_subtype n x) (digit_weighted_with_piecewise_gamma (bounded_mem τ x) u)) := by
  obtain ⟨k, hk⟩ := integer_shift_decomposition u
  rw [theta_shift_identity_siegel_parabolic_covering, hk, single_zero_one_eq, add_right_comm, additive_zmod_telemetry_and_teichmuller_units 0 _ u, zero_add, add_zero]
  have s1 := is_symm_symplectic_diagonal_extension (bounded_mem τ x) u
  have s2 := s1.add (is_symm_symplectic_diagonal_extension 0 fun j => (k j : ℂ))
  funext o
  rw [(((Y.bound_iterated g _).1 _ (Y.H.lift_zero_mem hτ _ s1)).2.2.2 M o).1, (((Y.bound_iterated g _).1 _ (Y.H.lift_zero_mem hτ _ s2)).2.2.2 M o).1,
    Y.H.proj_left_inverse hτ _ s1, Y.H.proj_left_inverse hτ _ s2, Y.H.representative_v_projection hτ _ s1, Y.H.representative_v_projection hτ _ s2, Y.H.representative_s_projection hτ _ s1, Y.H.representative_s_projection hτ _ s2, exp_int_one]
variable {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}
theorem iff_decomposition (D : cell_lifting_data g (n + 1) M (sub_zero_one n)) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (x : fin_g_coproduct g → ℝ) (u : Fin n → ℂ) {T}
    (hT : T ∈ extended_siegel_domain g (n + 1)) : valid_params_probabilistic_independence_bounds (D.θ (reindexed_product_function (τ, affine_transform τ x, fun j => exp_decay_factor (u j)))) (D.θ T) ↔
      ∃ γ ∈ star_preserves_lie_bracket g (n + 1) M, ∃ a, T = multiplicative_action_instance γ.1 (scaled_y0 τ (matrix_map_subtype n x) (digit_weighted_with_piecewise_gamma a u)) := by
  have s1 := is_symm_symplectic_diagonal_extension (bounded_mem τ x) u
  have m := Y.H.lift_zero_mem hτ (matrix_map_subtype n x) s1
  have k : ∀ t : ℂ, scaled_y0 τ (matrix_map_subtype n x) (digit_weighted_with_piecewise_gamma (bounded_mem τ x) u) + corner_pair g (t • single 0 0 1) = scaled_y0 τ (matrix_map_subtype n x) (digit_weighted_with_piecewise_gamma (bounded_mem τ x + t) u) :=
    fun t => by rw [← Y.H.additive_in_weights hτ _ s1, single_zero_one_eq, additive_zmod_telemetry_and_teichmuller_units, add_zero]
  rw [cell_lifting_data.θ, cell_lifting_data.θ, Y.co_eval_formula M hτ, D.sep _ m T hT, (((Y.transfer_integral_closure g _).2.2 _ m).2.2.2.2.2 _ D.symm).2.2.2, scalar_extend_eq_span_single]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, h, rfl⟩, e⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨_, by rw [e, k]⟩
  · rintro ⟨a, e⟩
    exact ⟨_, ⟨_, Submodule.mem_span_singleton.2 ⟨a - bounded_mem τ x, rfl⟩, by rw [k, add_sub_cancel]⟩, e⟩
theorem up_computation_formula (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g (n + 1) M 𝒯) (D : cell_lifting_data g (n + 1) M (sub_zero_one n)) (𝔥 : Lie g) (B v₀ L w₀) :
    up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function (exists_decomposition 𝔥 B v₀ L w₀) = jet_universe_contains_special_set (star_preserves_lie_bracket g (n + 1) M) (bounded_strip_region 𝔥 B v₀ L w₀) := by
  ext T
  constructor
  · rintro ⟨hT, ⟨τ, z, y⟩, ⟨hτ, ⟨v, boolean_component_weight, e⟩, w, hw, e'⟩, p⟩
    obtain rfl : z = affine_transform τ fun i => (v₀ i : ℝ) + v i := e
    obtain rfl : y = fun j => exp_decay_factor ((w₀ j : ℂ) + w j) := e'
    obtain ⟨γ, hγ, a, e⟩ := (Y.iff_decomposition D (τ := τ) hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).1 p
    exact ⟨γ, hγ, _, ⟨τ, hτ, v, boolean_component_weight, w, hw, a, rfl⟩, e⟩
  · rintro ⟨γ, hγ, _, ⟨τ, hτ, v, boolean_component_weight, w, hw, a, rfl⟩, rfl⟩
    have hT := Y.H.action_preserves_parabolic ((graded_alg_hom_iterated.mem γ).1 hγ).1 (Y.H.lift_zero_mem hτ.1 (matrix_map_subtype n fun i => (v₀ i : ℝ) + v i)
      (is_symm_symplectic_diagonal_extension a fun j => (w₀ j : ℂ) + w j))
    exact ⟨hT, (τ, affine_transform τ fun i => (v₀ i : ℝ) + v i, fun j => exp_decay_factor ((w₀ j : ℂ) + w j)), ⟨hτ, ⟨v, boolean_component_weight, rfl⟩, w, hw, rfl⟩,
      (Y.iff_decomposition D hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).2 ⟨γ, hγ, a, rfl⟩⟩
theorem eval_eq_top_at_zero {𝔰 : Lie g} (h : h_omega_set 𝔰 = symm_implies g) : convex_set_univ g n = exists_decomposition 𝔰 ⊤ 0 ⊤ 0 := by
  refine le_antisymm ?_ subset_of_symplectic_diagonal_extension
  rintro ⟨τ, z, y⟩ ⟨hτ, hy⟩
  have t : delta_i (reindexed_product_function (n := 0) (τ, z, 0)) = τ := by ext i j; simp [delta_i, reindexed_product_function]
  have m : reindexed_product_function (n := 0) (τ, z, 0) ∈ extended_siegel_domain g (0 + 1) :=
    ⟨(Matrix.IsSymm.fromBlocks hτ.1 rfl (isSymm_diagonal _)).submatrix _, by
      have : delta_i (reindexed_product_function (n := 0) (τ, z, 0)) ∈ symm_implies g := by rw [t]; exact hτ
      exact this⟩
  have e := ((Y.H.ad_J_is_idempotent_cubed g _).1 _ m).1
  rw [t] at e
  generalize abs_ev (reindexed_product_function (n := 0) (τ, z, 0)) = v at e
  refine ⟨h.ge hτ, ⟨fun i => v i 0, span_bounded_elements _, funext fun i => ?_⟩, fun j => log (y j) / (2 * Real.pi * I), span_bounded_elements _,
    funext fun j => ?_⟩
  · have := congrFun (congrFun e (Fin.castAdd _ i)) (Fin.natAdd g 0)
    simp only [scaled_y0, reindexed_product_function, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₂] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_add]
    exact this.symm
  · simp only [Pi.zero_apply, Rat.cast_zero, zero_add, exp_decay_factor]
    rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (hy j)]
theorem image_measure_invariance (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {γ : multiplicative_submultiplicative (g + r)} (hγ : γ ∈ star_preserves_lie_bracket g r M) {X : Set (triplet_structure (g + r))} (hX : X ⊆ extended_siegel_domain g r) :
    jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (multiplicative_action_instance γ.1 '' X) = jet_universe_contains_special_set (star_preserves_lie_bracket g r M) X := by
  have p := fun δ (h : δ ∈ star_preserves_lie_bracket g r M) => ((graded_alg_hom_iterated.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, hδ, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, x, hx, (Y.H.bounded_mul_F (p _ hγ) (p _ hδ) (hX hx)).symm⟩
  · rintro ⟨δ, hδ, x, hx, rfl⟩
    have k := mul_mem hδ (inv_mem hγ)
    refine ⟨_, k, _, ⟨x, hx, rfl⟩, ?_⟩
    rw [← Y.H.bounded_mul_F (p _ hγ) (p _ k) (hX hx), inv_mul_cancel_right]
theorem exists_containment_preservation {γ : multiplicative_submultiplicative (g + r)} (p : fixes_low_vectors γ) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : good_sequence_properties 𝔩 T) (u : pair_well_formed g 𝔲 ≤ 𝔩) :
    ∃ coset_elem T', good_sequence_properties coset_elem T' ∧ pair_well_formed g 𝔲 ≤ coset_elem ∧ multiplicative_action_instance γ.1 '' shifted_set 𝔩 T = shifted_set coset_elem T' := by
  obtain ⟨coset_elem, x, y, z, -⟩ := Y.trans ((Y.H.double_poly_map g r).2.2.1 γ p).1 a u
  rw [show multiplicative_action_instance γ.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) from funext (action_via_norm _)]
  exact ⟨coset_elem, _, x, y, z⟩
theorem exists_subalgebra_with_measure_equality (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {𝔲 : Sub r} {𝔩 𝔪 : Lie (g + r)} {T T₀} (a : good_sequence_properties 𝔩 T) (u : pair_well_formed g 𝔲 ≤ 𝔩) (a₀ : good_sequence_properties 𝔪 T₀)
    (u₀ : pair_well_formed g 𝔲 ≤ 𝔪) (h : jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔩 T) ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔪 T₀)) :
    ∃ coset_elem T', good_sequence_properties coset_elem T' ∧ pair_well_formed g 𝔲 ≤ coset_elem ∧ shifted_set coset_elem T' ⊆ shifted_set 𝔪 T₀ ∧ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔩 T) = jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set coset_elem T') := by
  have one : ∀ T : triplet_structure (g + r), multiplicative_action_instance (1 : multiplicative_submultiplicative (g + r)).1 T = T := fun T => by
    rw [action_via_norm, show omega_is_good (1 : multiplicative_submultiplicative (g + r)).1 = 1 from poly_q.ring_hom_one_matrix_quadratic_form_bounds_2]; exact ((Y.H.choice_q_H_pi_bound _).2.2.1 T).1
  have top_divides_y0 : ∀ {𝔨 : Lie (g + r)} {T}, good_sequence_properties 𝔨 T → compatible_tau_lie 𝔨 T := fun a => (((Y.transfer_integral_closure g r).2.2 _ a.1).2.2.1 _ a).1
  have : Countable (matrix_over (g + r) ℤ) := inferInstanceAs (Countable (fin_g_coproduct (g + r) → fin_g_coproduct (g + r) → ℤ))
  obtain ⟨D, Φ, Ξ, c⟩ := Y.chart_existence_3 g r 𝔩 T (top_divides_y0 a)
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, -, n0_mul_pow_three_le_no⟩ := c.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, k⟩ := Y.analytic_range_cont g r _ D Φ ((fun γ : multiplicative_submultiplicative (g + r) => multiplicative_action_instance γ.1 '' shifted_set 𝔪 T₀) '' (star_preserves_lie_bracket g r M : Set _)) one_le_I_one
    (one_le_two_pow_nat.isConnected ⟨0, positive_definite_preserved_by⟩) c.analytic ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔨, T', x, -, z⟩ := Y.exists_containment_preservation ((graded_alg_hom_iterated.mem γ).1 hγ).1 a₀ u₀
      exact ⟨𝔨, T', top_divides_y0 x, z⟩) (fun T hT => (n0_mul_pow_three_le_no.le hT).1)
    ⟨0, positive_definite_preserved_by, Filter.mem_of_superset (one_le_I_one.mem_nhds positive_definite_preserved_by) fun w hw => by
      obtain ⟨γ, hγ, x, hx, e⟩ := h ⟨1, one_mem _, Φ w, n0_mul_pow_three_le_no.le ⟨w, hw, rfl⟩, (one _).symm⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, x, hx, e.symm⟩⟩
  have p := ((graded_alg_hom_iterated.mem γ).1 hγ).1
  obtain ⟨coset_elem, T', x, y, z⟩ := Y.exists_containment_preservation (fixes_low_vectors.action_preserves_membership p) a u
  refine ⟨coset_elem, T', x, y, ?_, by rw [← z, Y.image_measure_invariance graded_alg_hom_iterated (inv_mem hγ) fun T hT => hT.1]⟩
  rw [← z]
  rintro _ ⟨T₁, h₁, rfl⟩
  obtain ⟨T₂, h₂, rfl⟩ := k (n0_mul_pow_three_le_no.ge h₁)
  rw [← Y.H.bounded_mul_F p (fixes_low_vectors.action_preserves_membership p) h₂.1, inv_mul_cancel, one]
  exact h₂
theorem adjusted_value {𝔩 : Lie (g + (n + 1))} {T} (a : good_sequence_properties 𝔩 T) (u : pair_well_formed g (sub_zero_one n) ≤ 𝔩) {𝔰 : Lie g} {B₀ x₀ L₀ y₀}
    (h : shifted_set 𝔩 T ⊆ bounded_strip_region 𝔰 B₀ x₀ L₀ y₀) : ∃ (𝔥 : Lie g) (B : Submodule ℚ (fin_g_coproduct g → ℚ)) (v₀ : fin_g_coproduct g → ℚ)
      (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (h_omega_set 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
        shifted_set 𝔩 T = bounded_strip_region 𝔥 B v₀ L w₀ := by
  obtain ⟨v₀, s₀, witt_trunc_lift, hw⟩ := (Y.stabilizer_axioms g _ T a.1).1
  obtain ⟨𝔨, x, y, z, -⟩ := Y.trans (Y.of_symm_c v₀ witt_trunc_lift) a u
  have back : mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 (-v₀) (-s₀)) '' shifted_set 𝔨 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v₀ s₀) T) = shifted_set 𝔩 T := by
    have e : six_zero_instance (1 : matrix_over g ℚ) (-v₀) (-s₀) * six_zero_instance 1 v₀ s₀ = 1 := by
      rw [(((Y.H.double_poly_map g _).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((Y.H.double_poly_map g _).1 ℚ).2.1]
      congr 1 <;> simp [make_tuple]
    rw [← z, Set.image_image]
    refine (Set.image_congr fun T' hT' => ?_).trans (Set.image_id _)
    rw [← ((Y.H.galois_division_valuation g _ T' hT'.1).2.2.2 _ (Y.of_symm_c v₀ witt_trunc_lift)).2.2 _ (Y.of_symm_c (-v₀) witt_trunc_lift.neg), e]
    exact ((Y.H.choice_q_H_pi_bound _).2.2.1 T').1
  have h_sym_replace := witt_trunc_lift.neg
  generalize mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v₀ s₀) T = T' at hw x back
  generalize -v₀ = b at back
  generalize -s₀ = c at back h_sym_replace
  have w := ((Y.transfer_integral_closure g _).2.2 _ x.1).2.1 𝔨 x.2.2 hw
  obtain ⟨t, -, e, -⟩ := (Y.stabilizer_axioms g _ T' x.1).2.2.1 𝔨 x.2.1 (LieSubalgebra.le_normalizer _ w)
  replace e := e w
  have hE : (single 0 0 1 : neighborhood_structure (n + 1) ℚ) ∈ p_ne_two_jet_integral_uniqueness 𝔨 := Submodule.subset_span
    (y (((Y.H.m1 g _).2.2.1 _ _).2 ⟨_, Submodule.subset_span rfl, rfl⟩))
  generalize zeta_eval_pair 𝔨 = 𝔥 at t e
  generalize poly_q_is 𝔨 = B at t e
  generalize p_ne_two_jet_integral_uniqueness 𝔨 = L at t e hE
  subst e
  obtain ⟨τ, hτ, v₁, s₁, hs₁, rfl⟩ := Y.H.rep x.1
  have d := ((Y.membership_in_extended_lie t hτ v₁ hs₁).1 x).1
  have key : ∀ v ∈ B, ∀ s ∈ L, (∀ i (j : Fin n), (v + b) i j.succ = 0) ∧
      (v = 0 → ∀ i j, i ≠ j → (s + c) i j = 0) := fun v boolean_component_weight s hs => by
    have s1 : (s.map (Rat.cast : ℚ → ℂ)).IsSymm := (t.2.1 s hs).map _
    obtain ⟨q_bracket_bound, pm_identity⟩ := Y.spiece_action_decomposition hτ (map_to_real_x v) s1 b h_sym_replace
    obtain ⟨τ', hτ', v', -, w', -, a', ev_negation_identity⟩ := h (back.le ⟨_, (membership_iff_satisfaction x _).2 ((Y.membership_in_extended_lie t hτ (map_to_real_x v) s1).2
      ⟨d, Submodule.subset_span ⟨v, boolean_component_weight, rfl⟩, Submodule.subset_span ⟨s, hs, rfl⟩⟩), q_bracket_bound⟩)
    have four_arg_typed_product := (Y.H.representative_v_projection hτ _ pm_identity).symm.trans ((congrArg abs_ev ev_negation_identity).trans (Y.H.representative_v_projection hτ'.1 _ (is_symm_symplectic_diagonal_extension _ _)))
    have field_extension_rational_function_closure := (Y.H.representative_s_projection hτ _ pm_identity).symm.trans ((congrArg at_5 ev_negation_identity).trans (Y.H.representative_s_projection hτ'.1 _ (is_symm_symplectic_diagonal_extension _ _)))
    refine ⟨fun i j => ?_, fun e i j ne => ?_⟩
    · have : ((v i j.succ : ℚ) : ℝ) + (b i j.succ : ℚ) = 0 := congrFun (congrFun four_arg_typed_product i) j.succ
      rw [Matrix.add_apply]
      exact_mod_cast this
    · rw [e, show map_to_real_x (0 : is_product_function g (n + 1) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero,
        show make_tuple (map_to_real_x b) 0 = 0 by simp [make_tuple], smul_zero, add_zero] at field_extension_rational_function_closure
      have : ((s i j : ℚ) : ℂ) + (((c i j : ℚ) : ℝ) : ℂ) = 0 := (congrFun (congrFun field_extension_rational_function_closure i) j).trans (offdiag_zero _ _ ne)
      rw [Matrix.add_apply]
      exact_mod_cast this
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := key 0 (zero_mem _) 0 (zero_mem _)
  replace matrix_left_inverse := matrix_left_inverse rfl
  rw [zero_add] at matrix_right_inverse matrix_left_inverse
  have eB : (B.comap (linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n)).map (linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n) = B := Submodule.map_comap_eq_self fun v boolean_component_weight =>
    ⟨_, (matrix_last_col_zero_eq fun i j => by simpa [matrix_right_inverse] using (key v boolean_component_weight 0 (zero_mem _)).1 i j).symm⟩
  have eL : bounded_valuation_data (L.comap (zero_linear_map ℚ n)) = L := by
    refine le_antisymm (sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hE)) (Submodule.map_comap_le _ _))
      fun s hs => ?_
    have e := diagonal_symm_decomposition (s := s) fun i j ne => by simpa [matrix_left_inverse i j ne] using (key 0 (zero_mem _) s hs).2 rfl i j ne
    refine mem_extend_submodule_iff.2 ⟨_, ?_, _, e⟩
    have hs' : (digit_weighted_with_piecewise_gamma (s 0 0) fun j => s j.succ j.succ / 2) ∈ L := by rw [← e]; exact hs
    have := L.add_mem hs' (L.smul_mem (-s 0 0) hE)
    rw [single_zero_one_eq, additive_zmod_telemetry_and_teichmuller_units, add_neg_cancel, add_zero] at this
    exact this
  refine ⟨𝔥, B.comap (linear_map_symplectic_diagonal_extension ℚ (fin_g_coproduct g) n), fun i => b i 0, L.comap (zero_linear_map ℚ n), fun j => c j.succ j.succ / 2, ⟨τ, d⟩,
    fun a ha v boolean_component_weight => ?_, ?_⟩
  · have := t.2.2.1 a ha (matrix_map_subtype n v) boolean_component_weight
    rw [hankel_matrix_mul_vector] at this
    exact this
  · rw [← back, ← Y.move _ _ _ _ (c 0 0), ← matrix_last_col_zero_eq matrix_right_inverse, ← diagonal_symm_decomposition matrix_left_inverse]
    refine congrArg _ (Set.ext fun T => (membership_iff_satisfaction x T).trans ?_)
    rw [← Y.satisfaction_iff_in (by rw [eB, eL]; exact t), integral_extension_automorphism, eB, eL]
end good_element_structure_graded_factorization_step
end U

open U in
theorem main_result_conclusion_3 (f_i_nonzero : height_machine_full_bundle) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (chart_existence_3 : chart_existence_theta_series_lie_algebra)
    (analytic_range_cont : analytic_range_containment) (bound_iterated : germ_valuation_axioms) (hb : measurable_bounded_measurable_bounded_integrability) : theta_level_inductive_condition := by
  intro g n M c 𝒯 G D
  have Y : good_element_structure_graded_factorization_step := ⟨⟨f_i_nonzero.gram_det_bounds, f_i_nonzero.diff_order_2, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩, f_i_nonzero.complexification_tensor_lift, f_i_nonzero.analytic_coord_subalg_2, f_i_nonzero.lie_decomp_2, f_i_nonzero.equivariance_axiom, transfer_integral_closure, galois_analytic_div, stabilizer_axioms, chart_existence_3, analytic_range_cont, bound_iterated⟩
  have graded_alg_hom_iterated := hb g (n + 1) M c 𝒯 G
  obtain ⟨τ₀, h₀⟩ := (Y.l1 g).2.2.2
  obtain ⟨-, -, 𝔰, s1, s2, cancellation_mod_three⟩ := (Y.lie_algebra_decomp g τ₀).2.2.2 h₀
  obtain ⟨𝔪, T₀, a₀, u₀, e₀, d₀⟩ := Y.main_existence_with_rank (n := n) s1.2.1 (B := ⊤) (fun _ _ _ _ => trivial) 0 ⊤ 0 (s2.ge h₀)
  have top : up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function (convex_set_univ g n) = jet_universe_contains_special_set (star_preserves_lie_bracket g (n + 1) M) (shifted_set 𝔪 T₀) := by
    rw [Y.eval_eq_top_at_zero s2, Y.up_computation_formula graded_alg_hom_iterated, e₀]
  refine ⟨fun S' => ⟨?_, ?_⟩, 𝔪, T₀, a₀, u₀, top, ?_⟩
  · rintro ⟨h, 𝔩, T, a, u, rfl⟩
    obtain ⟨coset_elem, T', x, y, z, e⟩ := Y.exists_subalgebra_with_measure_equality graded_alg_hom_iterated a u a₀ u₀ (h.trans top.le)
    obtain ⟨𝔥, B, v₀, L, w₀, p, q, e'⟩ := Y.adjusted_value x y (z.trans e₀.le)
    exact ⟨𝔥, B, v₀, L, w₀, p, q, by rw [e, e', Y.up_computation_formula graded_alg_hom_iterated]⟩
  · rintro ⟨𝔥, B, v₀, L, w₀, ⟨τ, hτ⟩, q, rfl⟩
    refine ⟨fun T ⟨a, p, b, e⟩ => ⟨a, p, subset_of_symplectic_diagonal_extension b, e⟩, ?_⟩
    obtain ⟨s_etale_lifting, t1, t2⟩ := (Y.choice_cp_log_q_bound g).2.1
    have e1 : real_span_lie (𝔥 ⊓ s_etale_lifting) = real_span_lie 𝔥 ⊓ real_span_lie s_etale_lifting := by rw [← sInf_pair, (Y.choice_cp_log_q_bound g).1, iInf_pair]
    have e2 : h_omega_set (𝔥 ⊓ s_etale_lifting) = h_omega_set 𝔥 := Set.ext fun τ => by
      rw [mem_complexify_cone_iff Y.l1, mem_complexify_cone_iff Y.l1, e1]
      exact and_congr_right fun h => and_iff_left ((t2 _).2 ((Y.l1 g).1 τ h).2.1)
    obtain ⟨h_move_result, T', a, u, e, -⟩ := Y.main_existence_with_rank (𝔥 := 𝔥 ⊓ s_etale_lifting) (fun A hA => (t1 A).1 hA.2) (fun a ha => q a ha.1) v₀ L w₀ (e2.ge hτ)
    exact ⟨h_move_result, T', a, u, by rw [Y.up_computation_formula graded_alg_hom_iterated, e, bounded_strip_region, bounded_strip_region, e2]⟩
  · rw [cancellation_mod_three, finrank_realified_top_eq_2g, finrank_extend_top_eq_n_plus_1] at d₀
    omega

end theta_series_lie_algebra.siegel_parabolic_covering
