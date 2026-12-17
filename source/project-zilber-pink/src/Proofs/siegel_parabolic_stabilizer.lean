import Proofs.embedded_subgroup_embedding

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (multiplicative_submultiplicative g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}

def symplectic_structure {G : ℕ} {ι : Type} (e : ι → fin_g_coproduct G → ℤ) : Subgroup (multiplicative_submultiplicative G) where
  carrier := {γ | ∀ j, γ.1 *ᵥ e j = e j}
  one_mem' := fun _ => one_mulVec _
  mul_mem' := fun a b j => by rw [Submonoid.coe_mul, ← mulVec_mulVec, b j, a j]
  inv_mem' := fun {γ} a j => by
    conv_lhs => rw [← a j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
    exact one_mulVec _
def tower_fixed_subgroup (H : derivation_basis_structure) (Γ : Subgroup (multiplicative_submultiplicative g)) (n : ℕ) : Subgroup (multiplicative_submultiplicative (g + (n + 1))) :=
  hat H Γ (n + 1) ⊓ symplectic_structure fun j : Fin n => Pi.single (g_inverse_lipschitz g (n + 1) (.inr (.inr j.succ))) 1
def quarter_min (T : triplet_structure (g + (n + 1))) (y : Fin n → ℂ) : parameter_triple g n := (delta_i T, affine_transform (delta_i T) fun i => abs_ev T i 0, y)
def twisted_action_on_triple (γ : multiplicative_submultiplicative (g + (n + 1))) (p : parameter_triple g n) : parameter_triple g n := quarter_min (multiplicative_action_instance γ.1 (reindexed_product_function p)) p.2.2
def e_is (g n : ℕ) (t : ℂ) : triplet_structure (g + (n + 1)) := corner_pair g (t • single 0 0 1)

theorem equiv_symm_derivation_property_equivalence {R : Type} [CommRing R] (t : R) : (t • single 0 0 1 : neighborhood_structure (n + 1) R).IsSymm :=
  IsSymm.smul (transpose_single _ _ _) t
theorem shifted_single_is_symm (y : Fin n → ℂ) (t : ℂ) : (theta_log_map y + t • single 0 0 1).IsSymm := (isSymm_diagonal _).add (equiv_symm_derivation_property_equivalence t)
theorem transposed_matrix_J_orthogonality (l : fin_g_coproduct g → ℤ) : (nat_matrix_to_int (matrix_map_subtype n l))ᵀ * J (Fin g) ℚ * nat_matrix_to_int (matrix_map_subtype n l) = 0 := by
  rw [nat_matrix_to_int, hankel_matrix_map_commutes _ Int.cast_zero, Matrix.mul_assoc, hankel_matrix_mul_vector, transposed_hankel_product_is_scalar]
  simp [J, dotProduct, mulVec, Fintype.sum_sum_type, one_apply, mul_comm]
theorem matrix_vector_cast_commutes (A : matrix_over g ℤ) (l : fin_g_coproduct g → ℤ) : toR (omega_is_good A) *ᵥ (fun i => (l i : ℝ)) = fun i => ((A *ᵥ l) i : ℝ) := by
  funext i; simp [toR, omega_is_good, mulVec, dotProduct]
theorem shift_formula_complex_action_theta (τ : triplet_structure g) (v w : fin_g_coproduct g → ℝ) : affine_transform τ v + affine_transform τ w = affine_transform τ (v + w) := by
  rw [affine_transform, affine_transform, affine_transform, ← mulVec_add]; congr 1; funext i; simp
theorem mem_iff_scalar_single {S : triplet_structure (n + 1)} : S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (sub_zero_one n) ↔ ∃ t : ℂ, t • single 0 0 1 = S := by
  have e : ∀ a : ℚ, (a • single 0 0 1 : neighborhood_structure (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = (a : ℂ) • single 0 0 1 := fun a => by
    ext i j; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  refine ⟨fun h => Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ h), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    exact Submodule.mem_span_singleton.2 ⟨a, (e a).symm⟩
  · rintro ⟨t, rfl⟩
    exact Submodule.smul_mem _ t (Submodule.subset_span ⟨_, Submodule.mem_span_singleton.2 ⟨1, rfl⟩,
      (e 1).trans (by rw [Rat.cast_one, one_smul])⟩)
theorem elements_symmetric : ∀ S ∈ sub_zero_one n, S.IsSymm := fun S h => by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact equiv_symm_derivation_property_equivalence a
theorem shifted_formula {μ : neighborhood_structure (n + 1) ℚ} {α : Fin n → ℕ} (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) (t : ℂ) : weighted_trace μ (theta_log_map y + t • single 0 0 1) = exp_decay_factor (μ 0 0 * t) * ∏ j, y j ^ α j := by
  have e : (μ.map (Rat.cast : ℚ → ℂ) * (theta_log_map y + t • single 0 0 1)).trace =
      μ 0 0 * t + ∑ j, α j / 2 * (log (y j) / (Real.pi * I)) := by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, trace_mul_single, theta_log_map, add_comm]
    simp [trace, Fin.sum_univ_succ, h, mul_comm]
  rw [weighted_trace, e, exp_decay_factor, exp_decay_factor, mul_add, exp_add, Finset.mul_sum, exp_sum]
  congr 2
  funext j
  have p : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 * (Real.pi : ℂ) * I * (α j / 2 * (log (y j) / (Real.pi * I))) = α j * log (y j) by field_simp,
    exp_nat_mul, exp_log (hy j)]

variable (H : derivation_basis_structure) {γ δ : multiplicative_submultiplicative (g + (n + 1))} {p q : parameter_triple g n} {T : triplet_structure (g + (n + 1))}
theorem unit_approximation_set (h : γ ∈ tower_fixed_subgroup H Γ n) : ∃ γ₀ ∈ Γ, ∃ (l : fin_g_coproduct g → ℤ) (x : ℤ), structure_block_decomposition γ γ₀ (matrix_map_subtype n l) ((x : ℚ) • single 0 0 1) := by
  obtain ⟨⟨a, γ₀, h0, e⟩, f⟩ := h
  obtain ⟨γ₁, b, κ, d⟩ := H.c_vertex_element a
  obtain rfl : γ₀ = γ₁ := Subtype.ext (e.trans (H.top_left_block_equals_original d))
  have z : ∀ x (j : Fin n), x ≠ .inr (.inr j.succ) → γ.1 (g_inverse_lipschitz g _ x) (g_inverse_lipschitz g _ (.inr (.inr j.succ))) = 0 := fun x j hx => by
    simpa [hx] using congrFun (f j) (g_inverse_lipschitz g _ x)
  obtain ⟨l, rfl⟩ : ∃ l, b = matrix_map_subtype n l := ⟨fun i => b i 0, Matrix.ext fun i j =>
    Fin.cases rfl (fun j => (d.hb i _).trans (z _ j nofun)) j⟩
  have k := d.adjoin_matrix
  simp only [transposed_matrix_J_orthogonality, smul_zero, sub_zero] at k
  have matrix_right_inverse : ∀ i (j : Fin n), κ i j.succ = 0 := fun i j => by rw [k, z (.inr (.inl i)) j nofun, Int.cast_zero]
  refine ⟨γ₀, h0, l, γ.1 (g_inverse_lipschitz g _ (.inr (.inl 0))) (g_inverse_lipschitz g _ (.inr (.inr 0))), ?_⟩
  convert d
  clear * - k matrix_right_inverse d
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [k]
    · rw [d.witt_trunc_lift.apply, matrix_right_inverse]; simp [(Fin.succ_ne_zero i).symm]
  · rw [matrix_right_inverse]; simp [(Fin.succ_ne_zero j).symm]

theorem adjoin_set_from_b {γ₀ : multiplicative_submultiplicative g} (h : γ₀ ∈ Γ) (l : fin_g_coproduct g → ℤ) : ∃ γ ∈ tower_fixed_subgroup H Γ n, structure_block_decomposition γ γ₀ (matrix_map_subtype n l) (((0 : ℤ) : ℚ) • single 0 0 1) := by
  obtain ⟨γ, d⟩ := H.existence_of_theta γ₀ (matrix_map_subtype n l) (equiv_symm_derivation_property_equivalence ((0 : ℤ) : ℚ)) fun i j => ⟨0, by simp [transposed_matrix_J_orthogonality]⟩
  refine ⟨γ, ⟨⟨d.h_fixes_low_vectors, γ₀, h, (H.top_left_block_equals_original d).symm⟩, fun j => funext fun x => Int.cast_injective (α := ℚ) ?_⟩, d⟩
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g _).surjective x
  rw [mulVec_single_one]
  refine (congrFun (congrFun d.eq _) _).trans ?_
  rw [six_zero_instance, transposed_matrix_J_orthogonality]
  rcases x with i | i | i <;> simp [fromBlocks_2, nat_matrix_to_int, matrix_map_subtype, Pi.single_apply, one_apply]

include H
theorem commute_siegel_parabolic_covering {γ₀ : multiplicative_submultiplicative g} {l : fin_g_coproduct g → ℤ} {x : ℤ} (d : structure_block_decomposition γ γ₀ (matrix_map_subtype n l) ((x : ℚ) • single 0 0 1)) {τ : triplet_structure g}
    (hτ : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) {s : triplet_structure (n + 1)} (hs : s.IsSymm) : multiplicative_action_instance γ.1 (scaled_y0 τ (matrix_map_subtype n v) s) =
      scaled_y0 (multiplicative_action_instance γ₀.1 τ) (matrix_map_subtype n (toR (omega_is_good γ₀.1) *ᵥ v + fun i => (l i : ℝ)))
        (s + ((x - alternating_bilinear_form_siegel_parabolic_covering (fun i => l i) (toR (omega_is_good γ₀.1) *ᵥ v) : ℝ) : ℂ) • single 0 0 1) := by
  have e : map_to_real_x (nat_matrix_to_int (matrix_map_subtype n l)) = matrix_map_subtype n fun i => (l i : ℝ) := by
    rw [nat_matrix_to_int, hankel_matrix_map_commutes _ Int.cast_zero, map_to_real_x, hankel_matrix_map_commutes _ Rat.cast_zero]; simp
  rw [H.action_preserves_structure hτ _ hs d, coprimality_of_Z_up, e, hankel_matrix_mul_vector, ← hankel_matrix_additive, make_tuple, Matrix.mul_assoc, Matrix.mul_assoc, hankel_matrix_mul_vector, transposed_hankel_product_is_scalar, hankel_matrix_mul_vector, transposed_hankel_product_is_scalar,
    ← alternating_bilinear_form_siegel_parabolic_covering, ← alternating_bilinear_form_siegel_parabolic_covering, alternating_bilinear_form_antisymmetry]
  clear * -
  congr 2
  ext i j
  simp only [real_cast_bound_at_level, map_to_real_x, map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem triple_siegel_parabolic_covering {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) {s : triplet_structure (n + 1)} (hs : s.IsSymm) (y : Fin n → ℂ) :
    quarter_min (scaled_y0 τ (matrix_map_subtype n v) s) y = (τ, affine_transform τ v, y) := by rw [quarter_min, H.proj_left_inverse hτ _ hs, H.representative_v_projection hτ _ hs]; rfl
theorem invariant_under_shift_siegel_parabolic_covering (h : T ∈ extended_siegel_domain g (n + 1)) (t : ℂ) (y : Fin n → ℂ) : quarter_min (T + e_is g n t) y = quarter_min T y := by
  rw [quarter_min, e_is, (H.matrix_block_embedding h (equiv_symm_derivation_property_equivalence t)).2.1, H.shift_invariance_of_linear_part h (equiv_symm_derivation_property_equivalence t), quarter_min]
theorem shift_preserves_siegel_parabolic_covering (h : T ∈ extended_siegel_domain g (n + 1)) (t : ℂ) : T + e_is g n t ∈ extended_siegel_domain g (n + 1) := (H.matrix_block_embedding h (equiv_symm_derivation_property_equivalence t)).1
theorem shift_additive_siegel_parabolic_covering_2 (a : fixes_low_vectors γ) (h : T ∈ extended_siegel_domain g (n + 1)) (t : ℂ) : multiplicative_action_instance γ.1 (T + e_is g n t) = multiplicative_action_instance γ.1 T + e_is g n t :=
  ((H.matrix_block_embedding h (equiv_symm_derivation_property_equivalence t)).2.2.2 γ a).1
theorem shift_additive_siegel_parabolic_covering_3 (h : T ∈ extended_siegel_domain g (n + 1)) (t u : ℂ) : T + e_is g n t + e_is g n u = T + e_is g n (t + u) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  rw [e_is, e_is, e_is, ← H.additive_in_weights hτ v hs, ← H.additive_in_weights hτ v hs, ← H.additive_in_weights hτ v (hs.add (equiv_symm_derivation_property_equivalence t)), add_smul, add_assoc]
theorem under_relation {γ₀ : multiplicative_submultiplicative g} {l : fin_g_coproduct g → ℤ} {x : ℤ} (d : structure_block_decomposition γ γ₀ (matrix_map_subtype n l) ((x : ℚ) • single 0 0 1)) {τ : triplet_structure g}
    (hτ : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) (y : Fin n → ℂ) : twisted_action_on_triple γ (τ, affine_transform τ v, y) =
      (multiplicative_action_instance γ₀.1 τ, affine_transform (multiplicative_action_instance γ₀.1 τ) (toR (omega_is_good γ₀.1) *ᵥ v + fun i => (l i : ℝ)), y) := by
  rw [twisted_action_on_triple, theta_shift_identity_siegel_parabolic_covering, commute_siegel_parabolic_covering H d hτ v (shifted_single_is_symm y _), triple_siegel_parabolic_covering H (poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ hτ) _ ((shifted_single_is_symm y _).add (equiv_symm_derivation_property_equivalence _))]
theorem co_ratio_equals_yj (bound_iterated : germ_valuation_axioms) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (j : Fin n) (x : separating_model_data g M) : co M (scaled_y0 τ (matrix_map_subtype n v) (theta_log_map y + t • single 0 0 1)) (some ⟨(j.succ, j.succ), le_rfl⟩, x) =
      co M (scaled_y0 τ (matrix_map_subtype n v) (theta_log_map y + t • single 0 0 1)) (none, x) * y j := by
  have m := H.lift_zero_mem hτ (matrix_map_subtype n v) (shifted_single_is_symm y t)
  rw [co_gaussian_formula bound_iterated m, co_gaussian_formula bound_iterated m, H.representative_v_projection hτ _ (shifted_single_is_symm y t), H.representative_s_projection hτ _ (shifted_single_is_symm y t),
    shifted_formula (α := Pi.single j 1) (fun i => by simp [filter_mul_step, fin_enum_to_poly_ring, Pi.single_apply]) hy,
    shifted_formula (α := 0) (fun i => by simp [filter_mul_step, fin_enum_to_poly_ring]) hy,
    show (matrix_map_subtype n v *ᵥ fun i => (fin_enum_to_poly_ring (some ⟨(j.succ, j.succ), le_rfl⟩) i : ℝ)) = matrix_map_subtype n v *ᵥ fun i => (fin_enum_to_poly_ring none i : ℝ) by
      funext i; simp [mulVec, dotProduct, matrix_map_subtype, fin_enum_to_poly_ring, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]]
  simp [filter_mul_step, fin_enum_to_poly_ring, exp_decay_factor, (Fin.succ_ne_zero j).symm, Pi.single_apply, pow_ite]

theorem theta_equivalence_via_translation (transfer_integral_closure : orbit_stabilizer_axioms) (D : cell_lifting_data g (n + 1) M (sub_zero_one n)) (h : T ∈ extended_siegel_domain g (n + 1)) {T'} (h' : T' ∈ extended_siegel_domain g (n + 1)) :
    valid_params_probabilistic_independence_bounds (D.θ T) (D.θ T') ↔ ∃ δ ∈ star_preserves_lie_bracket g (n + 1) M, ∃ t, T' = multiplicative_action_instance δ.1 (T + e_is g n t) := by
  refine (D.sep T h T' h').trans (exists_congr fun δ => and_congr_right fun _ => ?_)
  rw [(((transfer_integral_closure g _).2.2 T h).2.2.2.2.2 _ elements_symmetric).2.2.2]
  exact ⟨fun ⟨_, ⟨_, a, b⟩, e⟩ => (mem_iff_scalar_single.1 a).imp fun t f => by rw [e, b, ← f, e_is],
    fun ⟨t, e⟩ => ⟨_, ⟨_, mem_iff_scalar_single.2 ⟨t, rfl⟩, rfl⟩, e⟩⟩

variable (decomposition_preserved_under_polynomial_op : automorphic_form_characterization)
include decomposition_preserved_under_polynomial_op
omit H in
theorem element_triple_decomposition (h : p ∈ convex_set_univ g n) : ∃ τ ∈ symm_implies g, ∃ v y, (∀ j, y j ≠ 0) ∧ p = (τ, affine_transform τ v, y) := by
  obtain ⟨v, e⟩ := ((decomposition_preserved_under_polynomial_op g).1 _ h.1).1 p.2.1
  exact ⟨_, h.1, v, _, h.2, by rw [e]⟩
theorem projection_reconstruction_property (h : p ∈ convex_set_univ g n) : reindexed_product_function p ∈ extended_siegel_domain g (n + 1) ∧ quarter_min (reindexed_product_function p) p.2.2 = p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := element_triple_decomposition decomposition_preserved_under_polynomial_op h
  rw [theta_shift_identity_siegel_parabolic_covering]
  exact ⟨H.lift_zero_mem hτ _ (shifted_single_is_symm y _), triple_siegel_parabolic_covering H hτ v (shifted_single_is_symm y _) y⟩
theorem hat_predicate (a : γ ∈ tower_fixed_subgroup H Γ n) (h : p ∈ convex_set_univ g n) : twisted_action_on_triple γ p ∈ convex_set_univ g n ∧ ∃ t, reindexed_product_function (twisted_action_on_triple γ p) = multiplicative_action_instance γ.1 (reindexed_product_function p + e_is g n t) := by
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := element_triple_decomposition decomposition_preserved_under_polynomial_op h
  obtain ⟨γ₀, -, l, x, d⟩ := unit_approximation_set H a
  rw [under_relation H d hτ, theta_shift_identity_siegel_parabolic_covering, theta_shift_identity_siegel_parabolic_covering]
  refine ⟨⟨poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ hτ, hy⟩, bounded_mem (multiplicative_action_instance γ₀.1 τ) (toR (omega_is_good γ₀.1) *ᵥ v + fun i => (l i : ℝ)) - bounded_mem τ v -
    ((x - alternating_bilinear_form_siegel_parabolic_covering (fun i => l i) (toR (omega_is_good γ₀.1) *ᵥ v) : ℝ) : ℂ), ?_⟩
  rw [e_is, ← H.additive_in_weights hτ _ (shifted_single_is_symm y _), commute_siegel_parabolic_covering H d hτ v ((shifted_single_is_symm y _).add (equiv_symm_derivation_property_equivalence _))]
  congr 1
  module
theorem group_action_compatibility_siegel_parabolic_covering (a : γ ∈ tower_fixed_subgroup H Γ n) (b : δ ∈ tower_fixed_subgroup H Γ n) (h : p ∈ convex_set_univ g n) : twisted_action_on_triple (δ * γ) p = twisted_action_on_triple δ (twisted_action_on_triple γ p) := by
  obtain ⟨t, e⟩ := (hat_predicate H decomposition_preserved_under_polynomial_op a h).2
  have m := (projection_reconstruction_property H decomposition_preserved_under_polynomial_op h).1
  rw [twisted_action_on_triple.eq_1 δ, e, ← H.bounded_mul_F a.1.1 b.1.1 (shift_preserves_siegel_parabolic_covering H m t), shift_additive_siegel_parabolic_covering_2 H (fixes_low_vectors.mul b.1.1 a.1.1) m,
    invariant_under_shift_siegel_parabolic_covering H (H.action_preserves_parabolic (fixes_low_vectors.mul b.1.1 a.1.1) m)]
  rfl
theorem relation_characterized_by_group_action (h : p ∈ convex_set_univ g n) : group_orbit_relation Γ p q ↔ ∃ γ ∈ tower_fixed_subgroup H Γ n, q = twisted_action_on_triple γ p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := element_triple_decomposition decomposition_preserved_under_polynomial_op h
  simp only [group_orbit_relation, shift_formula_complex_action_theta, ((decomposition_preserved_under_polynomial_op g).1 τ hτ).2, mulVec_add, matrix_vector_cast_commutes]
  constructor
  · rintro ⟨γ₀, a, l, rfl⟩
    obtain ⟨γ, b, d⟩ := adjoin_set_from_b (n := n) H a (γ₀.1 *ᵥ l)
    exact ⟨γ, b, (under_relation H d hτ v y).symm⟩
  · rintro ⟨γ, a, rfl⟩
    obtain ⟨γ₀, b, l, x, d⟩ := unit_approximation_set H a
    refine ⟨γ₀, b, γ₀⁻¹.1 *ᵥ l, ?_⟩
    rw [under_relation H d hτ, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, one_mulVec]

end theta_series_lie_algebra.siegel_parabolic_covering
