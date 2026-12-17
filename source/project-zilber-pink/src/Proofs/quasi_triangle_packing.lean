import Proofs.smooth_deriv_bounds
import Proofs.holomorphic_domain_equivalence
import Proofs.galois_analytic_approximation
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level proj_second_component inner_product_of_Z_up image_density_property)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (action_composition_group_action_height_bounds_2 group_action_preserves_subset vector_x int_matrix_mul_compat_complex evaluation_map_well_defined zero_mem_V lam_ge_1)
open Z.covering_condition_weight_decomposition_proximity (gamma_in_level3_implies_L_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y z : vec_2 D.n ℝ} {c k : ℕ} {γ : gl_int D.n} {ι : Type}

def seminorm_structure (c : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < t_pow_r_eq D x y ∧ t_pow_r_eq D x y * (1 + coercion_difference D y x / c) ≤ 1 ∧
  1 ≤ t_pow_r_eq D x y * (1 + coercion_difference D y x) ^ c ∧ coercion_difference D y x = coercion_difference D x y ∧ ∀ v, evaluation_norm_bound D x v ≤ (1 + √(coercion_difference D y x)) ^ c * evaluation_norm_bound D y v
def auxiliary_data_weight_decomposition_proximity (c : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∀ (ι : Type) (q : ι → vec_2 D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ coercion_difference D (q i) (q j)) → (∀ i ∈ s, R ≤ coercion_difference D x (q i)) →
    ∑ i ∈ s, √(t_pow_r_eq D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem distance_self_zero_quadratic_form_packing_bounds : coercion_difference D x x = 0 := by simp [coercion_difference, evaluation_norm_bound]
theorem drop_prefix_x (h : sum_decay_bound) : bounded_existence_for_predicate auxiliary_data_weight_decomposition_proximity := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 height_zero_real derivation_vanishes_on_k0 sep tail_span => by
  classical
  rw [← Finset.sum_image (f := fun y => √(t_pow_r_eq D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, distance_self_zero_quadratic_form_packing_bounds]))]
  refine a.2 D l δ R k _ x hx d0 d1 height_zero_real derivation_vanishes_on_k0 fun y m => ?_
  obtain ⟨i, inverse_right_mul_eq_one, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, tail_span i inverse_right_mul_eq_one, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem kernel_posDef (h : x ∈ D.X) : (D.real_quadratic_operator x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem nonneg_centralizer_extension (h : x ∈ D.X) (v : vec_2 D.n ℝ) : 0 ≤ evaluation_norm_bound D x v := (kernel_posDef h).posSemidef.dotProduct_mulVec_nonneg v
theorem dist_nonneg_quadratic_form_packing_bounds (h : x ∈ D.X) : 0 ≤ coercion_difference D x y := nonneg_centralizer_extension h _
theorem seminorm_structure.three_way_shifted_sum (N : seminorm_structure c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : coercion_difference D x z ≤ 2 * coercion_difference D x y + 2 * ((1 + √(coercion_difference D x y)) ^ c * coercion_difference D y z) := by
  have a := nonneg_centralizer_extension hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [coercion_difference.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [coercion_difference]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [evaluation_norm_bound, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem dist_quadratic_form : coercion_difference D x y = (y - x) ⬝ᵥ D.real_quadratic_operator x *ᵥ (y - x) := rfl
theorem gram_matrix_nonsingular_nonneg (u : vec_2 D.n ℝ) : 0 ≤ inner_product_of_Z_up D u := norm_nonneg _
attribute [local irreducible] t_pow_r_eq coercion_difference matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up data_bundle_almost_complex_lattice_automorphic.twisted_determinant
theorem seminorm_structure.f_j_in_trivial_submodule (N : seminorm_structure c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : coercion_difference D x y ≤ 1) : coercion_difference D x z ≤ 2 * coercion_difference D x y + 2 * (2 ^ c * coercion_difference D y z) :=
  (N.three_way_shifted_sum hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (dist_nonneg_quadratic_form_packing_bounds hy)) zero_le_two))
theorem seminorm_structure.entry_le_one (N : seminorm_structure c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : t_pow_r_eq D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (dist_nonneg_quadratic_form_packing_bounds hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem seminorm_structure.swap_sum_components (N : seminorm_structure c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    t_pow_r_eq D x z ^ c ≤ (2 * (1 + √(coercion_difference D y x)) ^ (c + 2) * c) ^ c * t_pow_r_eq D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨index_three, -, bound_iterated, k_leq_R_bound, -⟩ := N y hy z hz
  have t := N.three_way_shifted_sum (z := z) hy hx
  have d0 := dist_nonneg_quadratic_form_packing_bounds (y := z) hx
  have d1 := dist_nonneg_quadratic_form_packing_bounds (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [k_leq_R_bound] at bound_iterated
  nth_rw 1 [← Real.sq_sqrt (dist_nonneg_quadratic_form_packing_bounds (y := x) hy)] at t
  have s0 := Real.sqrt_nonneg (coercion_difference D y x)
  generalize √(coercion_difference D y x) = s at t s0 ⊢
  have w_of_EE_identity := one_le_pow₀ (n := c) (le_add_of_nonneg_right s0 : 1 ≤ 1 + s)
  have e : 1 + coercion_difference D y z ≤ 2 * (1 + s) ^ (c + 2) * (c + coercion_difference D x z) := by
    rw [pow_add]
    generalize (1 + s) ^ c = w at t w_of_EE_identity ⊢
    calc _ ≤ 2 * (1 * (1 + s) ^ 2) * 1 + 2 * (w * 1) * coercion_difference D x z := by nlinarith
      _ ≤ 2 * (w * (1 + s) ^ 2) * c + 2 * (w * (1 + s) ^ 2) * coercion_difference D x z := by gcongr; nlinarith
      _ = _ := by ring
  calc _ ≤ t_pow_r_eq D x z ^ c * (t_pow_r_eq D y z * (2 * (1 + s) ^ (c + 2) * (c + coercion_difference D x z)) ^ c) := le_mul_of_one_le_right (by positivity)
        (bound_iterated.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e c) index_three.le))
    _ = (2 * (1 + s) ^ (c + 2) * (t_pow_r_eq D x z * (c + coercion_difference D x z))) ^ c * t_pow_r_eq D y z := by
        generalize 2 * (1 + s) ^ (c + 2) = A
        generalize c + coercion_difference D x z = B
        ring
    _ ≤ _ := by gcongr
theorem count_in_set {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem pow_le_sqrt_pow {g : ℝ} (g_at_base : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ g_at_base g1) two_ne_zero)

variable (cn : image_density_property) (norm_le_of_product_norm_le : domain_regular_axiom)
include cn
theorem dist_invariant_under_isometry (h : preserves_structure D.L D.y₀ γ) : coercion_difference D (multiplicative_action_instance γ x) (multiplicative_action_instance γ y) = coercion_difference D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [dist_quadratic_form, dist_quadratic_form, multiplicative_action_instance, multiplicative_action_instance, ← mulVec_sub, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_transform_action a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def witt_vector_twist (k : ℕ) (p : vec_2 D.n ℝ) (γ : gl_int D.n) (x : vec_2 D.n ℝ) : ℂ := √(inner_product_of_Z_up D p ^ k) / D.twisted_determinant (proj_second_component D p * integer_cast_bound_at_level D γ) x ^ k
include norm_le_of_product_norm_le
theorem kernel_coefficient_norm_identity (h : γ ∈ D.tag_of 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.twisted_determinant (proj_second_component D y * integer_cast_bound_at_level D γ) x ≠ 0 ∧
    ‖witt_vector_twist k y γ x‖ * √(inner_product_of_Z_up D x ^ k) = √(t_pow_r_eq D x (multiplicative_action_instance γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, multiplicative_action_instance γ z = y := ⟨_, group_action_preserves_subset (gamma_in_level3_implies_L_property (inv_mem h)) hy, transfer_structure_congruence.action_inv_right γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (norm_le_of_product_norm_le D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (gamma_in_level3_implies_L_property h))
  rw [real_part_of_2i_mu, real_part_of_2i_mu, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = integer_cast_bound_at_level D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((vector_x cn (gamma_in_level3_implies_L_property h) hx).2.1 (proj_second_component D (multiplicative_action_instance γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @gram_matrix_nonsingular_nonneg D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (vector_x cn (gamma_in_level3_implies_L_property h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [transfer_structure_congruence.action_inv_right, t_pow_r_eq, ← e, ← (vector_x cn (gamma_in_level3_implies_L_property h) hz).2.2, witt_vector_twist, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp

theorem final_property (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (N : seminorm_structure c D) (c0 : 0 < c) {Γ : Subgroup (gl_int D.n)} (le : Γ ≤ D.tag_of 3) (hy : y ∈ D.X) {e : ℕ}
    (derivation_vanishes_on_k0 : c * e * 2 ≤ k) (submatrix_2 : Summable fun γ : Γ => √(t_pow_r_eq D D.y₀ (multiplicative_action_instance γ.1⁻¹ y) ^ (e * 2))) :
    lie_adjugation_intertwining.modular_form_transforms D Γ k fun x => ∑' γ : Γ, witt_vector_twist k y γ.1 x := by
  obtain ⟨ch, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, mem_A_zero_iff, hA⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.bilinear_deriv_lift (toBilin' (D.real_quadratic_operator D.y₀))
  refine ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.summable_family_analytic_membership ch (q := (c + 2) * c * e + n * k) (fun γ => matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).algebraMap_mem _).1 (evaluation_map_well_defined cn _).1
    (fun x q => (kernel_coefficient_norm_identity (k := 0) cn norm_le_of_product_norm_le (le γ.2) q hy).1) k) (submatrix_2.mul_right
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)) fun γ => ⟨by positivity, fun x q => ?_⟩).1,
    fun δ d x q => ?_⟩
  · have m := group_action_preserves_subset (gamma_in_level3_implies_L_property (inv_mem (le γ.2))) hy
    obtain ⟨g_at_base, g1, -, g2, -⟩ := g x q
    have height_zero_real := (N x q _ m).1
    have r1 := (N _ zero_mem_V _ m).1
    have s : 1 + √(coercion_difference D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (lam_ge_1 x) ((Real.sqrt_le_sqrt (((dist_quadratic_form.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul mem_A_zero_iff.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖witt_vector_twist k y γ.1 x‖ ≤ ‖witt_vector_twist k y γ.1 x‖ * (√(inner_product_of_Z_up D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            g_at_base.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (pow_le_sqrt_pow g_at_base.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * t_pow_r_eq D D.y₀ (multiplicative_action_instance γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (kernel_coefficient_norm_identity cn norm_le_of_product_norm_le (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one height_zero_real.le (N.entry_le_one q m) derivation_vanishes_on_k0)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.swap_sum_components c0 q zero_mem_V m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show witt_vector_twist k y γ.1 _ = D.twisted_determinant (integer_cast_bound_at_level D δ) x ^ k * witt_vector_twist k y (γ.1 * δ) x
    rw [witt_vector_twist, witt_vector_twist, int_matrix_mul_compat_complex, ← mul_assoc, (vector_x cn (gamma_in_level3_implies_L_property (le d)) q).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (vector_x cn (gamma_in_level3_implies_L_property (le d)) q).1)]

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
