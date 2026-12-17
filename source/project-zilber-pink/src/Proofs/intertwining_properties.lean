import Proofs.partition_of_unity_determinant
import Proofs.cone_pullback_descent
import Proofs.integral_matrix_lattice
import Proofs.torsion_lift_propagation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.structured_decomposition_partition
open almost_complex_lattice_automorphic Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent Function
open W (irreducibility_and_nonzero theta_functoriality derivation_as_end integrality_conditions_main)
open matrix_determinant_diophantine_approximation (map_int_to_rat poly_degree_bound_structure filtration_pair domain_regular_axiom)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V group_action_preserves_subset)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {x y : vec_2 D.n ℝ} {M N : ℕ} {γ : gl_int D.n} {g : gl_int D'.n}

theorem bottom_iff_le_closure (hy : y ∈ D.X) : D.matrix_entrywise_bounded_analytic y ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ (ψ ∘ y) = 0 := by
  refine ⟨fun c φ ψ => (Submodule.mem_bot ℚ).1 (c.2.le (Submodule.subset_span
    ⟨_, toR_mem_span_toR.1 (projection_satisfies_relation hy).2.2 φ, _, toR_mem_span_toR.1 (projection_satisfies_relation hy).2.2 ψ, rfl⟩)), fun e => ?_⟩
  obtain ⟨U, u, k⟩ : ∃ U : nat_le_mul_class D.n, y ∈ real_span_lie U ∧ ∀ a, (∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ a *ᵥ (φ ∘ y) = 0) → ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 :=
    ⟨Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ y), toR_mem_span_toR.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩, fun a h _ m =>
      (Submodule.span_le (p := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 (Set.range_subset_iff.2 h) m⟩
  have z : ∀ a ∈ U, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 := fun a p => k a fun φ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, k _ (e φ) a p, neg_zero]
  have l : D.minimal_sub_object y ≤ U := sInf_le ⟨fun a p b q => by rw [z a p b q]; exact zero_mem _, u⟩
  exact ⟨hy, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact z a (l p) b (l q))⟩
section
variable (h : D.Hom D' α)
include h
theorem ad_mul_vec_swap_right (hy : y ∈ D.X) : map_to_real_x α *ᵥ y ∈ D'.X := h.2 y hy
theorem phi_preserves_bracket (x) : ad D'.L ℝ (map_to_real_x α *ᵥ x) * map_to_real_x α = map_to_real_x α * ad D.L ℝ x :=
  (real_span_le_iff (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (map_to_real_x α) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D'.L ℝ ∘ₗ (map_to_real_x α).mulVecLin) (mulLinearMap ℝ (map_to_real_x α) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ))).2
    (fun x _ => show ad D'.L ℝ (map_to_real_x α *ᵥ _) * map_to_real_x α = map_to_real_x α * ad D.L ℝ _ by rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, ← rat_det_mul, h.1]) mem_real_span_top
theorem intertwining_structured_decomposition_partition_2 (y) : D'.embed_right_real (map_to_real_x α *ᵥ y) * (map_to_real_x α).map ofReal = (map_to_real_x α).map ofReal * D.embed_right_real y := by
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ad_complex_lifts_real, ← mapMatrix_mul, ← mapMatrix_mul, phi_preserves_bracket h]
theorem pm_intertwining (y) : D'.pm (map_to_real_x α *ᵥ y) * (map_to_real_x α).map ofReal = (map_to_real_x α).map ofReal * D.pm y :=
  intertwine_smul _ (intertwine_sub (intertwine_smul I (intertwining_structured_decomposition_partition_2 h y)) (intertwine_pow_two (intertwining_structured_decomposition_partition_2 h y)))
theorem intertwining_structured_decomposition_partition_3 (y) : D'.filter_add_step (map_to_real_x α *ᵥ y) * (map_to_real_x α).map ofReal = (map_to_real_x α).map ofReal * D.filter_add_step y := by
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.filter_add_step, ← neg_smul, ← neg_smul]
  exact intertwine_smul _ (intertwine_add (intertwine_smul I (intertwining_structured_decomposition_partition_2 h y)) (intertwine_pow_two (intertwining_structured_decomposition_partition_2 h y)))
theorem e2_intertwining (Z) : D'.e2 ((map_to_real_x α).map ofReal *ᵥ Z) * (map_to_real_x α).map ofReal = (map_to_real_x α).map ofReal * D.e2 Z := by
  have c : ad D'.L ℂ ((map_to_real_x α).map ofReal *ᵥ Z) * (map_to_real_x α).map ofReal = (map_to_real_x α).map ofReal * ad D.L ℂ Z := by
    obtain ⟨u, v, rfl⟩ := M_of Z
    rw [mulVec_add, mulVec_smul, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding]
    exact intertwine_add (intertwining_structured_decomposition_partition_2 h u) (intertwine_smul I (intertwining_structured_decomposition_partition_2 h v))
  exact intertwine_add (intertwine_add intertwine_one c) (intertwine_smul _ (intertwine_pow_two c))
theorem co_intertwining (hy : y ∈ D.X) (hx : x ∈ D.X) : D'.co (map_to_real_x α *ᵥ y) (map_to_real_x α *ᵥ x) = (map_to_real_x α).map ofReal *ᵥ D.co y x := by
  have k := intertwine_inverse (intertwine_add (intertwine_mul (pm_intertwining h x) (pm_intertwining h y)) (intertwine_mul (intertwine_sub intertwine_one (pm_intertwining h x)) (intertwine_sub intertwine_one (pm_intertwining h y))))
    (((arc_relation_property_instance D').1 _ (ad_mul_vec_swap_right h hy)).2 _ (ad_mul_vec_swap_right h hx)).2.2.1.isUnit (((arc_relation_property_instance D).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [data_bundle_almost_complex_lattice_automorphic.co, data_bundle_almost_complex_lattice_automorphic.co, mat_vec_mul_commutes_real_embedding, intertwine_mat_vec (pm_intertwining h x), intertwine_mat_vec k, mulVec_smul]
theorem function_space_pullback (b : D'.y₀ = map_to_real_x α *ᵥ D.y₀) {f : vec_2 D'.n ℝ → ℂ} (a : f ∈ D'.tempered_analytic_functions) : (fun y => f (map_to_real_x α *ᵥ y)) ∈ D.tempered_analytic_functions := by
  obtain ⟨⟨F, p, r⟩, C, c, t⟩ := a
  have e : ∀ x ∈ D.X, D'.co D'.y₀ (map_to_real_x α *ᵥ x) = (map_to_real_x α).map ofReal *ᵥ D.co D.y₀ x := fun x m => by rw [b]; exact co_intertwining h zero_mem_V m
  refine ⟨⟨fun ξ => F ((map_to_real_x α).map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap ((map_to_real_x α).map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ad_mul_vec_swap_right h hx, e x hx⟩), fun x hx => (r _ (ad_mul_vec_swap_right h hx)).trans (congrArg F (e x hx))⟩,
    |C| * (1 + ‖LinearMap.toContinuousLinearMap (map_to_real_x α).mulVecLin‖) ^ c, c, fun y hy => (t _ (ad_mul_vec_swap_right h hy)).trans ?_⟩
  have t : ‖map_to_real_x α *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap (map_to_real_x α).mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_nonneg y, norm_nonneg (LinearMap.toContinuousLinearMap (map_to_real_x α).mulVecLin)]
theorem preservation (c : D.matrix_entrywise_bounded_analytic y) : D'.matrix_entrywise_bounded_analytic (map_to_real_x α *ᵥ y) := (bottom_iff_le_closure (ad_mul_vec_swap_right h c.1)).2 fun φ ψ => by
  rw [qlinear_map_matrix_vecMul_commute, qlinear_map_matrix_vecMul_commute, intertwine_mat_vec (h.1 _).symm, (bottom_iff_le_closure c.1).1 c, mulVec_zero]
end
theorem matrix_int_cast {n : ℕ} (γ δ : gl_int n) : map_int_to_rat (γ * δ) = map_int_to_rat γ * map_int_to_rat δ := gl_int_to_matrix_R_mul γ δ
theorem integer_matrix_one {n : ℕ} : map_int_to_rat (1 : gl_int n) = 1 := gl_int_to_matrix_R_one
theorem evaluate_over_D {n : ℕ} (γ : gl_int n) : map_int_to_rat γ * map_int_to_rat γ⁻¹ = 1 ∧ map_int_to_rat γ⁻¹ * map_int_to_rat γ = 1 := gl_int_to_matrix_R_inv γ
def structure_equiv_lift {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : Subgroup (gl_int b × gl_int a) where
  carrier := {p | map_int_to_rat p.2 * α = α * map_int_to_rat p.1}
  mul_mem' {p q} h k := show map_int_to_rat (p.2 * q.2) * α = α * map_int_to_rat (p.1 * q.1) by rw [matrix_int_cast, matrix_int_cast]; exact intertwine_mul h k
  one_mem' := show map_int_to_rat 1 * α = α * map_int_to_rat 1 by rw [integer_matrix_one, integer_matrix_one, intertwine_one]
  inv_mem' {p} h := show map_int_to_rat p.2⁻¹ * α = α * map_int_to_rat p.1⁻¹ by
    rw [← Matrix.mul_one (map_int_to_rat _ * α), ← (evaluate_over_D p.1).1, ← Matrix.mul_assoc, Matrix.mul_assoc _ α, ← show map_int_to_rat p.2 * α = _ from h,
      ← Matrix.mul_assoc, (evaluate_over_D _).2, Matrix.one_mul]
theorem commutant_lifts_to_real (h : map_int_to_rat g * α = α * map_int_to_rat γ) : gl_int_to_matrix_R ℝ g * map_to_real_x α = map_to_real_x α * gl_int_to_matrix_R ℝ γ := by rw [← zeta_first_n_coords, ← zeta_first_n_coords, ← rat_det_mul, ← rat_det_mul, h]
theorem commutant_preserves_eigenspace (h : map_int_to_rat g * α = α * map_int_to_rat γ) (y) : multiplicative_action_instance g (map_to_real_x α *ᵥ y) = map_to_real_x α *ᵥ multiplicative_action_instance γ y := intertwine_mat_vec (commutant_lifts_to_real h) y
theorem pi_maps_constant_polynomial (h : map_int_to_rat g * α = α * map_int_to_rat γ) : integer_cast_bound_at_level D' g * (map_to_real_x α).map ofReal = (map_to_real_x α).map ofReal * integer_cast_bound_at_level D γ := by
  rw [eq_map_of_real, eq_map_of_real, ← mapMatrix_mul, ← mapMatrix_mul, commutant_lifts_to_real h]
theorem la (m : γ ∈ D.tag_of M) : preserves_structure D.L D.y₀ γ := (((field_property_instance D M).1 γ).1 m).1
theorem unit_in_set_implies_coprime (m : γ ∈ D.tag_of M) (i j) : ∃ k : ℤ, (map_int_to_rat γ - 1) i j = M * k := by
  obtain ⟨k, e⟩ := (((field_property_instance D M).1 γ).1 m).2 i j
  exact ⟨k, by rw [show (map_int_to_rat γ - 1) i j = ((γ.1 - 1) i j : ℤ) by simp [map_int_to_rat, one_apply], e]; push_cast; rfl⟩
theorem set_antitone_in_M (d : M ∣ N) : D.tag_of N ≤ D.tag_of M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem bounded_rel_index_implies_property {Γ : Subgroup (gl_int D.n)} {Y : ℕ} (l : Γ ≤ D.tag_of N) (a : Γ.relIndex (D.tag_of N) ≠ 0 ∧ Γ.relIndex (D.tag_of N) ≤ Y)
    (p : 0 < N) (d : 3 ∣ N) : filtration_pair D Γ (Y * N ^ D.n ^ 2) :=
  have t := descent_approximation_framework.filtered_ring_approximation.compatible_structure_canonical_family (D := D) p d
  ⟨l.trans t.1, by
    rw [← Subgroup.relIndex_mul_relIndex Γ _ _ l t.1]
    exact ⟨mul_pos (Nat.pos_of_ne_zero a.1) t.2.1, Nat.mul_le_mul a.2 t.2.2⟩⟩
theorem truncate_to_vars_below {ψ : Matrix (Fin D.n) (Fin D'.n) ℚ} {d d' : ℕ} (i : ψ * α = 1) (a : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (hd : ∀ i j, (d : ℚ) * ψ i j ∈ (⊥ : Subring ℚ)) (hd' : ∀ i j, (d' : ℚ) * α i j ∈ (⊥ : Subring ℚ))
    (b : ∀ (g : gl_int D'.n) A, preserves_structure D'.L D'.y₀ g → map_int_to_rat g * α = α * A → A * ψ = ψ * map_int_to_rat g → ∀ x ∈ D.X, map_to_real_x A *ᵥ x ∈ D.X)
    (m : g ∈ D'.tag_of (N * (d * d'))) (c : map_int_to_rat g * (α * ψ) = α * ψ * map_int_to_rat g) :
    ∃ γ ∈ D.tag_of N, map_int_to_rat g * α = α * map_int_to_rat γ ∧ map_int_to_rat γ * ψ = ψ * map_int_to_rat g := by
  have n : ∀ A B : sq_matrix D.n ℚ, α * A = α * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ g ∈ D'.tag_of (N * (d * d')), map_int_to_rat g * (α * ψ) = α * ψ * map_int_to_rat g → ∃ A, (map_int_to_rat g * α = α * A ∧ A * ψ = ψ * map_int_to_rat g) ∧
      D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g m c => by
    have w : map_int_to_rat g * α = α * (ψ * (map_int_to_rat g * α)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one]
    have w' : ψ * (map_int_to_rat g * α) * ψ = ψ * map_int_to_rat g := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, c, Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
    refine ⟨_, ⟨w, w'⟩, ⟨fun x => n _ _ ?_, b g _ (la m) w w'⟩, ?_⟩
    · rw [← intertwine_mul w (a x).symm, ← intertwine_mul (a _).symm w, ← intertwine_mat_vec w]
      exact congrArg (· * α) (ad_int_equivariance (la m) _)
    rw [show ψ * (map_int_to_rat g * α) - 1 = ψ * ((map_int_to_rat g - 1) * α) by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, i]]
    exact integrality_of_matrix_product hd hd' (unit_in_set_implies_coprime m)
  obtain ⟨A, p1, p2, two_pow_le_ack_three⟩ := k g m c
  obtain ⟨A', r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := k g⁻¹ (inv_mem m) ((structure_equiv_lift (α * ψ)).inv_mem (x := (g, g)) c)
  obtain ⟨γ, u, rfl⟩ := congruence_factorization_lift (n _ _ (by rw [← intertwine_mul p1.1 r1.1, (evaluate_over_D g).1, intertwine_one])) p2 r2 two_pow_le_ack_three minimum_exponential_sum_implies_zero_derivative
  exact ⟨γ, u, p1⟩
theorem unit_shift_lemma {R : Type} [Field R] {π : Matrix (Fin D.n) (Fin D'.n) R} {ι : Matrix (Fin D'.n) (Fin D.n) R}
    (h : ∀ x, ad D'.L R x * ι = ι * ad D.L R (π *ᵥ x)) (v) : ad D'.L R (ι *ᵥ v) = ι * (ad D.L R v * π) :=
  mulVec_injective (funext fun x => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, intertwine_mat_vec (h x), ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, neg_neg, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc])
variable (D) in
def integral_dependence_pred (Γ : Subgroup (gl_int D.n)) (k : ℕ) : Submodule ℂ (vec_2 D.n ℝ → ℂ) where
  carrier := {f | f ∈ D.tempered_analytic_functions ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y}
  add_mem' a b := ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).add_mem a.1 b.1, fun γ m y t => by rw [Pi.add_apply, Pi.add_apply, a.2 γ m y t, b.2 γ m y t, mul_add]⟩
  zero_mem' := ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).smul_mem a.1 c, fun γ m y t => by rw [Pi.smul_apply, Pi.smul_apply, a.2 γ m y t, mul_smul_comm]⟩
theorem swap_flag {Γ k f} : poly_degree_bound_structure D Γ 1 k f ↔ f ∈ integral_dependence_pred D Γ k := descent_approximation_framework.filtered_ring_approximation.equivariant_function_characterization_filtered_ring_approximation

end fast_growing_bounds_algebraic.irreducible_triple_structure.structured_decomposition_partition
