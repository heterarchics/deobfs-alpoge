import Proofs.orbit_growth_bounds
import Proofs.integrality_galois_fixed_point
import Proofs.subspace_rational_lift
import Proofs.lie_algebra_bilinear_form
import Proofs.lie_algebra_symplectic_extension
import Proofs.theta_series_fiber
import Proofs.adjoint_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.theta_transformation_determinant_condition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S automorphic_transfer_framework.ideal_saturation_main_theorems
open matrix_quadratic_form_bounds (triplet_structure matrix_over Lie cast_to_complex symm_implies)
open theta_series_lie_algebra (map_finset_sum_matrix combine_integrals extended_siegel_domain real_cast_bound_at_level span_rational_set)
open automorphic_forms_lie_algebra.B (continuous_linear_map_pi_proj low_level_map_evaluation_maps_and_complement_decomposition_3 rho_linear_map_apply z_linear_map_apply injectivity_of_decomposition rho_z_commute)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}

def block_diag {R : Type} [Zero R] (A : matrix_over (g + r) R) (C : matrix_over g' R) : matrix_over (g + g' + (r + 0)) R := map_finset_sum_matrix (g := g') (r := 0) (g₁ := g) (r₁ := r) A C
section
variable {R : Type} [Field R] (A A' : matrix_over (g + r) R) (C C' : matrix_over g' R)
theorem graded_pair_additive : block_diag A C + block_diag A' C' = block_diag (A + A') (C + C') := theta_series_lie_algebra.axiom_dimension_formula.add_add_lie_algebra_decomposition (g := g') (r := 0) A A' C C'
theorem graded_pair_subtractive : block_diag A C - block_diag A' C' = block_diag (A - A') (C - C') := theta_series_lie_algebra.axiom_dimension_formula.sub_sub_2 (g := g') (r := 0) A A' C C'
theorem graded_pair_smul (t : R) : t • block_diag A C = block_diag (t • A) (t • C) := theta_series_lie_algebra.axiom_dimension_formula.smul_lie_algebra_decomposition (g := g') (r := 0) A C t
theorem graded_mul : block_diag A C * block_diag A' C' = block_diag (A * A') (C * C') := theta_series_lie_algebra.LT.block_matrix_bilinear.blockDiag_mul_block_matrix_bilinear (g := g') (r := 0) A A' C C'
theorem graded_pair_map {S : Type} [Zero S] (f : R → S) (h : f 0 = 0) : (block_diag A C).map f = block_diag (A.map f) (C.map f) :=
  theta_series_lie_algebra.LT.block_matrix_bilinear.blockDiag_map_block_matrix_bilinear (g := g') (r := 0) f h A C
variable {A A' C C'}
theorem graded_pair_injective (h : block_diag A C = block_diag A' C') : A = A' ∧ C = C' := theta_series_lie_algebra.axiom_dimension_formula.block_diag_injective_lie_algebra_decomposition (g := g') (r := 0) h
end
theorem support_at_zero_iff {σ : triplet_structure g'} : σ ∈ extended_siegel_domain g' 0 ↔ σ ∈ symm_implies g' := ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem T_decomposition (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {σ : triplet_structure g'} (h : σ ∈ symm_implies g') : theta_series_lie_algebra.to_onnf_abbrev (g := g') (r := 0) σ = real_cast_bound_at_level (cast_to_complex σ) := by
  have := congrArg theta_series_lie_algebra.submatrix_top_left_sum_type (a.l.complex_conjugation_axioms_2 g' 0 σ (support_at_zero_iff.2 h)).2.2.1
  rw [((a.l.seminorm_axioms_2 g' 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1] at this
  refine Eq.trans ?_ this
  ext (i | i) (j | j) <;> rfl
theorem lie_orthogonal_bound (𝔥 : Lie (g + r)) : theta_series_lie_algebra.pair_well_formed g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨_, rfl, rfl⟩
  simpa using 𝔥.zero_mem)
theorem iterate_R_ge_two {k : ℕ} {x : vec_2 k ℝ} {A : Matrix (Fin k) (Fin n) ℂ} : unit_conjugate ((2 : ℝ) • x) = A *ᵥ ((2 * I) • μ) ↔ unit_conjugate x = A *ᵥ (I • μ) := by
  rw [mul_smul, mulVec_smul, show unit_conjugate ((2 : ℝ) • x) = (2 : ℂ) • unit_conjugate x from funext fun i => by simp [unit_conjugate]]
  exact (smul_right_injective _ two_ne_zero).eq_iff

variable (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (c : automorphic_forms_lie_algebra.group_action_separation_structure B.D.L B.D.y₀ g' m)
theorem evaluation_formula_gauge_maps_and_lattice_decompositions (x : vec_2 B.D.n ℝ) : real_cast_bound_at_level (c.matrix_update_algebra_hom x) = continuous_linear_map_pi_proj ℂ c (unit_conjugate ((2 : ℝ) • x)) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℂ c (unit_conjugate c.t) := by
  rw [automorphic_forms_lie_algebra.B.card_eq_double, ← map_smul]
  generalize (2 : ℝ) • x = y
  ext; simp [real_cast_bound_at_level, rho_linear_map_apply, z_linear_map_apply, Matrix.sum_apply, unit_conjugate]
theorem complex_real_map_additive (x w) : (continuous_linear_map_pi_proj ℂ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℂ c w).map re = continuous_linear_map_pi_proj ℝ c (re ∘ x) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c (re ∘ w) := by
  ext; simp [rho_linear_map_apply, z_linear_map_apply, Matrix.sum_apply]
theorem complex_rational_map_additive (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (continuous_linear_map_pi_proj ℂ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℂ c w).map φ = continuous_linear_map_pi_proj ℚ c (φ ∘ x) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c (φ ∘ w) := by
  ext; simp [rho_linear_map_apply, z_linear_map_apply, Matrix.sum_apply, mul_comm (x _), mul_comm (w _), ← Rat.smul_def, mul_comm (φ _)]
def is_real_vector (R : Type) [Field R] : (vec_2 n R × vec_2 m R) →ₗ[R] matrix_over (g + g' + (r + 0)) R where
  toFun p := block_diag (ex R e.ρ p.1) (continuous_linear_map_pi_proj R c (map_int_poly_to_rat R e.α *ᵥ p.1) + low_level_map_evaluation_maps_and_complement_decomposition_3 R c p.2)
  map_add' p q := by
    simp only [graded_pair_additive, Prod.fst_add, Prod.snd_add, map_add, mulVec_add]
    exact congrArg _ (add_add_add_comm ..)
  map_smul' t p := by simp only [graded_pair_smul, Prod.smul_fst, Prod.smul_snd, map_smul, mulVec_smul, smul_add, RingHom.id_apply]
theorem pair_to_lie_eval (x w) : is_real_vector e c ℚ (x, w) = block_diag (e.ρ x) (continuous_linear_map_pi_proj ℚ c (e.α *ᵥ x) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w) := congrArg (block_diag · _) (extend_scalars_map_commutes e.ρ LinearMap.id x)
theorem pair_to_lie_map_commutes (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (is_real_vector e c ℂ (x, w)).map φ = is_real_vector e c ℚ (φ ∘ x, φ ∘ w) := by
  rw [pair_to_lie_eval, ← extend_scalars_map_commutes, ← map_mulVec_rational_matrix, ← complex_rational_map_additive]; exact graded_pair_map _ _ _ φ.map_zero
theorem rho_bracket_identity (x w y v) : ⁅is_real_vector e c ℚ (x, w), is_real_vector e c ℚ (y, v)⁆ = is_real_vector e c ℚ (ad D.L ℚ x *ᵥ y, 0) := by
  rw [Ring.lie_def, pair_to_lie_eval, pair_to_lie_eval, pair_to_lie_eval, graded_mul, graded_mul, graded_pair_subtractive, automorphic_forms_lie_algebra.B.commutator_product_antisymmetry, (e.commutator_x x).2.2, operator_factorization, map_zero, add_zero (continuous_linear_map_pi_proj ℚ c _)]
theorem pair_to_lie_injective_fst {x w y v} (h : is_real_vector e c ℚ (x, w) = is_real_vector e c ℚ (y, v)) : x = y := by
  rw [pair_to_lie_eval, pair_to_lie_eval] at h
  exact inj e (graded_pair_injective h).1 (injectivity_of_decomposition c B.D.mem (rho_z_commute c w) (rho_z_commute c v) (graded_pair_injective h).2)
def braid_structure (D : theta_structure_torus_fourier_theta_series n) (U : nat_le_mul_class n) : Prop := ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem ad_invariant_top : braid_structure D ⊤ := fun _ _ _ _ => trivial
theorem ad_invariant_bot : braid_structure D ⊥ := by rintro _ - _ rfl; exact mulVec_zero _
variable {U : nat_le_mul_class n} (u : braid_structure D U)
def lie_subalgebra_from_subspace : Lie (g + g' + (r + 0)) := { (U.prod ⊤).map (is_real_vector e c ℚ) with
  lie_mem' := by
    rintro _ _ ⟨p, a, rfl⟩ ⟨q, b, rfl⟩
    exact ⟨(_, 0), ⟨u _ a.1 _ b.1, trivial⟩, (rho_bracket_identity e c p.1 p.2 q.1 q.2).symm⟩ }
theorem lie_subalgebra_mem_iff {A} : A ∈ lie_subalgebra_from_subspace e c u ↔ ∃ x ∈ U, ∃ w, is_real_vector e c ℚ (x, w) = A :=
  ⟨fun ⟨p, a, h⟩ => ⟨p.1, a.1, p.2, h⟩, fun ⟨x, a, w, h⟩ => ⟨(x, w), ⟨a, trivial⟩, h⟩⟩
theorem complex_extension_mem_iff {x w} : is_real_vector e c ℂ (x, w) ∈ theta_series_lie_algebra.cons_bit (lie_subalgebra_from_subspace e c u) ↔ x ∈ span_rational_set ℂ (U : Set (vec_2 n ℚ)) := by
  rw [theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent, ring_hom_commutes.rational_span_characterization_subspace_rational_lift]
  refine forall_congr' fun φ => ?_
  rw [pair_to_lie_map_commutes, lie_subalgebra_mem_iff]
  exact ⟨fun ⟨y, a, v, h⟩ => pair_to_lie_injective_fst e c h ▸ a, fun a => ⟨_, a, _, rfl⟩⟩
theorem span_le_iff : theta_series_lie_algebra.cons_bit (lie_subalgebra_from_subspace e c u) ≤ LinearMap.range (is_real_vector e c ℂ) := Submodule.span_le.2 (by
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
  refine ⟨(bounded_of_le ℂ p.1, bounded_of_le ℂ p.2), matrix_eq_of_map_linear_eq fun φ => ?_⟩
  have k : ∀ {N} (x : vec_2 N ℚ), φ ∘ bounded_of_le ℂ x = φ 1 • x := fun x => funext fun i =>
    (congrArg φ (Rat.smul_one_eq_cast ℂ _).symm).trans ((φ.map_smul _ _).trans (mul_comm _ _))
  rw [pair_to_lie_map_commutes, k, k, ← Prod.smul_mk, map_smul, ← map_smul_rational_matrix_special_eigenspace_transform, one_smul]; rfl)
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem theta_proportionality : ∀ A ∈ lie_subalgebra_from_subspace e c u, theta_series_lie_algebra.is_block_upper_triangular A := fun A h => by
  obtain ⟨x, -, w, rfl⟩ := (lie_subalgebra_mem_iff e c u).1 h
  obtain ⟨s, t, k⟩ := (e.commutator_x x).1
  rw [pair_to_lie_eval]
  exact ⟨(theta_series_lie_algebra.axiom_dimension_formula.block_diag_pred_iff (g := g') (r := 0)).2 ⟨s, automorphic_forms_lie_algebra.B.closure_is_subalgebra c a.G.f.analytic_coord_subalg_2 _ ((automorphic_forms_lie_algebra.B.rational_algebra_membership_characterization c _).2 ⟨_, _, rfl⟩)⟩, t,
    (theta_series_lie_algebra.axiom_dimension_formula.block_diag_low_eigenvalue_split (g := g') (r := 0) t).2 ⟨k, fun j => j.elim0⟩⟩
variable {c} {τ : vec_2 B.D.n ℝ → triplet_structure g'} (p_lifts_to_ring : fast_growing_bounds_algebraic.B.morphism_data_spectral_diophantine_framework c τ)
include p_lifts_to_ring
theorem weight_vector_image (h : μ ∈ affine_set D μ₀) : reindexed_product_function e τ μ ∈ extended_siegel_domain (g + g') (r + 0) ∧ theta_series_lie_algebra.to_onnf_abbrev (reindexed_product_function e τ μ) = is_real_vector e c ℂ ((2 * I) • μ, unit_conjugate c.t) := by
  obtain ⟨x, p, q⟩ := sigma_mu_in_BX e h
  obtain ⟨k, -, k'⟩ := (a.l.pair_product_compat g r g' 0).1 (e.σ μ).1 (τ (e.σ μ).2)
  have o := p_lifts_to_ring _ x.2
  have s := k.2 ⟨x.1, support_at_zero_iff.2 o.1.1⟩
  refine ⟨s, (k' s).trans ?_⟩
  rw [T_decomposition a o.1.1, o.2, evaluation_formula_gauge_maps_and_lattice_decompositions, iterate_R_ge_two.2 p, q]; rfl
theorem good_filter (h : μ ∈ affine_set D μ₀) : theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_from_subspace e c u) (reindexed_product_function e τ μ) ↔ μ ∈ span_rational_set ℂ (U : Set (vec_2 n ℚ)) := by
  obtain ⟨p, q⟩ := weight_vector_image e a p_lifts_to_ring h
  rw [theta_series_lie_algebra.good_sequence_properties, and_iff_right p, and_iff_right (theta_proportionality e c u a), q, complex_extension_mem_iff, Submodule.smul_mem_iff _ (by simp)]
variable (pt : automorphic_forms_lie_algebra.hodge_locus_property)
include pt
theorem surj_onto_image {T} (h : theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_from_subspace e c u) T) : T ∈ reindexed_product_function e τ '' affine_set D μ₀ := by
  obtain ⟨⟨ν, w⟩, k⟩ := span_le_iff e c u h.2.2
  obtain ⟨μ, rfl⟩ : ∃ μ, (2 * I) • μ = ν := ⟨(2 * I)⁻¹ • ν, smul_inv_smul₀ (by simp) _⟩
  obtain ⟨s, σ, rfl⟩ := theta_series_lie_algebra.axiom_dimension_formula.fromBlocks_2 (g := g') (r := 0) a.l.complex_conjugation_axioms_2 h.1 k.symm
  obtain ⟨matrix_right_inverse, -, matrix_left_inverse⟩ := (a.l.pair_product_compat g r g' 0).1 s σ
  obtain ⟨m1, double_poly_map⟩ := matrix_right_inverse.1 h.1
  obtain ⟨p, q⟩ := graded_pair_injective (k.trans (matrix_left_inverse h.1))
  replace q := q.trans (T_decomposition a double_poly_map.2)
  obtain ⟨x, hx, o⟩ := pt g' _ m _ _ c B.D.mem σ ((theta_series_lie_algebra.siegel_parabolic_covering.U.mem_complexify_cone_iff a.G.f.complexification_tensor_lift).2 ⟨double_poly_map.2, (automorphic_forms_lie_algebra.B.toR_mem_span_toR c _).2
    ⟨_, _, (congrArg (Matrix.map · re) q).symm.trans (complex_real_map_additive c _ _)⟩⟩)
  have z := (sigma_mem_BX_iff_conditions e (μ := μ) (x := (s, x))).2 ⟨⟨m1, hx⟩, iterate_R_ge_two.1 (injectivity_of_decomposition c B.D.mem (rho_z_commute c _) (rho_z_commute c _)
    (q.trans ((congrArg real_cast_bound_at_level o.2).trans (evaluation_formula_gauge_maps_and_lattice_decompositions c x)))).symm, p.symm⟩
  refine ⟨μ, z.1, ?_⟩
  rw [reindexed_product_function, ← z.2]
  exact congrArg (combine_integrals (g := g') (r := 0) s) ((a.G.f.complexification_tensor_lift g').2.1 (p_lifts_to_ring x hx).1.1 double_poly_map.2 ((p_lifts_to_ring x hx).2.trans o.2.symm))
theorem g_S_bound (h : μ ∈ h_omega_set D μ₀ U) : theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_from_subspace e c u) (reindexed_product_function e τ μ) ∧ theta_series_lie_algebra.shifted_set (lie_subalgebra_from_subspace e c u) (reindexed_product_function e τ μ) = reindexed_product_function e τ '' h_omega_set D μ₀ U := by
  have k := (good_filter e u a p_lifts_to_ring h.1).2 h.2
  refine ⟨k, Set.ext fun T => k.kernel_membership_iff_stability.trans ⟨fun t => ?_, ?_⟩⟩
  · obtain ⟨ν, p, rfl⟩ := surj_onto_image e u a p_lifts_to_ring pt t
    exact ⟨ν, ⟨p, (good_filter e u a p_lifts_to_ring p).1 t⟩, rfl⟩
  · rintro ⟨ν, p, rfl⟩
    exact (good_filter e u a p_lifts_to_ring p.1).2 p.2
theorem top (h : μ ∈ affine_set D μ₀) : theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_from_subspace e c ad_invariant_top) (reindexed_product_function e τ μ) ∧ theta_series_lie_algebra.shifted_set (lie_subalgebra_from_subspace e c ad_invariant_top) (reindexed_product_function e τ μ) = reindexed_product_function e τ '' affine_set D μ₀ := by
  have k : h_omega_set D μ₀ ⊤ = affine_set D μ₀ := Set.ext fun _ => and_iff_left (ring_hom_commutes.rational_span_characterization_subspace_rational_lift.2 fun _ => trivial)
  exact k ▸ g_S_bound e ad_invariant_top a p_lifts_to_ring pt (k.ge h)
theorem conjugate_sandwich_eq_id {𝔩 T} (h : theta_series_lie_algebra.good_sequence_properties 𝔩 T) (s : theta_series_lie_algebra.shifted_set 𝔩 T ⊆ reindexed_product_function e τ '' affine_set D μ₀) :
    ∃ U, braid_structure D U ∧ (h_omega_set D μ₀ U).Nonempty ∧ theta_series_lie_algebra.shifted_set 𝔩 T = reindexed_product_function e τ '' h_omega_set D μ₀ U := by
  obtain ⟨U, hU'⟩ : ∃ U : nat_le_mul_class n, ∀ x, x ∈ U ↔ ∃ w, is_real_vector e c ℚ (x, w) ∈ 𝔩 := ⟨(𝔩.toSubmodule.comap (is_real_vector e c ℚ)).map (LinearMap.fst _ _ _),
    fun x => ⟨by rintro ⟨p, k, rfl⟩; exact ⟨p.2, k⟩, fun ⟨w, k⟩ => ⟨(x, w), k, rfl⟩⟩⟩
  have u : braid_structure D U := fun x p y q => let ⟨w, p⟩ := (hU' x).1 p; let ⟨v, q⟩ := (hU' y).1 q
    (hU' _).2 ⟨0, rho_bracket_identity e c x w y v ▸ 𝔩.lie_mem p q⟩
  have s' : theta_series_lie_algebra.shifted_set 𝔩 T ⊆ reindexed_product_function e τ '' h_omega_set D μ₀ U := fun T' t => by
    obtain ⟨ν, p, rfl⟩ := s t
    have := (h.kernel_membership_iff_stability.1 t).2.2
    rw [(weight_vector_image e a p_lifts_to_ring p).2, theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent] at this
    exact ⟨ν, ⟨p, (Submodule.smul_mem_iff _ (show 2 * I ≠ 0 by simp)).1 (ring_hom_commutes.rational_span_characterization_subspace_rational_lift.2 fun φ => (hU' _).2 ⟨_, pair_to_lie_map_commutes e c φ _ _ ▸ this φ⟩)⟩, rfl⟩
  obtain ⟨μ, p, rfl⟩ := s' (theta_series_lie_algebra.y_in 𝔩 h.1)
  refine ⟨U, u, ⟨μ, p⟩, s'.antisymm ?_⟩
  obtain ⟨t1, t2⟩ := top e a p_lifts_to_ring pt p.1
  obtain ⟨-, mt, fiber_norm_scaling, nz, -, un⟩ := (a.l.orbit_stabilizer_axioms_2 _ _).2.2 _ h.1
  obtain ⟨-, u1, double_submodule_via_product, -⟩ := un ⊥ (by rintro _ rfl; exact isSymm_zero)
  have product_bound_cubic := fun 𝔩 h => (a.l.orbit_topology (g + g') (r + 0) 𝔩 (reindexed_product_function e τ μ) h).2.2.2.1
  have ce : ∀ A ∈ lie_subalgebra_from_subspace e c ad_invariant_top, ∀ Z ∈ lie_subalgebra_from_subspace e c ad_invariant_bot, ⁅A, Z⁆ = 0 := fun A p Z q => by
    obtain ⟨x, -, w, rfl⟩ := (lie_subalgebra_mem_iff e c _).1 p
    obtain ⟨_, rfl, v, rfl⟩ := (lie_subalgebra_mem_iff e c _).1 q
    rw [rho_bracket_identity, mulVec_zero]; exact map_zero _
  have integer_matrix_one := (nz _ (theta_proportionality e c ad_invariant_bot a)).2 ((mt _ t1.2.2).trans fun A p =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun Z q => ce A p Z q ▸ zero_mem _)
  have total_scale := ((product_bound_cubic _ integer_matrix_one _ u1).2.2.2.1.1 fun T t => by
    obtain ⟨ν, q, rfl⟩ := t2.le (theta_series_lie_algebra.lie_ideal_kernel_subset (show lie_subalgebra_from_subspace e c ad_invariant_bot ≤ lie_subalgebra_from_subspace e c ad_invariant_top from fun _ ⟨p, _, k⟩ => ⟨p, ⟨trivial, trivial⟩, k⟩) _ t)
    have := t.2
    rw [(weight_vector_image e a p_lifts_to_ring q).2, (weight_vector_image e a p_lifts_to_ring p.1).2, ← map_sub, Prod.mk_sub_mk, complex_extension_mem_iff, ← smul_sub, Submodule.smul_mem_iff _ (by simp),
      ring_hom_commutes.rational_span_characterization_subspace_rational_lift] at this
    rw [sub_eq_zero.1 (vec_eq_of_map_linear_eq_zero this)]
    exact theta_series_lie_algebra.y_in _ h.1).trans ((theta_series_lie_algebra.lie_ideal_monotone inf_le_right _).trans double_submodule_via_product.le)
  obtain ⟨one_le_y_x, y2⟩ := (product_bound_cubic _ (product_bound_cubic _ (fiber_norm_scaling _ h).1 _ (fiber_norm_scaling _ t1).1).1 _ integer_matrix_one).2.2.2.2 fun Z q => (LieSubalgebra.mem_normalizer_iff _ _).2 fun A p => by
    rw [← lie_skew, ce A p.2 Z q, neg_zero]; exact zero_mem _
  rw [finrank_bot] at total_scale
  rw [← (g_S_bound e u a p_lifts_to_ring pt p).2]
  refine (theta_series_lie_algebra.lie_ideal_kernel_subset (fun A k => ?_) _).trans ((product_bound_cubic _ one_le_y_x _ (fiber_norm_scaling _ h).1).2.2.2.1.2
    (le_trans (by omega) (theta_series_lie_algebra.lie_ideal_monotone (le_inf le_sup_left inf_le_left) _)))
  obtain ⟨x, k', w, rfl⟩ := (lie_subalgebra_mem_iff e c u).1 k
  obtain ⟨v, k⟩ := (hU' x).1 k'
  rw [show (x, w) = (x, v) + (0, w - v) by simp, map_add]
  exact add_mem ((le_sup_left : _ ≤ _ ⊔ lie_subalgebra_from_subspace e c ad_invariant_bot) ⟨k, _, ⟨trivial, trivial⟩, rfl⟩)
    ((le_sup_right : _ ≤ (𝔩 ⊓ lie_subalgebra_from_subspace e c ad_invariant_top) ⊔ _) ⟨(0, _), ⟨rfl, trivial⟩, rfl⟩)
end diophantine_approximation_bounds_7.theta_transformation_determinant_condition
