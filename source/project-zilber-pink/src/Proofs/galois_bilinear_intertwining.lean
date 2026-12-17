import Proofs.hecke_polynomial_lifting
import Proofs.lie_weight_decomposition
import Proofs.galois_dense_subgroup
import Proofs.countable_field_automorphism
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.LT.A filtration_structure_module_map_teichmuller_2 Complex
open frobenius_lift_framework (graded_structure)
open differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2)
variable {n N m l l₀ : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac N} {L'' : structure_alt_jac m} {Q : Matrix (Fin N) (Fin n) ℂ}

theorem scale_integer_matrix {c : ℂ} (h : ∀ σ : fixed_weight_structure, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := almost_complex_lattice_automorphic.galois_descent_framework.galois_eigenvalue_adjoint_action.galois_fixed_by_valuation_approximation (matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) h
variable (L L' Q) in
def lifting_condition_integrality_embedding_bounded : Prop := ∀ x y, Q *ᵥ B L x y = B L' (Q *ᵥ x) (Q *ᵥ y)
theorem bilinear_intertwine_iff_adjoint : lifting_condition_integrality_embedding_bounded L L' Q ↔ ∀ x, Q * ad L ℂ x = ad L' ℂ (Q *ᵥ x) * Q := forall_congr' fun x =>
  (ext_iff_mulVec.trans (forall_congr' fun y => by rw [b_eq_ad_mul_vec, b_eq_ad_mul_vec, mulVec_mulVec, mulVec_mulVec])).symm
theorem lifting_condition_integrality_embedding_bounded.mul {Q' : Matrix (Fin m) (Fin N) ℂ} (a : lifting_condition_integrality_embedding_bounded L' L'' Q') (b : lifting_condition_integrality_embedding_bounded L L' Q) : lifting_condition_integrality_embedding_bounded L L'' (Q' * Q) := fun x y => by
  rw [← mulVec_mulVec, b, a, mulVec_mulVec, mulVec_mulVec]
theorem lifting_condition_integrality_embedding_bounded.map (a : lifting_condition_integrality_embedding_bounded L L' Q) (σ : fixed_weight_structure) : lifting_condition_integrality_embedding_bounded L L' (Q.map σ) := fun x y => by
  rw [← s_symm_inverse_left σ x, ← s_symm_inverse_left σ y, ← s_preserves_b, ← s_matrix_compat, ← s_matrix_compat, ← s_matrix_compat, a, s_preserves_b]
theorem lifting_condition_integrality_embedding_bounded.action_preserves_membership {L' : structure_alt_jac n} {P P' : sq_matrix n ℂ} (a : lifting_condition_integrality_embedding_bounded L L' P) (e : P * P' = 1) : lifting_condition_integrality_embedding_bounded L' L P' := fun x y => by
  rw [← one_mulVec (B L _ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a, mulVec_mulVec x, mulVec_mulVec y, e, one_mulVec, one_mulVec]
theorem galois_preserves_lattice_membership_valuation_embedding_lifting {H : graded_structure N l} {x} (σ : fixed_weight_structure) (h : x ∈ kernel_zero_submodule H) : S σ x ∈ kernel_zero_submodule H := fun i f => (congrArg σ (h i f)).trans (map_zero σ)
theorem intertwining_matrix_structure_valuation_embedding_lifting.map {H : graded_structure N l} {H₀ : graded_structure n l₀} (q : intertwining_matrix_structure_valuation_embedding_lifting H H₀ Q) (σ : fixed_weight_structure) : intertwining_matrix_structure_valuation_embedding_lifting H H₀ (Q.map σ) :=
  ⟨q.σ, q.σ₀, bilinear_intertwine_iff_adjoint.1 (lifting_condition_integrality_embedding_bounded.map q.commutator_x σ), fun v => let ⟨w, e⟩ := q.surjectivity_alpha (S σ.symm v); ⟨S σ w, by rw [← s_matrix_compat, e, s_symm_inverse_left]⟩,
    fun x h => by rw [← s_symm_inverse_left σ x, ← s_matrix_compat]; exact galois_preserves_lattice_membership_valuation_embedding_lifting σ (q.eval_shift_hom _ (galois_preserves_lattice_membership_valuation_embedding_lifting _ h))⟩
theorem local_chart_structure_nonvanishing_interpolation.map {π} (h : local_chart_structure_nonvanishing_interpolation L π) (σ : fixed_weight_structure) : local_chart_structure_nonvanishing_interpolation L (π.map σ) := fun x => ext_iff_mulVec.2 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← b_eq_ad_mul_vec, ← b_eq_ad_mul_vec, ← s_symm_inverse_left σ x, ← s_symm_inverse_left σ y, ← s_preserves_b, ← s_matrix_compat, ← s_matrix_compat, h.r, s_preserves_b]
theorem local_chart_structure_nonvanishing_interpolation.matrix_conjugate {π P P' : sq_matrix n ℂ} {L' : structure_alt_jac n} (h : local_chart_structure_nonvanishing_interpolation L π) (a : lifting_condition_integrality_embedding_bounded L L' P) (e : P * P' = 1) : local_chart_structure_nonvanishing_interpolation L' (P * π * P') :=
  fun x => ext_iff_mulVec.2 fun y => by
    simp only [← mulVec_mulVec, ← b_eq_ad_mul_vec]
    rw [a.action_preserves_membership e, h.r, a, mulVec_mulVec x, e, one_mulVec]
theorem all_data_admit_good_polynomial_valuation_embedding_lifting_3 : all_data_admit_good_polynomial_valuation_embedding_lifting_2 := fun D C g => by
  obtain ⟨σ, u, -, hm, c⟩ := g.approximation_main_estimate
  have e := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u)
  rw [M.span_equals] at c
  have k : ∀ x, g.P₀ *ᵥ x ∈ cons_bit g.𝔱 ↔ x ∈ kernel_zero_submodule g.H₀ := fun x => ⟨fun a => orthogonal_complement_is_weight_set σ fun h b => mulVec_injective_of_isUnit u (by
    rw [bilinear_intertwine_iff_adjoint.2 hm, M.bilinear_form_vanishes_on_special_set g.tower_one_lower_bound _ (c h b) _ a, mulVec_zero]), c x⟩
  refine ⟨g.tower_one_lower_bound, σ, u, hm, k, fun τ => ⟨σ, σ, bilinear_intertwine_iff_adjoint.1 (((bilinear_intertwine_iff_adjoint.2 hm).action_preserves_membership e).mul ((bilinear_intertwine_iff_adjoint.2 hm).map τ)), mulVec_surjective_iff_isUnit.2
    ((IsUnit.of_mul_eq_one_right _ e).mul (u.map τ.toRingHom.mapMatrix)), fun x a => (k _).1 ?_⟩⟩
  rw [mulVec_mulVec, ← mul_assoc, e, one_mul, ← s_symm_inverse_left τ x, ← s_matrix_compat]
  exact M.formal_sum_in_subring τ (c _ (galois_preserves_lattice_membership_valuation_embedding_lifting _ a))

variable {D : data_bundle_almost_complex_lattice_automorphic} {s : filtration_structure_module_map_teichmuller_2.approx_condition_A} {y y' : vec_2 D.n ℝ} {E : Matrix (Fin s.s.N) (Fin D.n) ℂ} {g : sq_matrix s.s.N ℂ}
variable (s y E) in
structure period_domain_seminorm_axiom_bundle : Prop where
  surjectivity_alpha : Function.Surjective E.mulVec
  lm : lifting_condition_integrality_embedding_bounded D.L s.H.L E
  ker : ∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.embed_right_real y' *ᵥ x = 0
  rk : (E * D.filter_add_step y).rank = s.s.m
  up : ∀ x, E *ᵥ D.filter_add_step y *ᵥ x ∈ vanishing_submodule_algebraic_group_decomposition s.H ℂ (positive_dot_set s.μ) ∧ E *ᵥ (1 - D.pm y) *ᵥ x ∈ vanishing_submodule_algebraic_group_decomposition s.H ℂ (positive_dot_set (-s.μ))ᶜ
theorem frame_iff_frame_at_point : matrix_degree_bounded.Frame s.s y E ↔ period_domain_seminorm_axiom_bundle s y E := by
  have r : E.rank = s.s.N ↔ Function.Surjective E.mulVec :=
    ⟨fun h => LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (by simp))),
      fun h => by rw [Matrix.rank, LinearMap.range_eq_top.2 h]; simp⟩
  have v : ∀ (A : sq_matrix D.n ℂ) a, E a ᵥ* A = 0 ↔ ∀ x, (E *ᵥ A *ᵥ x) a = 0 := fun A a =>
    dotProduct_eq_zero_iff.symm.trans (forall_congr' fun x => by rw [← dotProduct_mulVec]; rfl)
  have w_of_EE_identity : ∀ a, s.s.w a ≠ 2 ↔ s.H.wt a ∉ positive_dot_set s.μ := fun a => by
    have := s.hH.2.2 a; have := (s.s.w a).2
    simp only [positive_dot_set, Set.mem_setOf_eq, Ne, Fin.ext_iff]; omega
  have w_of_WEx_identity : ∀ a, s.s.w a = 0 ↔ s.H.wt a ∉ (positive_dot_set (-s.μ))ᶜ := fun a => by
    have := s.hH.2.2 a
    simp only [positive_dot_set, Set.mem_compl_iff, Set.mem_setOf_eq, Fin.ext_iff, dotProduct_neg]; omega
  have W_cubed_zero : ∀ a, E a ᵥ* D.pm y = E a ↔ E a ᵥ* (1 - D.pm y) = 0 := fun a => by rw [vecMul_sub, vecMul_one, sub_eq_zero, eq_comm]
  simp only [matrix_degree_bounded.Frame, r, ← s.hH.2.1, ← bilinear_intertwine_iff_adjoint, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, v]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun x => ⟨fun i f => (e i).1 f x, fun i f => (e i).2 f x⟩⟩,
    fun f => ⟨f.1, f.2, f.3, f.4, fun i => ⟨fun a x => (f.5 x).1 i a, fun a x => (f.5 x).2 i a⟩⟩⟩
theorem period_domain_seminorm_axiom_bundle.mul (f : period_domain_seminorm_axiom_bundle s y E) (a : Lie.is_good_transform s.H.L g) (r : (g * E * D.filter_add_step y').rank = s.s.m)
    (u : ∀ x, (g * E) *ᵥ D.filter_add_step y' *ᵥ x ∈ vanishing_submodule_algebraic_group_decomposition s.H ℂ (positive_dot_set s.μ) ∧ (g * E) *ᵥ (1 - D.pm y') *ᵥ x ∈ vanishing_submodule_algebraic_group_decomposition s.H ℂ (positive_dot_set (-s.μ))ᶜ) : period_domain_seminorm_axiom_bundle s y' (g * E) :=
  ⟨fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := f.surjectivity_alpha w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩, (bilinear_intertwine_iff_adjoint.2 a.2).mul f.lm, fun x => by
      rw [← f.ker, ← mulVec_mulVec, (mulVec_injective_of_isUnit a.1).eq_iff' (mulVec_zero _)], r, u⟩
theorem period_domain_seminorm_axiom_bundle.matrix_conjugate (f : period_domain_seminorm_axiom_bundle s y E) (a : Lie.is_good_transform s.H.L g) {G G' : sq_matrix D.n ℂ} (b : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure D.L G) (e : G * G' = 1) (c : unit_conjugate y' = G *ᵥ unit_conjugate y)
    (k : g * E = E * G') : period_domain_seminorm_axiom_bundle s y' (g * E) := by
  have t : G' * D.embed_right_real y' = D.embed_right_real y * G' := by rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, b.action_preserves_membership e, c, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; rfl
  have t2 : G' * D.embed_right_real y' ^ 2 = D.embed_right_real y ^ 2 * G' := SemiconjBy.pow_right t 2
  have p1 : G' * D.filter_add_step y' = D.filter_add_step y * G' := by simp [data_bundle_almost_complex_lattice_automorphic.filter_add_step, mul_add, add_mul, t, t2]
  have p2 : G' * (1 - D.pm y') = (1 - D.pm y) * G' := by simp [data_bundle_almost_complex_lattice_automorphic.pm, mul_sub, sub_mul, t, t2]
  refine f.mul a (by
    rw [k, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse e), f.rk]) fun x => ?_
  rw [k, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec x G', mulVec_mulVec x G', p1, p2, ← mulVec_mulVec, ← mulVec_mulVec]
  exact f.up _
theorem frame_component_formula {H : graded_structure N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (f : lifting_condition_integrality_embedding_bounded D.L H.L E) {z} (e : E *ᵥ (-I • unit_conjugate y) = z) (c : z ∈ kernel_zero_submodule H) (x a) :
    (E *ᵥ D.filter_add_step y *ᵥ x) a = (property_z_monotone_in_R H a z + property_z_monotone_in_R H a z ^ 2) / 2 * (E *ᵥ x) a ∧
      (E *ᵥ (1 - D.pm y) *ᵥ x) a = (2 + property_z_monotone_in_R H a z - property_z_monotone_in_R H a z ^ 2) / 2 * (E *ᵥ x) a := by
  have k : ∀ x, (E *ᵥ D.embed_right_real y *ᵥ x) a = I * property_z_monotone_in_R H a z * (E *ᵥ x) a := fun x => by
    rw [mul_assoc, ← bilinear_on_kernel c, ← e, ← f, map_smul, LinearMap.smul_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    simp [b_eq_ad_mul_vec, data_bundle_almost_complex_lattice_automorphic.embed_right_real]
  simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, sq, neg_mulVec, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, one_mulVec, mulVec_neg, mulVec_sub,
    mulVec_add, mulVec_smul, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
  exact ⟨by linear_combination (-(property_z_monotone_in_R H a z + property_z_monotone_in_R H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I,
    by linear_combination (-(property_z_monotone_in_R H a z - property_z_monotone_in_R H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I⟩
theorem period_domain_seminorm_axiom_bundle.co (f : period_domain_seminorm_axiom_bundle s y E) (c : E *ᵥ (-I • unit_conjugate y) ∈ kernel_zero_submodule s.H) : derivation_basis_structure s.H s.μ (E *ᵥ (-I • unit_conjugate y)) := by
  generalize e : E *ᵥ (-I • unit_conjugate y) = z at *
  have k : ∀ a, (s.H.wt a ⬝ᵥ s.μ ≤ 0 → property_z_monotone_in_R s.H a z + property_z_monotone_in_R s.H a z ^ 2 = 0) ∧ (s.H.wt a ⬝ᵥ s.μ < 0 → property_z_monotone_in_R s.H a z = -1) := fun a => by
    obtain ⟨x, u⟩ := f.surjectivity_alpha (prime_bound a)
    obtain ⟨p1, p2⟩ := frame_component_formula f.lm e c x a
    rw [u, show prime_bound a a = 1 from Pi.single_eq_same _ _] at p1 p2
    have : s.H.wt a ⬝ᵥ s.μ ≤ 0 → property_z_monotone_in_R s.H a z + property_z_monotone_in_R s.H a z ^ 2 = 0 := fun b => by linear_combination 2 * (f.up x).1 a b.not_gt - 2 * p1
    exact ⟨this, fun b => by linear_combination (f.up x).2 a (not_not.2 (count_in_set.not_right.2 b.not_ge)) - p2 + this b.le / 2⟩
  refine ⟨c, fun a => ?_⟩
  obtain ⟨b, u⟩ := differential_order.weight_inverse_exists s.hH.1 a
  have v := k b
  rw [differential_order.weight_dot_product_negation u, liouville_property_negation s.hH.1 c u] at v
  have := s.hH.2.2 a
  have := (s.s.w a).2
  rcases lt_trichotomy (s.H.wt a ⬝ᵥ s.μ) 0 with t | t | t
  · rw [(k a).2 t, show s.H.wt a ⬝ᵥ s.μ = -1 by omega]; simp
  · rw [t, Int.cast_zero]; linear_combination (k a).1 t.le / 2 - v.1 (by omega) / 2
  · rw [show s.H.wt a ⬝ᵥ s.μ = 1 by omega, Int.cast_one]; linear_combination -v.2 (by omega)

variable {𝔱 : nat_le_mul_class D.n} {H₀ : graded_structure D.n l₀} {P : sq_matrix D.n ℂ}
namespace main_structure_graded_algebra_evaluation_complex
variable (d : main_structure_graded_algebra_evaluation_complex D 𝔱 H₀ P)
include d
theorem r : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 d.un)
theorem p_lifts_to_ring : P⁻¹ * P = 1 := mul_eq_one_comm.1 d.r
theorem int_to_real_add_hom (x) : P *ᵥ P⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, d.r, one_mulVec]
theorem tower_10_pow_100 (x) : P⁻¹ *ᵥ P *ᵥ x = x := by rw [mulVec_mulVec, d.p_lifts_to_ring, one_mulVec]
theorem homogenize_with_none : lifting_condition_integrality_embedding_bounded H₀.L D.L P := bilinear_intertwine_iff_adjoint.2 d.hm
theorem action_preserves_C {x} (h : x ∈ cons_bit 𝔱) : P⁻¹ *ᵥ x ∈ kernel_zero_submodule H₀ := (d.eval_shift_hom _).1 ((d.int_to_real_add_hom x).symm ▸ h)
theorem y0_in_domain_X (c : ℂ) : c • unit_conjugate D.y₀ ∈ cons_bit 𝔱 := Submodule.smul_mem _ _ (M.maps_into d.tower_one_lower_bound.1.2.2)
theorem surjectivity_alpha (f : period_domain_seminorm_axiom_bundle s y E) : Function.Surjective (E * P).mulVec := fun v =>
  let ⟨w, e⟩ := f.surjectivity_alpha v; ⟨P⁻¹ *ᵥ w, by rw [← mulVec_mulVec, d.int_to_real_add_hom, e]⟩
theorem frame_implies_compatibility (f : period_domain_seminorm_axiom_bundle s y E) (c : ∀ a ∈ 𝔱, cartan_involution_structure s.H (E *ᵥ unit_conjugate (int_to_rat_coe a))) : intertwining_matrix_structure_valuation_embedding_lifting s.H H₀ (E * P) :=
  ⟨s.hH.1, d.σ, bilinear_intertwine_iff_adjoint.1 (f.lm.mul d.homogenize_with_none), d.surjectivity_alpha f, fun x a => mulVec_mulVec x E P ▸
    M.span_le_iff (W := (kernel_zero_submodule s.H).comap E.mulVecLin) (fun t b => LT.embedding_equals_composition_map t ▸ c t b) ((d.eval_shift_hom x).2 a)⟩
theorem e_mul_vx_in_eigenspace {H : graded_structure N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (q : intertwining_matrix_structure_valuation_embedding_lifting H H₀ (E * P)) {x} (h : x ∈ cons_bit 𝔱) : E *ᵥ x ∈ kernel_zero_submodule H := by
  rw [← d.int_to_real_add_hom x, mulVec_mulVec]; exact q.eval_shift_hom _ (d.action_preserves_C h)
theorem product_sum_eval (nil : diagonalization_by_weight_action_algebraic_group_decomposition_3) (f : period_domain_seminorm_axiom_bundle s D.y₀ E) {b : Fin s.l → _} (hb : ∀ k, s.H.wt (b k) = Pi.single k 1) : ∃ g ∈ G s.H ⊤ (⊤ : Subring ℂ),
    period_domain_seminorm_axiom_bundle s D.y₀ (g * E) ∧ intertwining_matrix_structure_valuation_embedding_lifting s.H H₀ (g * E * P) ∧ ∃ t : Fin s.l → _, ∀ k, (g * E * P) (b k) (t k) = 1 := by
  have σ := s.hH.1
  have γ := (H_satisfies_conditions σ).1
  obtain ⟨k, matrix_right_inverse, q⟩ := equiv_map_scalar_multiple_exists nil σ d.σ (bilinear_intertwine_iff_adjoint.1 (f.lm.mul d.homogenize_with_none)) (d.surjectivity_alpha f)
  rw [← Matrix.mul_assoc] at q
  have c := d.e_mul_vx_in_eigenspace q (d.y0_in_domain_X (-I))
  have lm := (bilinear_intertwine_iff_adjoint.2 (γ.G_is_in_domain matrix_right_inverse).2).mul f.lm
  have trace_zero_sl2_subalgebra : ∀ v, ∃ x, (k * E) *ᵥ x = v := fun v => let ⟨x, e⟩ := q.surjectivity_alpha v; ⟨P *ᵥ x, (mulVec_mulVec _ _ _).trans e⟩
  have p := frame_component_formula lm rfl c
  have abs_le_one_cases : ∀ a, property_z_monotone_in_R s.H a ((k * E) *ᵥ (-I • unit_conjugate D.y₀)) ∈ ({0, 1, -1} : Set ℂ) := fun a => by
    obtain ⟨x, e⟩ := trace_zero_sl2_subalgebra (prime_bound a)
    obtain ⟨m, u, v⟩ := LT.span_covers_top D.mem (x := P *ᵥ prime_bound (q.row a).choose) (fun z => weight_vector_nonzero_valuation_embedding_lifting (by rw [← d.tower_10_pow_100 (prime_bound _), z, mulVec_zero])) (by
      rw [← d.int_to_real_add_hom (unit_conjugate _), ← b_eq_ad_mul_vec, ← d.homogenize_with_none, bilinear_on_weight_vector (d.action_preserves_C (M.maps_into d.tower_one_lower_bound.1.2.2)), mulVec_smul])
    rw [← d.int_to_real_add_hom (-I • _), mulVec_mulVec, ← q.matrix_eq_entrywise (d.action_preserves_C (d.y0_in_domain_X _)) (q.row a).choose_spec, mulVec_smul, map_smul, v, smul_eq_mul, ← mul_assoc]
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by rw [abs_le] at u; omega
    all_goals simp
  generalize (k * E) *ᵥ (-I • unit_conjugate D.y₀) = z at *
  obtain ⟨ν, v⟩ := eval_is_weight_dot_integer_vector σ c fun a => by
    rcases abs_le_one_cases a with t | t | t
    exacts [⟨0, by simpa using t⟩, ⟨1, by simpa using t⟩, ⟨-1, by simpa using t⟩]
  replace abs_le_one_cases : ∀ a, s.H.wt a ⬝ᵥ ν = 0 ∨ s.H.wt a ⬝ᵥ ν = 1 ∨ s.H.wt a ⬝ᵥ ν = -1 := fun a => by
    have := abs_le_one_cases a
    simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact_mod_cast this
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine s.μ
  obtain ⟨ρ', minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, -⟩ := σ.refine ν
  obtain ⟨k', matrix_left_inverse, e⟩ := differential_order.G_has_inverses γ.tohypothesis_structure_nonzero_weights matrix_right_inverse
  obtain ⟨u, u1, w, ⟨w_of_EE_identity, ω, w_of_WEx_identity, -⟩, u', double_submodule_via_product, rfl⟩ := γ.bruhat_decomposition_gauss (fun a b _ => r1 a b) (fun a b _ => minimum_exponential_sum_implies_zero_derivative a b) matrix_left_inverse
  obtain ⟨x, x1, e1⟩ := differential_order.U_has_inverses γ.tohypothesis_structure_nonzero_weights u1
  obtain ⟨x', c0_prime_bound, e2⟩ := differential_order.U_has_inverses γ.tohypothesis_structure_nonzero_weights double_submodule_via_product
  have one_le_y_x := nonneg_stabilizer_decomposition (γ.unipotent_le_weight_submonoid (C := differential_matrix_data s.μ) (fun a _ b => r2 a b.2) x1).2
  have y2 := nonneg_stabilizer_decomposition (γ.unipotent_le_weight_submonoid (C := differential_matrix_data ν) (fun a _ b => fin24_to_fin4_integer_table a b.2) c0_prime_bound).2
  have key : ∀ a b, x' *ᵥ (k * E) *ᵥ a = (k * E) *ᵥ b → (w * k * E) *ᵥ a = x *ᵥ E *ᵥ b := fun a b t => by
    rw [← one_mulVec (E *ᵥ b), ← mul_eq_one_comm.1 e, ← mulVec_mulVec _ _ k, mulVec_mulVec b, ← t, mulVec_mulVec _ _ x', mul_assoc _ u', e2,
      mul_one, mulVec_mulVec _ x, ← mul_assoc, mul_eq_one_comm.1 e1, one_mul, mulVec_mulVec, Matrix.mul_assoc]
  have a1 := γ.G_is_in_domain (mul_mem w_of_EE_identity matrix_right_inverse)
  have f1 : period_domain_seminorm_axiom_bundle s D.y₀ (w * k * E) := f.mul a1 (by
    rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a1.1), f.rk]) fun a => by
      obtain ⟨b, t⟩ := trace_zero_sl2_subalgebra (x' *ᵥ (k * E) *ᵥ D.filter_add_step D.y₀ *ᵥ a)
      obtain ⟨b', t'⟩ := trace_zero_sl2_subalgebra (x' *ᵥ (k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a)
      have m := y2.1 ((k * E) *ᵥ D.filter_add_step D.y₀ *ᵥ a) fun i j => by
        rcases abs_le_one_cases i with o | o | o <;> simp [(p a i).1, v, o, positive_dot_set] at j ⊢
      have m' := y2.2 ((k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a) fun i j => by
        rcases abs_le_one_cases i with o | o | o <;> simp [o, positive_dot_set] at j
        norm_num [(p a i).2, v, o]
      rw [key _ (D.filter_add_step D.y₀ *ᵥ b) (funext fun i => by
          have := m i
          rw [(p b i).1, t]
          rcases abs_le_one_cases i with o | o | o <;> simp_all only [positive_dot_set, Set.mem_setOf_eq] <;> norm_num at this ⊢ <;> exact this),
        key _ ((1 - D.pm D.y₀) *ᵥ b') (funext fun i => by
          have := m' i
          rw [(p b' i).2, t']
          rcases abs_le_one_cases i with o | o | o <;> simp_all only [positive_dot_set, Set.mem_setOf_eq, Set.mem_compl_iff, dotProduct_neg] <;> norm_num at this ⊢ <;>
            exact this)]
      exact ⟨one_le_y_x.1 _ (f.up b).1, one_le_y_x.2 _ (f.up b').2⟩
  have q_bracket_bound := q.mul (γ.G_is_in_domain w_of_EE_identity) (stabilizer_char.2 fun a b i j => w_of_WEx_identity a b fun o => i (by rw [o, show s.H.wt b = 0 from j, map_zero]; rfl))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at q_bracket_bound
  choose t ht using q_bracket_bound.row
  obtain ⟨v', boolean_component_weight⟩ : ∃ v : Fin s.l → ℂˣ, ∀ j, v j * (w * k * E * P) (b j) (t (b j)) = 1 :=
    ⟨fun j => (Units.mk0 _ (ht (b j)))⁻¹, fun j => inv_mul_cancel₀ (ht (b j))⟩
  have t1 := differential_order.diagonal_in_full_torus (H := s.H) v'
  have a2 := γ.G_is_in_domain (torus_in_group_G (Λ := ⊤) t1)
  have iterate_f_bound : ∀ T, diagonal_torus_element_root_group_frobenius s.H v' ∈ peirce_condition s.H ℂ T := fun T => stabilizer_char.2 fun a b i j =>
    diagonal_apply_ne _ fun o => i (o ▸ j)
  refine ⟨_, mul_mem (torus_in_group_G t1) (mul_mem w_of_EE_identity matrix_right_inverse), ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ P]
  refine ⟨f1.mul a2 (by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a2.1), f1.rk]) fun a => ?_,
    q_bracket_bound.mul a2 (iterate_f_bound _), t ∘ b, fun j => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec _ (diagonal_torus_element_root_group_frobenius _ _)]
    exact ⟨iterate_f_bound _ _ (f1.up a).1, iterate_f_bound _ _ (f1.up a).2⟩
  · rw [diagonal_torus_element_root_group_frobenius, diagonal_mul, hb, differential_order.prod_pow_units_single]
    exact boolean_component_weight j
theorem tor {g g' : sq_matrix D.n ℂ} (a : lifting_condition_integrality_embedding_bounded D.L D.L g) (e : g * g' = 1) (f : ∀ x ∈ cons_bit 𝔱, g *ᵥ x = x) : ∃ u, g * P = P * diagonal_torus_element_root_group_frobenius H₀ u := by
  have h := bilinear_intertwine_iff_adjoint.1 ((d.homogenize_with_none.action_preserves_membership d.r).mul (a.mul d.homogenize_with_none))
  obtain ⟨y, m, -, r⟩ := at_4 d.σ
  obtain ⟨u, -, k⟩ := differential_order.mem_torus_iff_diagonal.1 ((H_satisfies_conditions d.σ).2.tor (A := ⊤) h (g' := P⁻¹ * (g' * P)) (by
    rw [mul_assoc, mul_assoc, ← mul_assoc P, d.r, one_mul, ← mul_assoc g, e, one_mul, d.p_lifts_to_ring]) (fun i j z => by_contra fun o => z
      (sub_eq_zero.2 (r _ _ ((inner_product_identity (d₀ := (property_z_monotone_in_R H₀ · y)) (d := (property_z_monotone_in_R H₀ · y))).1 (by
        rw [← ad_is_diagonal_on_kernel m, h, ← mulVec_mulVec, ← mulVec_mulVec, f _ ((d.eval_shift_hom y).2 m), d.tower_10_pow_100]) i j o).symm))) fun _ => trivial)
  exact ⟨u, by rw [← k, ← mul_assoc, d.r, one_mul]⟩
end main_structure_graded_algebra_evaluation_complex

end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
