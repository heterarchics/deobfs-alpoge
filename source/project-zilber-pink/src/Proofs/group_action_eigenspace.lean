import Proofs.gl_modular_reduction
import Proofs.lie_group_action_analytic
import Proofs.lie_algebra_embedding
import Proofs.scalar_mul_congruence
import Proofs.galois_analytic_approximation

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

theorem matrix_product_composition_filtered_ring_approximation (g h : algebraic_group_decomposition D.n) (y : vec_2 D.n ℝ) : integrality_conditions_main (g * h).1 y = integrality_conditions_main g.1 (integrality_conditions_main h.1 y) :=
  (congrArg (· *ᵥ y) (L.rat_det_mul g.1 h.1)).trans (mulVec_mulVec _ _ _).symm
theorem identity_matrix_action_padic_centralizer_bound (y : vec_2 D.n ℝ) : integrality_conditions_main (1 : algebraic_group_decomposition D.n).1 y = y := (congrArg (· *ᵥ y) L.coe_matrix_one).trans (one_mulVec y)
theorem inverse_matrix_apply_cancel (g : algebraic_group_decomposition D.n) (y : vec_2 D.n ℝ) : integrality_conditions_main g⁻¹.1 (integrality_conditions_main g.1 y) = y := by rw [← matrix_product_composition_filtered_ring_approximation, inv_mul_cancel, identity_matrix_action_padic_centralizer_bound]
theorem first_component_eq_real_map (γ : gl_int D.n) : map_to_real_x (parameterized_level_map γ).1 = gl_int_to_matrix_R ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem action_eq_scalar_map (γ : gl_int D.n) (y : vec_2 D.n ℝ) : integrality_conditions_main (parameterized_level_map γ).1 y = multiplicative_action_instance γ y := congrArg (· *ᵥ y) (first_component_eq_real_map γ)
theorem lift_map_ring_equiv_compat (h : D.Hom D g.1) : D.matroid_isomorphism D g.1 := ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _), rfl, h⟩
def group_action_analytic_chart_data (D : data_bundle_almost_complex_lattice_automorphic) : Subgroup (algebraic_group_decomposition D.n) where
  carrier := {g | D.Hom D g.1}
  one_mem' := ⟨fun x => by simp, fun y m => Set.mem_of_eq_of_mem (identity_matrix_action_padic_centralizer_bound y) m⟩
  mul_mem' a b := ⟨parabolic_automorphism_structure.mul a.1 b.1, fun y m => Set.mem_of_eq_of_mem (matrix_product_composition_filtered_ring_approximation _ _ y) (a.2 _ (b.2 y m))⟩
  inv_mem' {g} a := ⟨parabolic_automorphism_structure.action_preserves_membership a.1 g.mul_inv, fun y m => by
    obtain ⟨z, b, rfl⟩ := (L.equiv_implies_bijective_and_image_containment (lift_map_ring_equiv_compat a)).2 m
    exact Set.mem_of_eq_of_mem (inverse_matrix_apply_cancel g z) b⟩
theorem Q_leq_hom_subgroup : Q D ≤ group_action_analytic_chart_data D := inf_le_right.trans ((Subgroup.closure_le _).2 subset_rfl)
theorem set_antitone_in_M (h : M ∣ N) : D.tag_of N ≤ D.tag_of M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem group_action_preserves_subset (h : γ ∈ D.tag_of M) (m : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X := (((field_property_instance D M).1 γ).1 h).1.2.le ⟨y, m, rfl⟩

def symplectic_structure (δ : algebraic_group_decomposition D.n × algebraic_group_decomposition D.n) (y : vec_2 D.n ℝ) : Prop := integrality_conditions_main δ.1.1 y = y ∧ integrality_conditions_main δ.2.1 y = y
def evaluate_group_homomorphism_at_point (δ : algebraic_group_decomposition D.n × algebraic_group_decomposition D.n) : Fin 2 → sq_matrix D.n ℚ := ![δ.1.1, δ.2.1]
theorem symplectic_structure.matrix_conjugate (h : symplectic_structure δ y) (g : algebraic_group_decomposition D.n) : symplectic_structure (g * δ.1 * g⁻¹, g * δ.2 * g⁻¹) (integrality_conditions_main g.1 y) :=
  ⟨by rw [matrix_product_composition_filtered_ring_approximation, matrix_product_composition_filtered_ring_approximation, inverse_matrix_apply_cancel, h.1], by rw [matrix_product_composition_filtered_ring_approximation, matrix_product_composition_filtered_ring_approximation, inverse_matrix_apply_cancel, h.2]⟩
theorem fixed_points_iff_every_element_fixes {v : vec_2 D.n ℚ} : v ∈ fixed_point_subgroup (evaluate_group_homomorphism_at_point δ) ↔ ∀ j, evaluate_group_homomorphism_at_point δ j *ᵥ v = v := by
  simp only [fixed_point_subgroup, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem fixed_implies_action_trivial {α : sq_matrix D.n ℚ} (h : ∀ v ∈ U, α *ᵥ v = v) (m : y ∈ real_span_lie U) : integrality_conditions_main α y = y :=
  (L.real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x α).mulVecLin .id)).2 (fun v a => (L.coe_matrix_vecMul_commute _ v).trans (congrArg int_to_rat_coe (h v a))) m
theorem mem_fixed_set_iff : y ∈ real_span_lie (fixed_point_subgroup (evaluate_group_homomorphism_at_point δ)) ↔ symplectic_structure δ y :=
  ⟨fun h => ⟨fixed_implies_action_trivial (fun _ a => fixed_points_iff_every_element_fixes.1 a 0) h, fixed_implies_action_trivial (fun _ a => fixed_points_iff_every_element_fixes.1 a 1) h⟩, fun h => L.toR_mem_span_toR.2 fun φ => fixed_points_iff_every_element_fixes.2
    (Fin.forall_fin_two.2 ⟨(L.qlinear_map_matrix_vecMul_commute φ _ y).symm.trans (congrArg (φ ∘ ·) h.1), (L.qlinear_map_matrix_vecMul_commute φ _ y).symm.trans (congrArg (φ ∘ ·) h.2)⟩)⟩
theorem mem_fixed_set_char (h : symplectic_structure δ x) : y ∈ D.shifted_set (fixed_point_subgroup (evaluate_group_homomorphism_at_point δ)) x ↔ y ∈ D.X ∧ symplectic_structure δ y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (mem_fixed_set_iff.2 h)).trans mem_fixed_set_iff
theorem top_contains_X (h : x ∈ D.X) : D.compatible_tau_lie ⊤ x := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
theorem top_meet_pp_eq_pp : real_span_lie ⊤ ⊓ D.pp x = D.pp x := inf_eq_right.2 fun _ _ => L.mem_real_span_top
theorem compact_preimage_extraction (s : irreducibility_and_nonzero D) (h : a ∈ group_action_analytic_chart_data D) (a1 : a ≠ 1) (n : D.compatible_tau_lie U x) (f : ∀ v ∈ U, a.1 *ᵥ v = v) : D.product_height U x < good_dim D.L D.y₀ := by
  by_contra c
  have t := top_contains_X n.1
  have t0 := top_contains_X (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (D := D))
  have de : D.product_height ⊤ D.y₀ = good_dim D.L D.y₀ := by rw [data_bundle_almost_complex_lattice_automorphic.product_height, top_meet_pp_eq_pp]; rfl
  have b := L.maximizer_dominates t0 n.1
  have e : real_span_lie U ⊓ D.pp x = D.pp x := Submodule.eq_of_le_of_finrank_le inf_le_right (by
    have := L.finrank_meet_eq_double_dim t
    rw [top_meet_pp_eq_pp] at this
    rw [this, L.finrank_meet_eq_double_dim n]; omega)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = ad D.L ℝ x := ⟨_, rfl⟩
  have strip_domain_existence : J ^ 3 = -J := left_kernel_of_one_minus_eps ▸ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 n.1).1
  have capped_dyadic_ratio : map_to_real_x a.1 * J = J := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec]
    exact fixed_implies_action_trivial f (inf_eq_right.1 e ⟨_, by rw [left_kernel_of_one_minus_eps]; rfl⟩)
  have dec : ∀ z, ∃ k p, z = k + J *ᵥ p ∧ ad D.L ℝ k * J = J * ad D.L ℝ k := fun z => ⟨z + J *ᵥ J *ᵥ z, -(J *ᵥ z),
    by rw [mulVec_neg, add_neg_cancel_right], (sub_eq_zero.1 (by
      rw [left_kernel_of_one_minus_eps, ← L.ad_antisymmetry_lie_algebra_adjoint_properties, ← left_kernel_of_one_minus_eps, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← pow_three', strip_domain_existence, neg_mulVec, add_neg_cancel, L.ad_zero_simultaneous_diagonalization_lie])).symm⟩
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℝ (vec_2 D.n ℝ), ∀ c, c ∈ C ↔ ad D.L ℝ c * J = 0 :=
    ⟨LinearMap.ker (LinearMap.mulRight ℝ J ∘ₗ L.ad_linear_map_simultaneous_diagonalization_lie D.L ℝ), fun _ => Iff.rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : nat_le_mul_class D.n, ∀ c, c ∈ I ↔ int_to_rat_coe c ∈ C :=
    ⟨(C.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  rcases s.2 I (fun z c m => by
    obtain ⟨k, p, e1, e2⟩ := dec (int_to_rat_coe z)
    rw [hI, hC] at m ⊢
    rw [← L.ad_real_mulVec_coe, e1, L.ad_additive_adjoint_structure_constants, add_mulVec, L.ad_antisymmetric_simultaneous_diagonalization_lie (J *ᵥ p), mulVec_mulVec, m, zero_mulVec, neg_zero, add_zero, L.ad_antisymmetry_lie_algebra_adjoint_properties, sub_mul,
      mul_assoc, mul_assoc, e2, ← mul_assoc (ad D.L ℝ (int_to_rat_coe c)), m, mul_zero, zero_mul, sub_zero]) with rfl | rfl
  · refine a1 (Units.ext (ext_of_mulVec_single fun i => (sub_eq_zero.1 ((hI _).2 ((hC _).2 ?_))).trans (one_mulVec _).symm))
    obtain ⟨k, p, e1, e2⟩ := dec (int_to_rat_coe (Pi.single i 1))
    rw [show ∀ u v : vec_2 D.n ℚ, int_to_rat_coe (u - v) = int_to_rat_coe u - int_to_rat_coe v from fun _ _ => funext fun _ => Rat.cast_sub _ _, ← L.coe_matrix_vecMul_commute, e1, mulVec_add,
      mulVec_mulVec, capped_dyadic_ratio, add_sub_add_right_eq_sub, L.ad_subtractive_simultaneous_diagonalization_lie, sub_mul, e2, sub_eq_zero, ← capped_dyadic_ratio, ← mul_assoc, ← L.hom_equivariance_of_ad h, mul_assoc, e2,
      mul_assoc]
  · have delta_eq_difference := (hC x).1 (L.real_span_le_iff.2 (fun c m => (hI c).1 m) L.mem_real_span_top)
    rw [← left_kernel_of_one_minus_eps] at delta_eq_difference
    rw [pow_three, delta_eq_difference, mul_zero, zero_eq_neg, left_kernel_of_one_minus_eps] at strip_domain_existence
    have b' := L.maximizer_dominates t t0.1
    have z := L.finrank_meet_eq_double_dim t0
    rw [data_bundle_almost_complex_lattice_automorphic.product_height.eq_1 D ⊤ x, top_meet_pp_eq_pp, data_bundle_almost_complex_lattice_automorphic.pp, strip_domain_existence, mulVecLin_zero, LinearMap.range_zero, finrank_bot] at b'
    rw [top_meet_pp_eq_pp, Nat.le_zero.1 b', mul_zero, Submodule.finrank_eq_zero, data_bundle_almost_complex_lattice_automorphic.pp, LinearMap.range_eq_bot] at z
    exact s.1 (L.ad_trivial_kernel D.mem (ext_of_mulVec_single fun i => by rw [zero_mulVec]; exact LinearMap.congr_fun z _))

theorem empty_set_zero_dim : covering_by_dependence D Γ ∅ 0 := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, le_rfl, fun i => i.elim0, fun _ m => m.elim⟩
theorem dim_monotone_subset (h : covering_by_dependence D Γ Ξ d) (s : h_dense_subspace ⊆ Ξ) (l : d ≤ d') : covering_by_dependence D Γ h_dense_subspace d' :=
  let ⟨m, U, x, e, a, b, c⟩ := h; ⟨m, U, x, e, a.trans l, b, fun y n => c y (s n)⟩
theorem dim_of_span_image (h : torus_chart_compatibility D Γ U x d) : covering_by_dependence D Γ (jet_universe_contains_special_set Γ (D.shifted_set U x)) d :=
  ⟨1, fun _ => U, fun _ => x, fun _ => d, by simp, fun _ => h, fun _ m => ⟨0, m⟩⟩
theorem dim_union_additive (h : covering_by_dependence D Γ Ξ d) (h' : covering_by_dependence D Γ h_dense_subspace d') : covering_by_dependence D Γ (Ξ ∪ h_dense_subspace) (d + d') := by
  obtain ⟨m, U, x, e, a, b, c⟩ := h
  obtain ⟨m', U', x', e', a', b', c'⟩ := h'
  refine ⟨m + m', Fin.append U U', Fin.append x x', Fin.append e e', ?_, Fin.addCases (fun i => ?_) fun i => ?_, fun y n => n.elim
    (fun n => (c y n).elim fun i k => ⟨i.castAdd m', ?_⟩) fun n => (c' y n).elim fun i k => ⟨i.natAdd m, ?_⟩⟩ <;>
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  all_goals first | exact k | exact add_le_add a a' | apply b | apply b'
theorem dim_finite_union_bound {ι : Type} (s : Finset ι) {F : ι → Set (vec_2 D.n ℝ)} (h : ∀ i ∈ s, covering_by_dependence D Γ (F i) d) :
    covering_by_dependence D Γ {y | ∃ i ∈ s, y ∈ F i} (s.card * d) := by
  induction s using Finset.cons_induction with
  | empty => exact dim_monotone_subset empty_set_zero_dim (by simp) (Nat.zero_le _)
  | cons i s n k =>
    refine dim_monotone_subset (dim_union_additive (k fun j m => h j (Finset.mem_cons_of_mem m)) (h i (Finset.mem_cons_self _ _))) (fun y ⟨j, m, b⟩ => ?_)
      (by rw [Finset.card_cons, add_one_mul])
    exact (Finset.mem_cons.1 m).elim (fun e => .inr (e ▸ b)) fun m => .inl ⟨j, m, b⟩

variable (D) in
def good_tuple_structure_polynomial_representation_and_determinant_solvers (W : Set (vec_2 D.n ℝ)) : Subgroup (gl_int D.n) where
  carrier := {γ | γ ∈ D.tag_of 3 ∧ multiplicative_action_instance γ '' W = W}
  one_mem' := ⟨one_mem _, L.gl_rep_one W⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [L.action_composition_group_action_height_bounds_2, b.2, a.2]⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, (congrArg _ a.2.symm).trans (by rw [← L.action_composition_group_action_height_bounds_2, inv_mul_cancel, L.gl_rep_one])⟩

variable (cn : image_density_property)
include cn
theorem lift_to_set_member (h : g ∈ group_action_analytic_chart_data D) {S : sq_matrix D.n ℤ} (e : g.1 = map_int_to_rat (1 + 3 • S)) : g ∈ (D.tag_of 3).map parameterized_level_map := by
  have k := congrArg det (parabolic_automorphism_structure.transpose_relation h.1 g.mul_inv)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (L.M_nonsingular D.mem), e, map_int_to_rat, ← Int.cast_det, ← Int.cast_mul] at k
  have k' := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, e'⟩ := (isUnit_iff_isUnit_det _).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  obtain rfl : parameterized_level_map γ = g := Units.ext (by rw [e, ← e']; rfl)
  exact ⟨γ, Subgroup.subset_closure ⟨galois_descent_framework.K.unit_norm_lift cn (first_component_eq_real_map γ ▸ galois_descent_framework.K.rational_matrix_to_real_group (lift_map_ring_equiv_compat h)),
    fun i j => ⟨S i j, by rw [e', add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩⟩, rfl⟩
theorem few_optimal_unfold (m : x ∈ D.X) (triangular_action_conditions : 0 < N) : ∃ t : Finset (algebraic_group_decomposition D.n), t.card ≤ (3 * N ^ 2) ^ (D.n * D.n) ∧
    ∀ a ∈ group_action_analytic_chart_data D, is_clearable_by_scaling N a.1 → integrality_conditions_main a.1 x = x → a ∈ t := by
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  choose! A B hA hB using fun (a : algebraic_group_decomposition D.n) (h : is_clearable_by_scaling N a.1) => h.2.2
  have inj : Set.InjOn (fun a i j => (A a i j : ZMod (3 * N ^ 2))) {a ∈ group_action_analytic_chart_data D | is_clearable_by_scaling N a.1 ∧ integrality_conditions_main a.1 x = x} := fun a u b v e => by
    choose S hS using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    have height_bound_implications : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
    have e1 : b.1 = a.1 + (3 * N : ℚ) • map_int_to_rat (of S) := smul_right_injective _ height_bound_implications (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hS i j)
      simp only [smul_add, ← hA a u.2.1, ← hA b v.2.1]
      simp only [map_int_to_rat, Matrix.add_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast at this
      linear_combination this)
    obtain ⟨γ, l, e2⟩ := lift_to_set_member cn (mul_mem (inv_mem u.1) v.1) (S := B a * of S) (by
      change _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_add, map_one, map_nsmul, map_mul, Units.val_mul, e1, mul_add, Units.inv_mul]
      change _ = 1 + 3 • (map_int_to_rat _ * map_int_to_rat _)
      rw [hB a u.2.1, coe_units_inv, mul_smul_comm, smul_mul_assoc, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat])
    have := congrArg Subtype.val (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r field_property_instance dvd_rfl m ⟨γ, l⟩ (by
      rw [← action_eq_scalar_map, e2, matrix_product_composition_filtered_ring_approximation, v.2.2]
      exact (congrArg _ u.2.2.symm).trans (inverse_matrix_apply_cancel a x)))
    exact inv_mul_eq_one.1 (e2.symm.trans ((congrArg parameterized_level_map this).trans (map_one _)))
  have fin := Set.Finite.of_injOn (Set.mapsTo_univ _ _) inj Set.finite_univ
  refine ⟨fin.toFinset, (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fin.coe_toFinset.symm ▸ inj)).trans_eq ?_, fun a u v w => fin.mem_toFinset.2 ⟨u, v, w⟩⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

variable (up : vanishing_order_growth) (theta_specialization : modular_forms_axiom) {w r Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (E : embedding_data_automorphic_transfer_framework D 3 w z Δ) (lv : filtration_pair D Γ M)
include up theta_specialization E lv
section
variable (n : D.compatible_tau_lie U x) (pr : D.product_height U x < good_dim D.L D.y₀) (dg : schmidt_subspace_conditions D (D.tag_of 3) U x d)
include n pr dg
theorem dim_conjugated_image_bound (h : g ∈ group_action_analytic_chart_data D) (s : Finset (gl_int D.n)) (c : ∀ γ ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers D (D.shifted_set U x), ∃ a ∈ s, a ∈ D.tag_of 3 ∧ g * parameterized_level_map (γ * a⁻¹) * g⁻¹ ∈ Γ.map parameterized_level_map) :
    covering_by_dependence D Γ (jet_universe_contains_special_set Γ (integrality_conditions_main g.1 '' D.shifted_set U x)) (s.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  obtain ⟨Γ', h'⟩ : ∃ Γ' : Subgroup (gl_int D.n), ∀ γ, γ ∈ Γ' ↔ γ ∈ D.tag_of 3 ∧ g * parameterized_level_map γ * g⁻¹ ∈ Γ.map parameterized_level_map :=
    ⟨D.tag_of 3 ⊓ ((Γ.map parameterized_level_map).comap (MulAut.conj g).toMonoidHom).comap parameterized_level_map, fun _ => Iff.rfl⟩
  obtain ⟨q, q0, hq⟩ := galois_descent_framework.K.conj cn field_property_instance (lift_map_ring_equiv_compat h)
  have l' : filtration_pair D Γ' (M * q) := ⟨Nat.mul_pos lv.1 q0, lv.2.1.mul_right q, fun β b => (h' β).2 ⟨set_antitone_in_M (lv.2.1.mul_right q) b, by
    obtain ⟨β', b', e⟩ := hq M β b
    rw [← first_component_eq_real_map, ← first_component_eq_real_map, ← L.rat_det_mul, ← L.rat_det_mul] at e
    exact ⟨β', lv.2.2.1 b', eq_mul_inv_of_mul_eq (Units.ext (Matrix.map_injective Rat.cast_injective e))⟩⟩, fun β b => ((h' β).1 b).1⟩
  have u := up D w r z Δ Γ' _ U x d s E l' n dg fun γ a b =>
    (c γ ⟨a, b⟩).imp fun t k => ⟨k.1, (h' _).2 ⟨mul_mem a (inv_mem k.2.1), k.2.2⟩⟩
  obtain ⟨n', e1, e2, -⟩ := L.f_property D D _ U x (lift_map_ring_equiv_compat h) n
  rw [show integrality_conditions_main g.1 '' D.shifted_set U x = _ from e1, mul_left_comm, ← mul_assoc]
  refine dim_of_span_image ⟨n', e2 ▸ pr, show cyclic_vector_property_cartan_subalgebra_spectral (F_S_inverse D Γ) (D.shifted_set _ _) (D.product_height _ _) _ from ?_⟩
  rw [e2, ← e1]
  intro k f hf
  obtain ⟨t, t0, e⟩ := u k _ fun i => (theta_specialization D).2.2 _ Γ Γ' k _ (lift_map_ring_equiv_compat h) (lv.2.2.2.trans (set_antitone_in_M (one_dvd 3)))
    (l'.2.2.2.trans (set_antitone_in_M (one_dvd 3))) (fun γ b => ((h' γ).1 b).2.imp fun γ' k => ⟨k.1, congrArg Units.val (mul_eq_of_eq_mul_inv k.2)⟩) (hf i)
  refine ⟨t, t0, Set.forall_mem_image.2 fun y m => ?_⟩
  have := e y m
  simp only [← mul_div_assoc, ← Finset.sum_div] at this
  refine (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ ?_)
  rw [show matrix_determinant_diophantine_approximation.map_ofReal_formula g.1 = (map_to_real_x g.1).map Complex.ofReal from Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm]
  exact (galois_descent_framework.K.cocycle_property cn (galois_descent_framework.K.rational_matrix_to_real_group (lift_map_ring_equiv_compat h)) m.1).1
theorem recursive_finset (Ω : Finset (algebraic_group_decomposition D.n ⧸ Γ.map parameterized_level_map)) : ∀ 𝒜 : Set (algebraic_group_decomposition D.n), (∀ g ∈ 𝒜, g ∈ group_action_analytic_chart_data D ∧ ∀ γ ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers D (D.shifted_set U x), ↑(parameterized_level_map γ * g) ∈ Ω) →
    covering_by_dependence D Γ {y | ∃ g ∈ 𝒜, y ∈ integrality_conditions_main g⁻¹.1 '' D.shifted_set U x} (Ω.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  classical
  refine Ω.strongInductionOn fun Ω ih 𝒜 h => ?_
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨g, m⟩
  · exact dim_monotone_subset empty_set_zero_dim (by simp) (Nat.zero_le _)
  obtain ⟨P, hP⟩ : ∃ P : algebraic_group_decomposition D.n ⧸ Γ.map parameterized_level_map → Prop, ∀ o, P o ↔ ∃ γ ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers D (D.shifted_set U x), ↑(parameterized_level_map γ * g) = o := ⟨_, fun _ => Iff.rfl⟩
  choose! c c1 c2 using fun o => (hP o).1
  have a := dim_conjugated_image_bound cn up theta_specialization E lv n pr dg (inv_mem (h g m).1) ((Ω.filter P).image fun o => (c o)⁻¹) fun γ b => by
    have p := (hP _).2 ⟨_, inv_mem b, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(h g m).2 _ (inv_mem b), p⟩), inv_mem (c1 _ p).1, ?_⟩
    simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p).symm
  have b := ih (Ω.filter (¬ P ·)) (Finset.filter_ssubset.2 ⟨_, (h g m).2 1 (one_mem _), not_not.2 ((hP _).2 ⟨1, one_mem _, rfl⟩)⟩)
    {a ∈ 𝒜 | ¬ P a} fun a u => ⟨(h a u.1).1, fun γ v => Finset.mem_filter.2 ⟨(h a u.1).2 γ v, fun p => u.2 ((hP _).2
      ⟨_, mul_mem (inv_mem v) (c1 _ p), QuotientGroup.eq.2 (by
        simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p))⟩)⟩⟩
  refine dim_monotone_subset (dim_union_additive a b) (fun y ⟨a, u, v⟩ => (em (P a)).imp (fun p => ?_) fun p => ⟨a, ⟨u, p⟩, v⟩) ?_
  · obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := QuotientGroup.eq.1 (c2 _ p).symm
    rw [← (c1 _ p).2] at v
    obtain ⟨_, ⟨y, v, rfl⟩, rfl⟩ := v
    exact ⟨β, bound_iterated, _, ⟨y, v, rfl⟩, by rw [← action_eq_scalar_map, ← action_eq_scalar_map, ← matrix_product_composition_filtered_ring_approximation, ← matrix_product_composition_filtered_ring_approximation, k_leq_R_bound, mul_assoc, mul_inv_cancel_right]⟩
  · rw [← add_mul, ← Finset.card_filter_add_card_filter_not (s := Ω) P]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right Finset.card_image_le _)
end
omit E lv

theorem trivial_property_holds_group_action_eigenspace (fx : T_property_with_injective_weight_bound) : orbit_covering_bound := by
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
