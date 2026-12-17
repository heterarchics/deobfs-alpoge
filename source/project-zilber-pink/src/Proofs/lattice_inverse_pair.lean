import Proofs.matrix_determinant_properties
import Proofs.polynomial_matrix_determinant
import Proofs.int_rat_matrix_embedding
import Proofs.scalar_mul_congruence

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.G
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open scoped Classical
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound map_int_to_rat)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {y : vec_2 D.n ℝ} {M N : ℕ}

structure good_element_structure_graded_factorization_step : Prop where
  (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (product_height : group_action_analytic_solution.m_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds)
  (fderiv_re_eq_mul_re : ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X, multiplicative_action_instance γ y = y → γ = 1) (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (wz : transfer_structure_congruence.nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : transfer_structure_congruence.determinant_cross_symmetry)
  (sl : algebra_closure_property) (du : F.bounded_linear_independence_cardinality_center_axioms_and_special_points) (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) (pc : transfer_structure_congruence.expressible_by_small_circuit) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility)
def matrix_inverse_pair (D D' : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (β : Matrix (Fin D.n) (Fin D'.n) ℚ) : Prop :=
  D.Hom D' α ∧ D'.Hom D β ∧ β * α = 1 ∧ α * β = 1
theorem matrix_inverse_pair.symm (h : matrix_inverse_pair D D' α β) : matrix_inverse_pair D' D β α := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem matrix_inverse_pair.lift_map_ring_equiv_compat (h : matrix_inverse_pair D D' α β) : D.matroid_isomorphism D' α := by
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [h.2.2.1, rank_one, Fintype.card_fin] at e
  rw [h.2.2.2, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.1⟩
theorem matrix_inverse_pair.mul_preservation (h : matrix_inverse_pair D D' α β) : ∃ d, multiplier_structure D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := transfer_structure_congruence.exists_common_denominator_for_two_matrices α βᵀ
  ⟨d, p, h.1, β, h.2.1, h.2.2.1, h.2.2.2, fun i j => ⟨by rw [show d * α i j = A i j from (congrFun₂ e i j).symm, Rat.den_intCast],
    by rw [show d * β j i = B i j from (congrFun₂ e' i j).symm, Rat.den_intCast]⟩⟩
theorem matrix_inverse_pair.make_tuple (h : matrix_inverse_pair D D' α β) (y) : transpose_2 β (transpose_2 α y) = y := by rw [← hom_composition_action, h.2.2.1, hom_identity_action]
theorem hom_compose {E : data_bundle_almost_complex_lattice_automorphic} {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.height_mul_le_add_height_log_max_one_inequalities h.1 h'.1, fun y m => (hom_composition_action (y := y) β).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem hom_preserves_lattice_property (Y : good_element_structure_graded_factorization_step) (h : D.matroid_isomorphism D' α) (c : D.matrix_entrywise_bounded_analytic y) : D'.matrix_entrywise_bounded_analytic (transpose_2 α y) := by
  obtain ⟨-, -, a, b, -⟩ := Y.action_preserves_subspace_and_rank D D' α _ y h (L.strong_implies_weak_condition (Y.le_H_plus_one_times_pi D ⊤ y ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩).2.2.2.2.1)
  exact ((Y.field_special_element_in_closure D').2.1 _ (h.2.2.2 y c.1)).2 ((congrArg (D'.product_height · _) b).trans (a.trans (((Y.field_special_element_in_closure D).2.1 y c.1).1 c)))
variable (D) in
def exists_renaming_subgroup : Subgroup (sq_matrix D.n ℚ)ˣ := ⟨⟨⟨{u | D.Hom D u.1 ∧ D.Hom D u.2}, fun a b => ⟨hom_compose b.1 a.1, hom_compose a.2 b.2⟩⟩, hom_one_x, hom_one_x⟩,
  And.symm⟩
theorem automorphism_is_inverse_pair (g : exists_renaming_subgroup D) : matrix_inverse_pair D D g.1.1 g⁻¹.1.1 := ⟨g.2.1, g.2.2, g.1.4, g.1.3⟩
instance : MulAction (exists_renaming_subgroup D) D.X where
  smul g y := ⟨transpose_2 g.1.1 y.1, g.2.1.2 _ y.2⟩
  one_smul _ := Subtype.ext hom_identity_action
  mul_smul _ _ _ := Subtype.ext (hom_composition_action _)
theorem mul_integral_extension_automorphism_2 {n : ℕ} (γ δ : gl_int n) : map_int_to_rat (γ * δ).1 = map_int_to_rat γ.1 * map_int_to_rat δ.1 := L.gl_int_to_matrix_R_mul γ δ
theorem group_element_gives_hom {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : D.matroid_isomorphism D (map_int_to_rat γ.1) := (L.field_property_instance D M).2 γ (((L.field_property_instance D M).1 γ).1 h).1
theorem matrix_conjugate (h : α * β = 1) (γ δ : gl_int D'.n) : β * (map_int_to_rat γ.1 * α) * (β * (map_int_to_rat δ.1 * α)) = β * (map_int_to_rat (γ * δ).1 * α) := by
  rw [mul_integral_extension_automorphism_2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc α, h, Matrix.one_mul]
theorem conjugation_of_identity (h : β * α = 1) : β * (map_int_to_rat (1 : gl_int D'.n).1 * α) = 1 := by rw [show map_int_to_rat (1 : gl_int D'.n).1 = 1 from L.gl_int_to_matrix_R_one, Matrix.one_mul, h]
def matrix_inverse_pair.lam (h : matrix_inverse_pair D D' α β) : D'.tag_of 1 →* exists_renaming_subgroup D := .mk' (fun γ => ⟨⟨β * (map_int_to_rat γ.1.1 * α), β * (map_int_to_rat γ.1⁻¹.1 * α), by
  rw [matrix_conjugate h.2.2.2, mul_inv_cancel, conjugation_of_identity h.2.2.1], by rw [matrix_conjugate h.2.2.2, inv_mul_cancel, conjugation_of_identity h.2.2.1]⟩, hom_compose (hom_compose h.1 (group_element_gives_hom γ.2).2.2)
    h.2.1, hom_compose (hom_compose h.1 (group_element_gives_hom γ⁻¹.2).2.2) h.2.1⟩) fun _ _ => Subtype.ext (Units.ext (matrix_conjugate h.2.2.2 _ _).symm)
theorem matrix_inverse_pair.conjugation_hom_eq_iff (h : matrix_inverse_pair D D' α β) {γ g} : h.lam γ = g ↔ α * g.1.1 = map_int_to_rat γ.1.1 * α :=
  ⟨fun e => e ▸ (Matrix.mul_assoc _ _ _).symm.trans (by rw [h.2.2.2, Matrix.one_mul]), fun e => Subtype.ext (Units.ext
    ((congrArg (β * ·) e.symm).trans (by rw [← Matrix.mul_assoc, h.2.2.1, Matrix.one_mul])))⟩
theorem matrix_inverse_pair.conjugation_action_compat (h : matrix_inverse_pair D D' α β) (γ) (y : D.X) : transpose_2 α (h.lam γ • y).1 = multiplicative_action_instance γ.1 (transpose_2 α y.1) :=
  (hom_composition_action α).symm.trans ((congrArg (transpose_2 · y.1) (h.conjugation_hom_eq_iff.1 rfl)).trans ((hom_composition_action _).trans (congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ.1) _)))
def matrix_inverse_pair.OpSubgroupStructure (h : matrix_inverse_pair D D' α β) (N : ℕ) : Subgroup (exists_renaming_subgroup D) := ((D'.tag_of N).subgroupOf (D'.tag_of 1)).map h.lam
theorem matrix_inverse_pair.lift_zero_mem (h : matrix_inverse_pair D D' α β) {g} : g ∈ h.OpSubgroupStructure N ↔ ∃ γ ∈ D'.tag_of N, α * g.1.1 = map_int_to_rat γ.1 * α :=
  ⟨fun ⟨γ, a, b⟩ => ⟨γ, a, h.conjugation_hom_eq_iff.1 b⟩, fun ⟨γ, a, b⟩ => ⟨⟨γ, transfer_structure_congruence.set_antitone_in_M (one_dvd N) a⟩, a, h.conjugation_hom_eq_iff.2 b⟩⟩
theorem matrix_inverse_pair.le (h : matrix_inverse_pair D D' α β) (d : M ∣ N) : h.OpSubgroupStructure N ≤ h.OpSubgroupStructure M := Subgroup.map_mono (Subgroup.comap_mono (transfer_structure_congruence.set_antitone_in_M d))
theorem conjugation_refl : matrix_inverse_pair D D 1 1 := automorphism_is_inverse_pair 1
theorem matrix_inverse_pair.co_y_x_fixed_by_l_and_pm {E : data_bundle_almost_complex_lattice_automorphic} {α' β'} (h : matrix_inverse_pair D D' α β) (h' : matrix_inverse_pair D E α' β') (p : 0 < M) : ∃ N, 0 < N ∧ h.OpSubgroupStructure N ≤ h'.OpSubgroupStructure M := by
  obtain ⟨N, q, -, k⟩ := (transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.special_perm_commutes_with_product D' E (α' * β) (matrix_inverse_pair.lift_map_ring_equiv_compat (β := α * β') ⟨hom_compose h.2.1 h'.1, hom_compose h'.2.1 h.1, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', h'.2.2.1, Matrix.one_mul, h.2.2.2], by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, h.2.2.1, Matrix.one_mul, h'.2.2.2]⟩)).2 M p
  refine ⟨N, q, ?_⟩
  rintro _ ⟨γ, a, rfl⟩
  refine h'.lift_zero_mem.2 ((k γ a).imp fun δ b => ⟨b.1, ?_⟩)
  have := congrArg (· * α) b.2
  simp only [Matrix.mul_assoc, h.2.2.1, Matrix.mul_one] at this
  exact this.symm

def block_embed (f : D.X → ℂ) (y : vec_2 D.n ℝ) : ℂ := if h : y ∈ D.X then f ⟨y, h⟩ else 0
theorem extend_by_zero_on_subtype (f : D.X → ℂ) (h : y ∈ D.X) : block_embed f y = f ⟨y, h⟩ := dif_pos h
variable (D) in
def theta_submodule : Subalgebra ℂ (D.X → ℂ) := (symplectic_family_condition D).map (Pi.algHom _ _ fun y : D.X => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1)
def mk {f : vec_2 D.n ℝ → ℂ} (h : f ∈ D.tempered_analytic_functions) : theta_submodule D := ⟨fun y => f y, f, h, rfl⟩
theorem action_membership (F : theta_submodule D) : block_embed F.1 ∈ D.tempered_analytic_functions := F.2.elim fun _ h => membership_preserved_on_X h.1 fun _ m => (extend_by_zero_on_subtype _ m).trans (congrFun h.2 _).symm
def ev (y : D.X) : theta_submodule D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (theta_submodule D).val
variable (c : chart_data_structure D) (Y : good_element_structure_graded_factorization_step)
theorem subalgebra_elem_differentiable (F : theta_submodule D) (y : D.X) : DifferentiableAt ℂ (fun v => block_embed F.1 (c.pt v)) (c.cd y) :=
  ((analytic_on_chart_iff c).1 (action_membership F).1).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ y.2).1)
theorem fderiv_congr_on_subtype {f g : vec_2 D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) (y : D.X) :
    fderiv ℂ (fun v => f (c.pt v)) (c.cd y) = fderiv ℂ (fun v => g (c.pt v)) (c.cd y) :=
  EventuallyEq.fderiv_eq ((c.op.1.eventually_mem (c.bij.2 _ y.2).1).mono fun v m => e _ (c.bij.1 v m).1)
theorem factorization_exponent_stability_result {P : Polynomial ℂ} (m : P.Monic) {a b : ℂ} (h : (P.scaleRoots b).eval a = 0) :
    ‖a‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ + 1) * ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | n
  · rw [Polynomial.scaleRoots_zero, m.leadingCoeff, one_smul, Polynomial.eval_pow, Polynomial.eval_X] at h
    simp [eq_zero_of_pow_eq_zero h]
  obtain ⟨r, rfl⟩ := mul_left_surjective₀ n a
  have := Polynomial.IsRoot.norm_lt_cauchyBound m.ne_zero ((mul_eq_zero_iff_left (pow_ne_zero _ n)).1
    ((P.scaleRoots_eval_mul r b).symm.trans h))
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa using NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i k => Finset.single_le_sum
    (f := fun i => ‖P.coeff i‖₊) (fun _ _ => zero_le) k) le_rfl))
include Y
theorem affine_set : IsDomain (theta_submodule D) :=
  have : Nontrivial (theta_submodule D) := (ev ⟨_, zero_mem_V⟩).toRingHom.domain_nontrivial
  have : NoZeroDivisors (theta_submodule D) := ⟨fun {F G} e => (transcendence_flatness_framework.P.divisor_x_is_variable Y.le_H_plus_one_times_pi _ (action_membership F) _ (action_membership G) fun x m => by
    rw [extend_by_zero_on_subtype _ m, extend_by_zero_on_subtype _ m]; exact congrFun (congrArg Subtype.val e) _).imp (fun z => Subtype.ext (funext fun y =>
      (extend_by_zero_on_subtype _ y.2).symm.trans (z _ y.2))) fun z => Subtype.ext (funext fun y => (extend_by_zero_on_subtype _ y.2).symm.trans (z _ y.2))⟩
  NoZeroDivisors.to_isDomain _
include c in
theorem p_adic_norm_formula (reflection_fixes_v : analytic_division_lemma) : IsIntegrallyClosed (theta_submodule D) := by
  have := affine_set Y (D := D)
  refine (isIntegrallyClosed_iff (FractionRing (theta_submodule D))).2 fun {x} ⟨P, m, e⟩ => ?_
  obtain ⟨a, b, n, rfl⟩ := IsFractionRing.div_surjective (A := theta_submodule D) x
  have e := Polynomial.scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero (IsFractionRing.injective _ _) e n
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, IsFractionRing.to_map_eq_zero_iff] at e
  have analytic := fun F : theta_submodule D => ((Y.product_height D c).choose_spec.2.2.2 _).1 (action_membership F).1
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ : ∃ K : vec_2 D.n ℝ → ℝ, (∀ v ∈ c.Ω, ContinuousAt (fun v => K (c.pt v)) v) ∧
      (∀ y ∈ D.X, ‖block_embed a.1 y‖ ≤ K y * ‖block_embed b.1 y‖) ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, K y ≤ C * (1 + ‖y‖) ^ k := by
    choose C k h using fun i => (action_membership (P.coeff i)).2
    refine ⟨fun y => ∑ i ∈ Finset.range P.natDegree, ‖block_embed (P.coeff i).1 y‖ + 1, fun v u => (tendsto_finsetSum _ fun i _ =>
      (analytic _ v u).continuousAt.norm).add_const 1, fun y u => ?_, ∑ i ∈ Finset.range P.natDegree, |C i| + 1,
        ∑ i ∈ Finset.range P.natDegree, k i, fun y u => ?_⟩
    · have := factorization_exponent_stability_result (m.map (ev ⟨y, u⟩).toRingHom) (a := (ev ⟨y, u⟩).toRingHom a) (b := (ev ⟨y, u⟩).toRingHom b) (by
        rw [← Polynomial.map_scaleRoots _ _ _ (by simp [m.leadingCoeff]), Polynomial.eval_map_apply, e, map_zero])
      simp only [m.natDegree_map, Polynomial.coeff_map] at this
      simp only [extend_by_zero_on_subtype _ u]
      exact this
    rw [add_mul, Finset.sum_mul, one_mul]
    exact add_le_add (Finset.sum_le_sum fun i l => (h i y u).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (lam_ge_1 y)
      (Finset.single_le_sum (fun _ _ => zero_le) l)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (lam_ge_1 y))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 (nonZeroDivisors.ne_zero n))
  rw [← extend_by_zero_on_subtype b.1 z.2, ← (c.bij.2 _ z.2).2.1] at hz
  obtain ⟨h, h1, h2⟩ := reflection_fixes_v _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected (analytic a) (analytic b) ⟨_, (c.bij.2 _ z.2).1, hz⟩ fun v u => ⟨K (c.pt v) + 1,
    (((matrix_right_inverse v u).eventually_lt_const (lt_add_one _)).and (c.op.1.eventually_mem u)).mono fun w l => (matrix_left_inverse _ (c.bij.1 w l.2).1).trans
      (mul_le_mul_of_nonneg_right l.1.le (norm_nonneg _))⟩
  have l : ∀ v ∈ c.Ω, ‖h v‖ ≤ K (c.pt v) := fun v u => le_of_tendsto_of_tendsto_of_frequently (h1 v u).continuousAt.norm (matrix_right_inverse v u)
    (((not_eventually.1 fun z' => hz ((analytic b).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected u z'
      (c.bij.2 _ z.2).1)).and_eventually (c.op.1.eventually_mem u)).mono fun w q => le_of_mul_le_mul_right (by
        rw [← norm_mul, mul_comm, ← h2 w q.2]; exact matrix_left_inverse _ (c.bij.1 w q.2).1) (norm_pos_iff.2 q.1))
  refine ⟨mk (f := fun y => h (c.cd y)) ⟨(analytic_on_chart_iff c).2 (h1.differentiableOn.congr fun v u => congrArg h (c.bij.1 v u).2), unit_shift_lemma.imp fun C =>
    .imp fun k q y u => ((l _ (c.bij.2 y u).1).trans_eq (congrArg K (c.bij.2 y u).2.1)).trans (q y u)⟩, eq_div_of_mul_eq
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors n) ((map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext (funext fun y => ?_))))⟩
  have := h2 _ (c.bij.2 _ y.2).1
  simp only [(c.bij.2 _ y.2).2.1, extend_by_zero_on_subtype _ y.2] at this
  exact (mul_comm _ _).trans this.symm
theorem fderiv_membership_in_module (F : theta_submodule D) (w) : (fun y => fderiv ℂ (fun v => block_embed F.1 (c.pt v)) (c.cd y) w) ∈ D.tempered_analytic_functions :=
  let ⟨_, h1, h2, _⟩ := Y.product_height D c
  (h1 _).1 (h2 (fun v => block_embed F.1 (c.pt v)) ((h1 _).2 (membership_preserved_on_X (action_membership F) fun y h => by rw [(c.bij.2 y h).2.1])) w)
def dvd_map (p : Fin c.N) : Derivation ℂ (theta_submodule D) (theta_submodule D) := .mk' ⟨⟨fun F => mk (fderiv_membership_in_module c Y F (Pi.single p 1)), fun F G => Subtype.ext
  (funext fun y => DFunLike.congr_fun ((fderiv_congr_on_subtype c (g := fun x => block_embed F.1 x + block_embed G.1 x) (fun x m => by simp only [extend_by_zero_on_subtype _ m]; rfl)
    y).trans (fderiv_fun_add (subalgebra_elem_differentiable c F y) (subalgebra_elem_differentiable c G y))) _)⟩, fun a F => Subtype.ext (funext fun y => DFunLike.congr_fun
      ((fderiv_congr_on_subtype c (g := fun x => a * block_embed F.1 x) (fun x m => by simp only [extend_by_zero_on_subtype _ m]; rfl) y).trans (fderiv_const_mul (subalgebra_elem_differentiable c F y) a)) _)⟩
  fun F G => Subtype.ext (funext fun y => (DFunLike.congr_fun ((fderiv_congr_on_subtype c (g := fun x => block_embed F.1 x * block_embed G.1 x) (fun x m => by
    simp only [extend_by_zero_on_subtype _ m]; rfl) y).trans (fderiv_fun_mul (subalgebra_elem_differentiable c F y) (subalgebra_elem_differentiable c G y))) _).trans (by
      rw [(c.bij.2 _ y.2).2.1, extend_by_zero_on_subtype _ y.2, extend_by_zero_on_subtype _ y.2]; rfl))
def polynomial_nat_bounded_by_power (g : exists_renaming_subgroup D) : theta_submodule D →ₐ[ℂ] theta_submodule D := (Pi.algHom _ _ fun y => ev (g • y)).codRestrict _ fun F =>
  ⟨_, pullback_preserves_function_class_galois_transfer_and_transition_matrices c c Y.hc Y.ce g.2.1 (action_membership F), funext fun y => extend_by_zero_on_subtype _ (g • y).2⟩
def ideal_map_preservation (g : exists_renaming_subgroup D) : Matrix (Fin c.N) (Fin c.N) (theta_submodule D) := of fun p q => mk (transition_matrix_entries_in_class c c Y.hc Y.ce Y.product_height g⁻¹.2.1 q p)
theorem determinant_eval_identity (g : exists_renaming_subgroup D) (y : D.X) : ev (g • y) (ideal_map_preservation c Y g).det = D.twisted_determinant (le_pow_base_bound g.1.1) y := by
  have := transition_matrix_chain_rule c c Y.hc Y.ce c g.2.1 g⁻¹.2.1 y.2
  rw [(automorphism_is_inverse_pair g).2.2.1, transition_matrix_self_is_identity c y.2] at this
  rw [eq_inv_of_mul_eq_one_left (determinant_times_scaling_equals_one c Y.hc Y.ce (automorphism_is_inverse_pair g).lift_map_ring_equiv_compat y.2), square_det_equals_det, AlgHom.map_det, ← det_transpose]
  exact eq_inv_of_mul_eq_one_left ((det_mul _ _).symm.trans ((congrArg det this.symm).trans det_one))
def exists_decomposition (reflection_fixes_v : analytic_division_lemma) : galois_representation_data where
  Y := D.X
  H := theta_submodule D
  dom := affine_set Y
  p_adic_norm_formula := p_adic_norm_formula c Y reflection_fixes_v
  ev := ev
  cm := {y | D.matrix_entrywise_bounded_analytic y.1}
  den F h := Subtype.ext (funext fun y => (extend_by_zero_on_subtype _ y.2).symm.trans (transcendence_flatness_framework.P.den c Y.le_H_plus_one_times_pi Y.field_special_element_in_closure (action_membership F) (one_mem _) zero_mem_V one_ne_zero
    (fun p q _ => (extend_by_zero_on_subtype _ q.1).trans (h ⟨p, q.1⟩ q)) _ y.2))
  n := c.N
  d := dvd_map c Y
  G := exists_renaming_subgroup D
  π := .mk' (fun g => .ofAlgHom (polynomial_nat_bounded_by_power c Y g⁻¹) (polynomial_nat_bounded_by_power c Y g) (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (smul_inv_smul g y)))
    (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (inv_smul_smul g y)))) fun g h => AlgEquiv.ext fun F =>
      Subtype.ext (funext fun y => congrArg F.1 ((congrArg (· • y) (_root_.mul_inv_rev g h)).trans (mul_smul _ _ y)))
  h_eval_equivariant g F y := congrArg F.1 (inv_smul_smul g y)
  galois_stability g _ := hom_preserves_lattice_property Y (automorphism_is_inverse_pair g).lift_map_ring_equiv_compat
  j g := (ideal_map_preservation c Y g).det
  ch g := ⟨_, rfl, fun F p => Subtype.ext (funext fun y => by
    refine (DFunLike.congr_fun ((fderiv_congr_on_subtype c (g := fun x => block_embed F.1 (transpose_2 g⁻¹.1.1 x)) (fun x m => (extend_by_zero_on_subtype _ m).trans
      (extend_by_zero_on_subtype _ (g⁻¹ • (⟨x, m⟩ : D.X)).2).symm) y).trans (error_bound_for_injective_evaluation c c Y.hc Y.ce g⁻¹.2.1 y.2 (subalgebra_elem_differentiable c F (g⁻¹ • y)))) _).trans
        (.trans ?_ (map_sum (ev y) _ _).symm)
    rw [ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul _ _ _)⟩
  Op := {A | ∃ M, 0 < M ∧ conjugation_refl.OpSubgroupStructure M ≤ A}
  up := fun A ⟨M, p, l⟩ => ⟨fun B k => ⟨M, p, l.trans k⟩, fun B ⟨N, q, k⟩ => ⟨M * N, mul_pos p q, le_inf ((conjugation_refl.le
    (dvd_mul_right M N)).trans l) ((conjugation_refl.le (dvd_mul_left N M)).trans k)⟩, fun g => (conjugation_refl.co_y_x_fixed_by_l_and_pm (automorphism_is_inverse_pair g).symm p).imp fun N k =>
      ⟨k.1, fun h m => Subgroup.mem_map_equiv.2 (l (conjugation_refl.lift_zero_mem.2 (((automorphism_is_inverse_pair g).symm.lift_zero_mem.1 (k.2 m)).imp fun γ e => ⟨e.1, (one_mul _).trans
        ((congrArg (· * g.1.1) e.2).trans ((mul_assoc _ _ _).trans (congrArg _ (automorphism_is_inverse_pair g).2.2.1)))⟩)))⟩⟩

end almost_complex_lattice_automorphic.galois_analytic_division_framework.G
