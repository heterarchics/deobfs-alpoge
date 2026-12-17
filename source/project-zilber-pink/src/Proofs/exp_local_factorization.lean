import Proofs.intertwining_eigenspace
import Proofs.exp_submodule_coordinates

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open Matrix almost_complex_lattice_automorphic.L Filter Topology
open NormedSpace (exp)
open W (height_growth_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
open N (is_good_transform)
open Z.ultraproduct_germs_and_hyperfilter (positive_component_mul)

lemma exp_local_factorization {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (l : 𝔸 →ₗ[ℝ] F)
    (q : 𝔸 →ₗ[ℝ] 𝔸 →ₗ[ℝ] F) (k : ∀ w, l w = 0 → w ∈ LinearMap.range a) {O : Set E} (hO : O ∈ 𝓝 0) :
    ∀ᶠ g in 𝓝 (1 : 𝔸), ∃ x ∈ O, ∃ w, g = exp (a x) * (1 + w) ∧ (l w = q w w → w = 0) := by
  obtain ⟨W, hW⟩ := (LinearMap.range a).exists_isCompl
  have := FiniteDimensional.complete ℝ (E × W)
  obtain ⟨K, -, hK⟩ := (l ∘ₗ W.subtype).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun w h =>
    Subtype.ext (Submodule.disjoint_def.1 hW.1 w (k w h) w.2))
  let Q := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ q)
  have d := (N.exp_derivative_projection.mem_open_map_mul (a ∘ₗ LinearMap.fst ℝ E W) LinearMap.id).fun_mul' ((W.subtypeL.comp
    (ContinuousLinearMap.snd ℝ E W)).hasStrictFDerivAt.const_add 1)
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun g => by
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.2.eq_top.ge (Submodule.mem_top (x := g)))
    exact ⟨(x, ⟨w, hw⟩), by simp [add_comm]⟩)
  simp only [map_zero, NormedSpace.exp_zero, LinearMap.id_apply, add_zero, mul_one] at e
  rw [← e, eventually_map]
  filter_upwards [continuousAt_fst.eventually hO, ((continuous_snd.norm.const_mul (K * ‖Q‖)).tendsto (0 : E × W)).eventually_lt_const
    (show _ < (1 : ℝ) by simp)] with p p1 p2
  refine ⟨p.1, p1, p.2, rfl, fun h => norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))⟩
  have b := (hK.le_mul_norm (map_zero _) p.2).trans (mul_le_mul_of_nonneg_left ((congrArg norm h).trans_le (Q.le_opNorm₂ p.2 p.2)) K.2)
  change ‖p.2.1‖ ≤ _ at b
  change _ * ‖p.2.1‖ < 1 at p2
  nlinarith [norm_nonneg p.2.1]
lemma B'_matvec_ker_trivial {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ContinuousAt exp (0 : 𝔸) ∧ ∃ s : 𝔸 → 𝔸, ∀ᶠ x in 𝓝 0, s (exp x) = x :=
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  ⟨h.continuousAt, _, h.eventually_left_inverse⟩
lemma sqrt_Q_unique {n : ℕ} {Q s s' : sq_matrix n ℝ} (h : Q.PosDef) (a : sᵀ * Q = Q * s) (a' : s'ᵀ * Q = Q * s') (p : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ s *ᵥ v)
    (p' : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ s' *ᵥ v) (e : s * s = s' * s') : s = s' := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists h a
  have z : ∀ w, w ⬝ᵥ Q *ᵥ w ≤ 0 → w = 0 := fun w k => by_contra fun o => (h.dotProduct_mulVec_pos o).not_ge k
  refine c.ext' fun t _ v k => by_contra fun o => ?_
  have matrix_left_inverse : s' *ᵥ s' *ᵥ v = (t * t) • v := by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, k, mulVec_smul, k, smul_smul]
  rcases lt_trichotomy t 0 with l | l | l
  · have := p v
    rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
    exact o (by rw [z v (nonpos_of_mul_nonneg_right this l), mulVec_zero, mulVec_zero])
  · rw [l, mul_zero, zero_smul] at matrix_left_inverse
    rw [l, zero_smul] at k
    refine o (k.trans (z (s' *ᵥ v) (Eq.le ?_)).symm)
    have := congrArg (fun M => v ⬝ᵥ M *ᵥ s' *ᵥ v) a'
    simpa only [← mulVec_mulVec, dotProduct_mulVec v s'ᵀ, vecMul_transpose, matrix_left_inverse, mulVec_zero, dotProduct_zero] using this
  have := p' (s' *ᵥ v - t • v)
  rw [show s' *ᵥ (s' *ᵥ v - t • v) = -t • (s' *ᵥ v - t • v) by rw [mulVec_sub, matrix_left_inverse, mulVec_smul]; module, mulVec_smul,
    dotProduct_smul, smul_eq_mul] at this
  exact o (k.trans (sub_eq_zero.1 (z _ (nonpos_of_mul_nonneg_right this (neg_neg_of_pos l)))).symm)

variable {D : data_bundle_almost_complex_lattice_automorphic} {g h t : sq_matrix D.n ℝ} {x y : vec_2 D.n ℝ}
lemma ad_D_L_continuous : Continuous (ad D.L ℝ) := (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional
lemma ad_D_L_tendsto_zero : Tendsto (ad D.L ℝ) (𝓝 0) (𝓝 0) := ad_D_L_continuous.tendsto' _ _ ad_zero_simultaneous_diagonalization_lie
lemma is_closed_central_idempotent_decomposition_2 : IsClosed {g | uniformly_expressible_family D g} := by
  rw [show {g | uniformly_expressible_family D g} = {g | gᵀ * transpose_relation D.L ℝ * g = transpose_relation D.L ℝ} ∩ ((⋂ x, {g | g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g}) ∩
    ⋂ y ∈ D.X, (· *ᵥ y) ⁻¹' D.X) from Set.ext fun g => ⟨fun h => ⟨N.matrix_regularity_and_sqrt.unit_conjugates_form h.1, Set.mem_iInter.2 h.1.2, Set.mem_iInter₂.2 h.2⟩,
      fun h => ⟨⟨(right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne ((congrArg det h.1).trans_ne (M_nonsingular D.mem)))).isUnit,
        Set.mem_iInter.1 h.2.1⟩, Set.mem_iInter₂.1 h.2.2⟩⟩]
  have c := fun y : vec_2 D.n ℝ => (continuous_id (X := sq_matrix D.n ℝ)).matrix_mulVec (continuous_const (y := y))
  exact (isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id) continuous_const).inter
    ((isClosed_iInter fun x => isClosed_eq (continuous_id.matrix_mul continuous_const) ((ad_D_L_continuous.comp (c x)).matrix_mul continuous_id)).inter
      (isClosed_biInter fun y _ => (complexify_cone_eq_image D.mem).2.preimage (c y)))
lemma one_mem_central_idempotent_decomposition : 1 ∈ height_growth_structure D := mem_connectedComponentIn ⟨N.matrix_regularity_and_sqrt.one_is_in_domain, fun y h => (one_mulVec y).symm ▸ h⟩
lemma implies_central_idempotent_decomposition (a : g ∈ height_growth_structure D) : uniformly_expressible_family D g := connectedComponentIn_subset {g | uniformly_expressible_family D g} 1 a
lemma is_closed_central_idempotent_decomposition_3 : IsClosed (height_growth_structure D) := isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
  (subset_closure one_mem_central_idempotent_decomposition) (closure_minimal (connectedComponentIn_subset _ _) is_closed_central_idempotent_decomposition_2))
lemma exp_ad_mem (x : vec_2 D.n ℝ) : exp (ad D.L ℝ x) ∈ height_growth_structure D :=
  (isPreconnected_range (continuous_exp_smul_delta_alt (ad D.L ℝ x))).subset_connectedComponentIn (x := 1) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← ad_smul_linear_bilinear_symplectic_bounds]
    exact exp_ad_preserves_data_structure D _) ⟨1, by simp⟩
lemma subgroup_closure_under_left_translation (r : uniformly_expressible_family D g) (a : t ∈ height_growth_structure D) (b : g * t ∈ height_growth_structure D) (k : h ∈ height_growth_structure D) : g * h ∈ height_growth_structure D := by
  rw [height_growth_structure, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (g * ·) (continuous_const.matrix_mul continuous_id).continuousOn).subset_connectedComponentIn
    ⟨t, a, rfl⟩ (by rintro _ ⟨_, c, rfl⟩; exact positive_component_mul r (implies_central_idempotent_decomposition c)) ⟨h, k, rfl⟩
lemma subgroup_closed_under_mul (a : g ∈ height_growth_structure D) (k : h ∈ height_growth_structure D) : g * h ∈ height_growth_structure D := subgroup_closure_under_left_translation (implies_central_idempotent_decomposition a) one_mem_central_idempotent_decomposition ((mul_one g).symm ▸ a) k
lemma subgroup_closed_under_inv (a : g ∈ height_growth_structure D) : g⁻¹ ∈ height_growth_structure D :=
  mul_one g⁻¹ ▸ subgroup_closure_under_left_translation (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_preserves_condition_galois_analytic_approximation (implies_central_idempotent_decomposition a)) a ((nonsing_inv_mul g (implies_central_idempotent_decomposition a).1.1).symm ▸ one_mem_central_idempotent_decomposition) one_mem_central_idempotent_decomposition
open scoped Matrix.Norms.Operator in
lemma Z_satisfies_relation {O : Set (vec_2 D.n ℝ)} (hO : O ∈ 𝓝 0) : ∀ᶠ g in 𝓝 (1 : sq_matrix D.n ℝ), is_good_transform D g → ∃ x ∈ O, exp (ad D.L ℝ x) = g := by
  let e := fun i : Fin D.n => ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (Pi.single i 1)
  refine (exp_local_factorization (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) (LinearMap.pi fun i => LinearMap.mulRight ℝ (ad D.L ℝ (Pi.single i 1)) -
    LinearMap.mulLeft ℝ (ad D.L ℝ (Pi.single i 1)) - e i) (LinearMap.mk₂ ℝ (fun w w' i => e i w * w') (fun _ _ _ => funext fun _ => by
      simp [add_mul]) (fun _ _ _ => funext fun _ => by simp) (fun _ _ _ => funext fun _ => mul_add _ _ _) fun _ _ _ =>
        funext fun _ => mul_smul_comm _ _ _) (fun w k => ?_) hO).mono fun g ⟨x, hx, w, e1, e2⟩ a => ⟨x, hx, ?_⟩
  · obtain ⟨y, rfl⟩ := derivation_is_inner_simultaneous_diagonalization_lie D.mem (δ := w) fun x => by
      have matrix_right_inverse : ∀ i, ad D.L ℝ (w *ᵥ Pi.single i 1) = w * ad D.L ℝ (Pi.single i 1) - ad D.L ℝ (Pi.single i 1) * w := fun i =>
        (sub_eq_zero.1 (congrFun k i)).symm
      rw [pi_eq_sum_univ' x]
      simp only [mulVec_sum, mulVec_smul, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, matrix_right_inverse, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]
    exact ⟨y, rfl⟩
  have m := parabolic_automorphism_structure.mul (exp_conjugation_formula (L := D.L) (-x)) a.2
  rw [show exp (ad D.L ℝ (-x)) * g = 1 + w from (congrArg _ e1).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * (1 + w))
    (ad_negation_simultaneous_diagonalization_lie x ▸ mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta _))).trans (one_mul _)))] at m
  rw [e2 (funext fun i => ?_), add_zero, mul_one] at e1
  · exact e1.symm
  have := m (Pi.single i 1)
  rw [add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants] at this
  change w * _ - _ * w - ad D.L ℝ (w *ᵥ _) = ad D.L ℝ (w *ᵥ _) * w
  linear_combination (norm := noncomm_ring) this
lemma sublevel_set_is_compact_central_idempotent_decomposition (hy : y ∈ D.X) (R : ℝ) : IsCompact {g ∈ height_growth_structure D | coercion_difference D y (g *ᵥ y) ≤ R} := by
  have c : Continuous (evaluation_norm_bound D y) := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨B, hB⟩ := (annihilator_is_zero (X_mem_domain_of_L hy).2 R (isClosed_le c continuous_const) fun _ => id).isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sequence_selector_def (D := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 hy)
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := -(|C| * (1 + (B + ‖y‖))))
    (b := |C| * (1 + (B + ‖y‖)))).of_isClosed_subset (is_closed_central_idempotent_decomposition_3.inter (isClosed_le (c.comp ((continuous_id.matrix_mulVec
      continuous_const).sub continuous_const)) continuous_const)) fun g a i _ j _ => abs_le.1 ((hC g (implies_central_idempotent_decomposition a.1).1 i j).1.trans ?_)
  have := (norm_le_norm_sub_add (g *ᵥ y) y).trans (add_le_add_left (hB _ a.2) _)
  exact mul_le_mul (le_abs_self C) (add_le_add_right this 1) (by positivity) (abs_nonneg C)
lemma exists_g_properties (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ v, eigenvector_equation D.L y v ∧ x = exp (ad D.L ℝ v) *ᵥ y ∧
    ∀ t, uniformly_expressible_family D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v := by
  let V : Submodule ℝ (vec_2 D.n ℝ) := ⟨⟨⟨{v | ∀ t, uniformly_expressible_family D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v}, fun a b t r p q => by
    rw [mulVec_add, a t r p q, b t r p q]⟩, fun t _ _ _ => mulVec_zero t⟩, fun c v a t r p q => by rw [mulVec_smul, a t r p q]⟩
  have s : Lie.Sub D.L V := fun u a v b t r p q => (parabolic_automorphism_structure.commutator_x r.1.2 u v).trans (by rw [a t r p q, b t r p q]; rfl)
  obtain ⟨Y, a, b, c⟩ := transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.exists_exponential_coordinates hy s (s y fun _ _ _ => id) hx (V.sub_mem (fun _ _ p _ => p) fun _ _ _ => id)
  exact ⟨Y, b, c, a⟩
lemma lift_matrix_invariance (hy : y ∈ D.X) : IsPreconnected {g ∈ height_growth_structure D | g *ᵥ y = y} := by
  have Q := (X_mem_domain_of_L hy).2
  change (D.real_quadratic_operator y).PosDef at Q
  have u := Q.det_pos.ne'.isUnit
  have K : IsCompact {g ∈ height_growth_structure D | g *ᵥ y = y} := (sublevel_set_is_compact_central_idempotent_decomposition hy 0).of_isClosed_subset (is_closed_central_idempotent_decomposition_3.inter (isClosed_eq
    (continuous_id.matrix_mulVec continuous_const) continuous_const)) fun g a => ⟨a.1, by simp [coercion_difference, evaluation_norm_bound, a.2]⟩
  have o : ∀ k ∈ {g ∈ height_growth_structure D | g *ᵥ y = y}, kᵀ * D.real_quadratic_operator y * k = D.real_quadratic_operator y := fun k a => by
    have := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_transform_action (implies_central_idempotent_decomposition (subgroup_closed_under_inv a.1)).1 (k *ᵥ y)
    rw [(is_conj_transpose_inverse (implies_central_idempotent_decomposition a.1)).b_matrix_equality_from_gamma, a.2, nonsing_inv_nonsing_inv _ (implies_central_idempotent_decomposition a.1).1.1] at this
    exact (mul_assoc _ _ _).trans this.symm
  let S := fun A : Set (sq_matrix D.n ℝ) => Prod.fst '' {p : sq_matrix D.n ℝ × ↥({g ∈ height_growth_structure D | g *ᵥ y = y} ∩ A) |
    (p.2.1 * p.1)ᵀ * D.real_quadratic_operator y = D.real_quadratic_operator y * (p.2.1 * p.1) ∧ ∀ v, 0 ≤ v ⬝ᵥ D.real_quadratic_operator y *ᵥ (p.2.1 * p.1) *ᵥ v}
  have cl : ∀ A, IsClosed A → IsClosed (S A) := fun A a => by
    have := isCompact_iff_compactSpace.1 (K.inter_right a)
    have c : Continuous fun p : sq_matrix D.n ℝ × ↥({g ∈ height_growth_structure D | g *ᵥ y = y} ∩ A) => p.2.1 * p.1 :=
      (continuous_subtype_val.comp continuous_snd).matrix_mul continuous_fst
    refine isClosedMap_fst_of_compactSpace _ (IsClosed.and (isClosed_eq (c.matrix_transpose.matrix_mul continuous_const)
      (continuous_const.matrix_mul c)) ?_)
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_const.dotProduct
      (continuous_const.matrix_mulVec (c.matrix_mulVec continuous_const)))
  have ne : ∀ A, ({g ∈ height_growth_structure D | g *ᵥ y = y} ∩ A).Nonempty → (height_growth_structure D ∩ S A).Nonempty := fun A ⟨k, a⟩ =>
    ⟨k⁻¹, subgroup_closed_under_inv a.1.1, (k⁻¹, ⟨k, a⟩), by
      simp only [Set.mem_setOf_eq, (is_conj_transpose_inverse (implies_central_idempotent_decomposition a.1.1)).e, transpose_one, one_mul, mul_one, one_mulVec, true_and]
      exact Q.posSemidef.dotProduct_mulVec_nonneg, rfl⟩
  refine isPreconnected_closed_iff.2 fun A B a b block_to_move_alt bound_chain_for exponential_growth_bounds_4 => ?_
  obtain ⟨g, m, ⟨⟨_, k⟩, p, rfl⟩, ⟨_, k'⟩, p', rfl⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _ (cl A a) (cl B b)
    (fun g (m : g ∈ height_growth_structure D) => by
      obtain ⟨v, p, e, -⟩ := exists_g_properties hy ((implies_central_idempotent_decomposition (subgroup_closed_under_inv m)).2 y hy)
      have s : (D.real_quadratic_operator y * exp (-ad D.L ℝ v)).PosDef := (p.ex (X_mem_domain_of_L hy)).2.2.1
      have k : exp (-ad D.L ℝ v) * g⁻¹ ∈ {g ∈ height_growth_structure D | g *ᵥ y = y} := ⟨subgroup_closed_under_mul (ad_negation_simultaneous_diagonalization_lie v ▸ exp_ad_mem (-v)) (subgroup_closed_under_inv m), by
        rw [← mulVec_mulVec, e, mulVec_mulVec, mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta _), one_mulVec]⟩
      have z : ∀ A (c : _ ∈ A), g ∈ S A := fun A c => ⟨(g, ⟨_, k, c⟩), by
        simp only [Set.mem_setOf_eq, mul_assoc, (is_conj_transpose_inverse (implies_central_idempotent_decomposition m)).e', mul_one, mulVec_mulVec]
        exact ⟨by simpa [Q.1.eq, show (D.real_quadratic_operator y)ᵀ = _ from Q.1.eq] using s.1.eq, s.posSemidef.dotProduct_mulVec_nonneg⟩, rfl⟩
      exact (block_to_move_alt k).imp (z A) (z B)) (ne A bound_chain_for) (ne B exponential_growth_bounds_4)
  have z : ∀ k g, k ∈ {g ∈ height_growth_structure D | g *ᵥ y = y} → (k * g)ᵀ * D.real_quadratic_operator y = D.real_quadratic_operator y * (k * g) →
      D.real_quadratic_operator y * (k * g * (k * g)) = gᵀ * D.real_quadratic_operator y * g := fun k g a e => by
    rw [← mul_assoc, ← e, transpose_mul, mul_assoc gᵀ, mul_assoc gᵀ, ← mul_assoc _ k, o k a, mul_assoc]
  have e := ((isUnit_iff_isUnit_det _).2 (implies_central_idempotent_decomposition m).1.1).mul_right_cancel (sqrt_Q_unique Q p.1 p'.1 p.2 p'.2
    (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel ((z _ _ k.2.1 p.1).trans (z _ _ k'.2.1 p'.1).symm)))
  exact ⟨k, k.2.1, k.2.2, (show k.1 = k'.1 from e) ▸ k'.2.2⟩
open scoped Matrix.Norms.Operator in
lemma involution_conjugation_near_identity (a : uniformly_expressible_family D t) (tt : t * t = 1) {O : Set (sq_matrix D.n ℝ)} (hO : O ∈ 𝓝 1) :
    ∀ᶠ l in 𝓝 t, is_good_transform D l → l * l = 1 → ∃ u ∈ height_growth_structure D ∩ O, l * u = u * t := by
  obtain ⟨c, s, hs⟩ := B'_matvec_ker_trivial (𝔸 := sq_matrix D.n ℝ)
  have t0 : ∀ f : vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ, Tendsto (fun x => ad D.L ℝ (f x)) (𝓝 0) (𝓝 0) := fun f =>
    ad_D_L_tendsto_zero.comp (f.continuous_of_finiteDimensional.tendsto' _ _ f.map_zero)
  have matrix_conjugate : ∀ x, exp (ad D.L ℝ (t *ᵥ x)) = t * exp (ad D.L ℝ x) * t := fun x => by
    rw [(is_conj_transpose_inverse a).ad, Matrix.exp_conj _ _ ((isUnit_iff_isUnit_det t).2 a.1.1), inv_eq_right_inv tt]
  filter_upwards [((continuous_id.matrix_mul continuous_const).tendsto' t 1 tt).eventually (Z_satisfies_relation (((t0 t.mulVecLin).eventually hs).and
    (((t0 (-LinearMap.id)).eventually hs).and ((c.tendsto.comp (t0 ((2⁻¹ : ℝ) • LinearMap.id))).eventually
      (NormedSpace.exp_zero (𝔸 := sq_matrix D.n ℝ) ▸ hO :)))))] with l k b height_of_nat_inv_le_two
  obtain ⟨x, ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩, e⟩ := k (N.matrix_regularity_and_sqrt.unit_product b a.1)
  replace e : exp (ad D.L ℝ x) = l * t := e
  have e1 : exp (ad D.L ℝ (t *ᵥ x)) = exp (ad D.L ℝ (-x)) := by
    rw [matrix_conjugate, ad_negation_simultaneous_diagonalization_lie, e, mul_assoc, mul_assoc, tt, mul_one]
    exact left_inv_eq_right_inv (a := l * t) (by rw [mul_assoc, ← mul_assoc l, height_of_nat_inv_le_two, one_mul, tt]) (e ▸ exp_delta_mul_exp_neg_delta _)
  have e2 : t *ᵥ x = -x := ad_L_injective_char_zero D.mem (x1.symm.trans ((congrArg s e1).trans c0_prime_bound))
  have g_inverse_lipschitz := matrix_conjugate ((2⁻¹ : ℝ) • x)
  have eventually_property_c_at_top : exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) * exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) = l * t := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_additive_adjoint_structure_constants, ← add_smul, ← e]; norm_num
  rw [mulVec_smul, e2, smul_neg, ad_negation_simultaneous_diagonalization_lie] at g_inverse_lipschitz
  refine ⟨_, ⟨exp_ad_mem ((2⁻¹ : ℝ) • x), n0_times_c0_cubed_bound⟩, ?_⟩
  have bounded_height_and_index_main_implication := exp_delta_mul_exp_neg_delta (ad D.L ℝ ((2⁻¹ : ℝ) • x))
  rw [g_inverse_lipschitz] at bounded_height_and_index_main_implication
  generalize exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) = u at eventually_property_c_at_top bounded_height_and_index_main_implication
  calc l * u = l * t * (t * u * t) * t := by rw [mul_assoc, mul_assoc (t * u), tt, mul_one, mul_assoc, ← mul_assoc t, tt, one_mul]
    _ = u * t := by rw [← eventually_property_c_at_top, mul_assoc u, bounded_height_and_index_main_implication, mul_one]

theorem beta_characterization_via_ring_hom : gl_n_over_l := fun _ => ⟨is_closed_central_idempotent_decomposition_3, exp_ad_mem, fun _ a => ⟨implies_central_idempotent_decomposition a, subgroup_closed_under_inv a, fun _ => subgroup_closed_under_mul a⟩,
  fun _ hO => eventually_nhdsWithin_iff.2 (Z_satisfies_relation hO), fun _ hy => ⟨sublevel_set_is_compact_central_idempotent_decomposition hy, lift_matrix_invariance hy,
    fun _ hx => (exists_g_properties hy hx).imp fun _ h => ⟨(pp_membership_iff (X_mem_domain_of_L hy)).2 h.1, h.2⟩, fun _ i _ => involution_conjugation_near_identity i.1 i.2.1⟩⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
