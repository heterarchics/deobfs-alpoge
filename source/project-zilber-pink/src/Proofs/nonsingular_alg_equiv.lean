import Proofs.restriction_algebra_evaluation
import Proofs.scalar_mul_congruence

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.nonsingular_evaluation_equivalence
open Matrix Filter Topology Complex nonempty_field_extension
open galois_descent_framework (matrix_inverse_data analytic_at_point_galois_descent_framework rescaled_function)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (membership_preserved_on_X)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (h : good_element_structure_graded_factorization_step) {g : sq_matrix D.n ℝ} {f : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ}

theorem map_ofReal_preserves (a : uniformly_expressible_family D g) : N.is_good_transform D (g.map ofReal) := ⟨ofRealHom.map_det g ▸ a.1.1.map ofRealHom, fun y => by
  rw [pi_eq_sum_univ' y, mulVec_sum, L.ad_finset_sum, L.ad_finset_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg ofRealHom.mapMatrix (a.1.2 (Pi.single i 1))
  rw [map_mul, map_mul] at this
  rw [mulVec_smul, L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm, smul_mul_assoc, show (Pi.single i 1 : vec_2 D.n ℂ) = unit_conjugate (Pi.single i 1) from
    funext fun k => by by_cases c : k = i <;> simp [unit_conjugate, c], ← L.mat_vec_mul_commutes_real_embedding, L.ad_complex_lifts_real, L.ad_complex_lifts_real]
  exact congrArg _ this⟩
section
include K h
theorem evaluation_formula_via_mulVec (a : uniformly_expressible_family D g) (f : vec_2 D.n ℝ → ℂ) (hy : y ∈ D.X) : rescaled_function D (g.map ofReal) 0 f y = f (g *ᵥ y) := by
  rw [rescaled_function, pow_zero, div_one, (h.cast_to_complex D K _ (map_ofReal_preserves a) y hy _ (((h.cn D).2.1 g a).2 y hy)).1]
theorem cast_to_complex (a : uniformly_expressible_family D g) (m : f ∈ D.tempered_analytic_functions) (hy : y ∈ D.X) : analytic_at_point_galois_descent_framework D (rescaled_function D (g.map ofReal) 0 f) y ∧
    ∀ x, K.seminorm_vanishes_on_j 0 x (rescaled_function D (g.map ofReal) 0 f) y = rescaled_function D (g.map ofReal) 0 (K.seminorm_vanishes_on_j 0 (g.map ofReal *ᵥ x) f) y :=
  (h.cast_to_complex D K _ (map_ofReal_preserves a) y hy _ (((h.cn D).2.1 g a).2 y hy)).2.2.2 0 f (jet_implies h m (a.2 y hy))
theorem evaluation_preserves_set_membership (a : uniformly_expressible_family D g) (m : f ∈ D.tempered_analytic_functions) : rescaled_function D (g.map ofReal) 0 f ∈ D.tempered_analytic_functions := by
  obtain ⟨C, k, b⟩ := m.2
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(h.it D _).1.2 fun y hy => (cast_to_complex K h a m hy).1, |C| * (1 + A) ^ k, k, fun y hy => ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [evaluation_formula_via_mulVec K h a f hy, mul_assoc, ← mul_pow]
  exact (b _ (a.2 _ hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k)
    (by positivity) (abs_nonneg C))
theorem lift_evaluation_formula (a : uniformly_expressible_family D g) (F : R D) (p : D.X) : rescaled_function D (g.map ofReal) 0 (lift F) p.1 = F.1 ⟨_, a.2 _ p.2⟩ :=
  (evaluation_formula_via_mulVec K h a _ p.2).trans (lift_apply_x F ⟨_, a.2 _ p.2⟩)
end
def p_is_unit (a : uniformly_expressible_family D g) : R D →ₐ[ℂ] R D where
  toFun F := ⟨fun p => F.1 ⟨_, a.2 _ p.2⟩, (mem_R_iff D).2 ⟨_, evaluation_preserves_set_membership K h a (element_membership_via_commutator F), funext (lift_evaluation_formula K h a F)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def perm_cond_apply (a : uniformly_expressible_family D g) : R D ≃ₐ[ℂ] R D := .ofAlgHom (p_is_unit K h a) (p_is_unit K h ((h.cn D).2.1 g a).1)
  (AlgHom.ext fun F => ext_restriction_algebra_evaluation_2 fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [nonsing_inv_mul _ a.1.1, one_mulVec]))))
  (AlgHom.ext fun F => ext_restriction_algebra_evaluation_2 fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [mul_nonsing_inv _ a.1.1, one_mulVec]))))
theorem equiv_action_commutation (a : uniformly_expressible_family D g) (x : vec_2 D.n ℂ) (F : R D) : lifted_derivation K h x (perm_cond_apply K h a F) = perm_cond_apply K h a (lifted_derivation K h (g.map ofReal *ᵥ x) F) :=
  ext_restriction_algebra_evaluation_2 fun p => (lifted_derivation_component h x _ (evaluation_preserves_set_membership K h a (element_membership_via_commutator F)) (lift_evaluation_formula K h a F) p).trans ((fderiv_equals_directional (evaluation_preserves_set_membership K h a (element_membership_via_commutator F)) x p.2).symm.trans
    (((cast_to_complex K h a (element_membership_via_commutator F) p.2).2 x).trans (evaluation_formula_via_mulVec K h a _ p.2)))
include h in
theorem matrix_vector_inverse_identity (w : Fin K.N → ℂ) (y : vec_2 D.n ℝ) : W K (K.B *ᵥ w) y = w := congrArg Prod.snd (((h.minimal_bound_implies_main D K).2.1 (1, K.cd y)).2 w)
def def_height_bounds_and_constructions_4 {A : Type} [CommRing A] [Algebra ℂ A] (x : vec_2 D.n ℂ) (v : Fin K.N → A) : Fin K.N → A :=
  K.A.map (algebraMap ℂ A) *ᵥ ((1 - ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) +
    algebraMap ℂ A 2⁻¹ • ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) ^ 2) *ᵥ (algebraMap ℂ A ∘ x))
theorem quadratic_map_naturality {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (x : vec_2 D.n ℂ) (v : Fin K.N → A) (q) :
    φ (def_height_bounds_and_constructions_4 K x v q) = def_height_bounds_and_constructions_4 K x (φ ∘ v) q := by
  simp only [def_height_bounds_and_constructions_4, ad, mulVec, dotProduct, pow_two, mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    map_apply, one_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, map_add, map_sub, AlgHom.commutes, map_intCast,
    apply_ite φ, map_one, map_zero]
variable [IsDomain (R D)]
theorem evaluation_of_basis_element (x : vec_2 D.n ℂ) (q : Fin K.N) (p : D.X) : (lifted_derivation K h x (mk_ring_element_from_cd K q)).1 p = W K x p.1 q := by
  have e : drop_prefix_x K (fun y => K.cd y q) =ᶠ[𝓝 (K.cd p.1)] fun u => u q :=
    mem_of_superset (K.op.1.mem_nhds (cd_maps_into_omega p.2)) fun u hu => congrFun (K.bij.1 u hu).2 q
  exact (lifted_derivation_component h x _ (cd_function_in_class K q) (fun _ => rfl) p).trans (by rw [e.fderiv_eq, (hasFDerivAt_apply q _).fderiv]; rfl)
theorem is_lift_unique {u v : M D → M D} (π : M D →+* M D) (hu : ∀ a b, u (a * b) = π a * u b + π b * u a)
    (boolean_component_weight : ∀ a b, v (a * b) = π a * v b + π b * v a) (e : ∀ F, u (ι F) = v (ι F)) (a : M D) : u a = v a := by
  obtain ⟨F, G, n, w⟩ := every_fraction_ring_element_has_representation a
  have p := hu a (ι G)
  have q := boolean_component_weight a (ι G)
  rw [w] at p q
  rw [e, e, q] at p
  exact mul_left_cancel₀ ((map_ne_zero π).2 (inclusion_map_nonzero_preserved n)) (add_left_cancel p).symm
theorem pull (a : uniformly_expressible_family D g) : ∃ π : M D ≃ₐ[ℂ] M D, ∀ b, (∀ x, def_height_bounds_and_constructions_2 K h x (π b) = π (def_height_bounds_and_constructions_2 K h (g.map ofReal *ᵥ x) b)) ∧
    ∀ y ∈ D.X, (π b ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D y ↔ b ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D (g *ᵥ y)) ∧ (π b ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D y → val y (π b) = val (g *ᵥ y) b) := by
  obtain ⟨π, e⟩ : ∃ π : M D ≃ₐ[ℂ] M D, ∀ F, π (ι F) = ι (perm_cond_apply K h a F) :=
    ⟨IsFractionRing.algEquivOfAlgEquiv (perm_cond_apply K h a), IsFractionRing.algEquivOfAlgEquiv_algebraMap _⟩
  refine ⟨π, fun b => ⟨fun x => is_lift_unique (u := fun b => def_height_bounds_and_constructions_2 K h x (π b)) (v := fun b => π (def_height_bounds_and_constructions_2 K h _ b)) (π : M D →+* M D)
    (fun a b => by rw [map_mul, Derivation.leibniz]; rfl) (fun a b => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun F => by rw [e, tangent_map_on_generators, tangent_map_on_generators, e, equiv_action_commutation]) b, fun y hy => ?_⟩⟩
  have r : ∀ F G, structure_lt_m y (π b) (perm_cond_apply K h a F) (perm_cond_apply K h a G) ↔ structure_lt_m (g *ᵥ y) b F G := fun F G =>
    ⟨fun ⟨_, n, w⟩ => ⟨a.2 y hy, n, π.injective (by rw [map_mul, e, e, w])⟩, fun ⟨_, n, w⟩ => ⟨hy, n, by rw [← e, ← e, ← map_mul, w]⟩⟩
  have r' : π b ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D y → ∃ F G, structure_lt_m (g *ᵥ y) b F G := fun m => by
    obtain ⟨F, G, w⟩ := m hy
    obtain ⟨F, rfl⟩ := (perm_cond_apply K h a).surjective F
    obtain ⟨G, rfl⟩ := (perm_cond_apply K h a).surjective G
    exact ⟨F, G, (r F G).1 w⟩
  exact ⟨⟨fun m _ => r' m, fun m => let ⟨F, G, w⟩ := m (a.2 y hy); mem_relation_subalgebra ((r F G).2 w)⟩,
    fun m => let ⟨F, G, w⟩ := r' m; (val_eq_real ((r F G).2 w)).trans (val_eq_real w).symm⟩
include K h in
theorem lifted_char_poly_eval (N k : ℕ) (triangular_action_conditions : 0 < N) (projective_three_points : 3 ∣ N) (kappa_injective : 0 < k) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) (a : M D) (m : a ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D y)
    (i : ∀ γ ∈ D.tag_of N, ∀ x ∈ D.X, a ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D x → a ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D (multiplicative_action_instance γ x) → val (multiplicative_action_instance γ x) a = val x a) : ∃ j f g, D.symplectic_change_of_basis N (k * j) f ∧
      D.symplectic_change_of_basis N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 D x → val x a * g x = f x := by
  obtain ⟨F, G, r⟩ := m hy
  have germ_at_zero := nonzero_eval_implies_nonzero_G r.2.1
  have inv : ∀ (γ : D.tag_of N) x (hx : x ∈ D.X), lift F (multiplicative_action_instance γ.1 x) * G.1 ⟨x, hx⟩ = F.1 ⟨x, hx⟩ * lift G (multiplicative_action_instance γ.1 x) := fun γ x hx => by
    have c := (h.cn D).2.2.1 γ.1 (((L.field_property_instance D N).1 _).1 γ.2).1
    have := mul_right_cancel₀ (mul_ne_zero germ_at_zero ((map_ne_zero_iff _ (perm_cond_apply K h c).injective).2 germ_at_zero)) (a := perm_cond_apply K h c F * G)
      (c := F * perm_cond_apply K h c G) (ext_restriction_algebra_evaluation_2 fun p => by
        show F.1 ⟨_, c.2 _ p.2⟩ * G.1 p * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩) = F.1 p * G.1 ⟨_, c.2 _ p.2⟩ * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩)
        by_cases z : G.1 p * G.1 ⟨_, c.2 _ p.2⟩ = 0
        · rw [z, mul_zero, mul_zero]
        have r₁ : structure_lt_m p.1 a F G := ⟨p.2, left_ne_zero_of_mul z, r.2.2⟩
        have r₂ : structure_lt_m (multiplicative_action_instance γ.1 p.1) a F G := ⟨c.2 _ p.2, right_ne_zero_of_mul z, r.2.2⟩
        exact congrArg (· * _) ((div_eq_div_iff r₂.2.1 r₁.2.1).1 ((val_eq_real r₂).symm.trans
          ((i γ.1 γ.2 _ p.2 (mem_relation_subalgebra r₁) (mem_relation_subalgebra r₂)).trans (val_eq_real r₁)))))
    rw [lift_apply_x F ⟨multiplicative_action_instance γ.1 x, c.2 _ hx⟩, lift_apply_x G ⟨multiplicative_action_instance γ.1 x, c.2 _ hx⟩]
    exact congrArg (·.1 ⟨x, hx⟩) this
  obtain ⟨u, U, hU, -, embed_to_r_vector⟩ := h.embed_to_r_vector D N triangular_action_conditions projective_three_points y hy
  obtain ⟨E, e, -⟩ := embed_to_r_vector _ (element_membership_via_commutator F)
  obtain ⟨E', e', t, -⟩ := embed_to_r_vector _ (element_membership_via_commutator G)
  obtain ⟨j, ⟨p, -, s⟩, ⟨p', -, s'⟩, n⟩ := ((tendsto_id.const_mul_atTop' kappa_injective).eventually (e.and (e'.and
    ((t.tendsto_at (mem_of_mem_nhdsWithin hy hU)).eventually_ne ((lift_apply_x G ⟨y, hy⟩).trans_ne r.2.1))))).exists
  refine ⟨j, _, _, p, p', left_ne_zero_of_mul n, fun x hx m => ?_⟩
  have c : mk _ p.1 * G = F * mk _ p'.1 := ext_restriction_algebra_evaluation_2 fun q => ((s q.1 q.2).mul_right (G.1 q)).unique ((congrArg (HasSum · _)
    (funext fun γ => (div_mul_eq_mul_div _ _ _).trans ((congrArg (· / _) (inv γ q.1 q.2)).trans (mul_div_assoc _ _ _)))).mpr
      ((s' q.1 q.2).mul_left (F.1 q)))
  obtain ⟨F', G', r'⟩ := m hx
  have := congrArg (evaluation_map_composed D ⟨x, hx⟩) (row_update_pair r'.2.2 (F' := mk _ p.1) (G' := mk _ p'.1) (mul_right_cancel₀ (inclusion_map_nonzero_preserved germ_at_zero) (by
    rw [mul_right_comm, r.2.2, ← map_mul, ← map_mul, c])))
  rw [val_eq_real r', div_mul_eq_mul_div, div_eq_iff r'.2.1]
  exact this
theorem shift_deriv {a : M D} {F G : R D} (r : structure_lt_m y a F G) (w : Fin K.N → ℂ) :
    fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (def_height_bounds_and_constructions_2 K h (K.B *ᵥ w) a) := by
  have vec_val_fin_to_nat_valued := lift_differentiable_at (K := K) (element_membership_via_commutator F) r.1
  have cone_membership_divisibility := lift_differentiable_at (K := K) (element_membership_via_commutator G) r.1
  have e : ∀ F : R D, drop_prefix_x K (lift F) (K.cd y) = F.1 ⟨y, r.1⟩ := fun F => (lift_eval_at_cd r.1).trans (lift_apply_x F ⟨y, r.1⟩)
  have n := (e G).trans_ne r.2.1
  have : (fun u => val (K.pt u) a) =ᶠ[𝓝 (K.cd y)] drop_prefix_x K (lift F) * (·⁻¹) ∘ drop_prefix_x K (lift G) := by
    filter_upwards [cone_membership_divisibility.continuousAt.eventually_ne n, K.op.1.mem_nhds (cd_maps_into_omega r.1)] with u z hu
    have l := fun F : R D => lift_apply_x F ⟨_, (K.bij.1 u hu).1⟩
    exact (val_eq_real ⟨(K.bij.1 u hu).1, (l G).symm.trans_ne z, r.2.2⟩).trans (congrArg₂ (· / ·) (l F).symm (l G).symm)
  rw [this.fderiv_eq, (vec_val_fin_to_nat_valued.hasFDerivAt.mul ((hasDerivAt_inv n).comp_hasFDerivAt _ cone_membership_divisibility.hasFDerivAt)).fderiv, val_eq_real (lift_transforms_relation h _ r)]
  simp only [map_sub, map_mul, evaluation_applies, lifted_derivation_eval, matrix_vector_inverse_identity K h, ← e F, ← e G, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Function.comp_apply]
  field_simp
  ring
theorem prod_pow_units (x : vec_2 D.n ℂ) (a : M D) : def_height_bounds_and_constructions_2 K h x a = ∑ q, def_height_bounds_and_constructions_2 K h x (ι (mk_ring_element_from_cd K q)) * def_height_bounds_and_constructions_2 K h (K.Bᵀ q) a :=
  is_lift_unique (u := def_height_bounds_and_constructions_2 K h x) (v := fun a => ∑ q, def_height_bounds_and_constructions_2 K h x (ι (mk_ring_element_from_cd K q)) * def_height_bounds_and_constructions_2 K h (K.Bᵀ q) a) (.id _)
    (fun a b => by rw [Derivation.leibniz]; rfl) (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) (fun F => by
    simp only [tangent_map_on_generators, ← map_mul, ← map_sum]
    refine congrArg _ (ext_restriction_algebra_evaluation_2 fun p => ?_)
    rw [← evaluation_applies p (∑ _, _), map_sum, lifted_derivation_eval, pi_eq_sum_univ' (W K x p.1), map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, evaluation_applies, evaluation_applies, evaluation_of_basis_element, lifted_derivation_eval, show K.Bᵀ q = K.B *ᵥ Pi.single q 1 from (mulVec_single_one _ q).symm, matrix_vector_inverse_identity K h,
      map_smul, smul_eq_mul]) a
theorem a2_2 (x : vec_2 D.n ℂ) (q : Fin K.N) : def_height_bounds_and_constructions_2 K h x (ι (mk_ring_element_from_cd K q)) = def_height_bounds_and_constructions_4 K x (fun q => ι (mk_ring_element_from_cd K q)) q := by
  rw [tangent_map_on_generators, show lifted_derivation K h x (mk_ring_element_from_cd K q) = def_height_bounds_and_constructions_4 K x (mk_ring_element_from_cd K) q from ext_restriction_algebra_evaluation_2 fun p => (evaluation_of_basis_element K h x q p).trans (Eq.trans (by
    rw [W, data_bundle_almost_complex_lattice_automorphic.e2, L.ad_negation_simultaneous_diagonalization_lie, neg_sq, ← sub_eq_add_neg]; rfl) (quadratic_map_naturality K (evaluation_map_composed D p) x (mk_ring_element_from_cd K) q).symm)]
  exact quadratic_map_naturality K (IsScalarTower.toAlgHom ℂ (R D) (M D)) x (mk_ring_element_from_cd K) q
omit [IsDomain (R D)]
theorem main_result_assembly_nonsingular_evaluation_equivalence (it : galois_descent_framework.analytic_function_axioms) (minimal_bound_implies_main : galois_descent_framework.structure_full_axioms) (cast_to_complex : galois_descent_framework.trivial_spectrum) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (embed_to_r_vector : matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_matrix_properties) : evaluation_subspace.nonempty_field_extension := fun D K =>
  have h : good_element_structure_graded_factorization_step := ⟨it, minimal_bound_implies_main, cast_to_complex, cn, embed_to_r_vector⟩
  have : IsDomain (R D) := nonempty_field_extension.affine_set h
  ⟨{ M := M D, O := main_hypotheses_bundle_automorphic_transfer_framework_2 D, val := val, ξ := def_height_bounds_and_constructions_2 K h, v := fun q => ι (mk_ring_element_from_cd K q), commutator_x := commutator_identity_restriction_algebra_evaluation_4 h, ch := prod_pow_units K h
     a2_2 := fun x => funext fun q => (a2_2 K h x q).trans (by rw [def_height_bounds_and_constructions_4, map_inv₀, map_ofNat])
     hom := fun y hy => ⟨⟨ε hy, fun _ => rfl⟩, cd_element_in_localization hy, exists_nonzero_denom_in_localization hy, fun a m => let ⟨_, _, r⟩ := m hy
       ⟨hom_of_inverse_matrix r, fun x => mem_relation_subalgebra (lift_transforms_relation h x r), (locally_val_equals_ratio K r).mono fun _ ⟨_, e, _⟩ => mem_relation_subalgebra e, val_a_locally_bounded h K r, vanishing_val_implies_zero h K r, shift_deriv K h r⟩⟩
     pull := fun _ => pull K h, coeff_is_integral := fun f a g b => exists_meromorphic_representative f g a b, lifted_char_poly_eval := lifted_char_poly_eval K h }⟩
end almost_complex_lattice_automorphic.evaluation_subspace.nonsingular_evaluation_equivalence
