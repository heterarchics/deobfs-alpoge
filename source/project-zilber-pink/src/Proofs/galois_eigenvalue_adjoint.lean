import Proofs.analytic_convergence_rigidity
import Proofs.galois_dense_subgroup
import Proofs.lie_algebra_closure_action
import Proofs.operator_continuity_closure

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.galois_eigenvalue_adjoint_action
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L
variable {n : ℕ} {L : structure_alt_jac n} {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}

theorem map_ad_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : vec_2 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  refine Matrix.ext fun i j => ?_
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    Function.comp_apply]
theorem map_submodule_by_linear {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : sq_matrix n R) (x : vec_2 n R) :
    φ ∘ (M *ᵥ x) = M.map φ *ᵥ (φ ∘ x) := by
  exact funext fun i => φ.map_mulVec M x i
theorem uniform_ball (φ : ℂ →+* ℂ) {w : vec_2 n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) : ad L ℂ (φ ∘ w) ^ 3 = -ad L ℂ (φ ∘ w) := by
  have := congrArg φ.mapMatrix h
  rwa [map_pow, map_neg, RingHom.mapMatrix_apply, map_ad_map] at this
theorem division_uniqueness_mod_q : Function.Injective (map_to_real_x : sq_matrix n ℚ → sq_matrix n ℝ) := by
  exact map_injective Rat.cast_injective
theorem mapped_G_satisfies_condition {w w' : vec_2 n ℝ} (h : ad L ℝ w *ᵥ w' = 0) :
    ad L ℂ (unit_conjugate w) * ad L ℂ (unit_conjugate w') = ad L ℂ (unit_conjugate w') * ad L ℂ (unit_conjugate w) := by
  rw [← sub_eq_zero, ← ad_antisymmetry_lie_algebra_adjoint_properties, ad_complex_lifts_real w, ← mat_vec_mul_commutes_real_embedding, h]
  exact ad_zero_simultaneous_diagonalization_lie
theorem exp_action_on_X {y : vec_2 n ℝ} (p : y ∈ special_mu_set L) {w : vec_2 n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) (c : ad L ℝ (re ∘ w) *ᵥ (im ∘ w) = 0)
    (k : ad L ℝ y *ᵥ (im ∘ w) = 0) : w = unit_conjugate (re ∘ w) := by
  have h' := uniform_ball (starRingEnd ℂ) h
  have e : w = unit_conjugate (re ∘ w) + I • unit_conjugate (im ∘ w) := funext fun i => by simp [unit_conjugate, mul_comm I]
  have e' : starRingEnd ℂ ∘ w = unit_conjugate (re ∘ w) - I • unit_conjugate (im ∘ w) := funext fun i => Complex.ext (by simp [unit_conjugate]) (by simp [unit_conjugate])
  replace c := mapped_G_satisfies_condition c
  generalize re ∘ w = a at *
  generalize im ∘ w = q at *
  have s : (ad L ℝ q)ᵀ * neg_j_times_tau L y = -(neg_j_times_tau L y * ad L ℝ q) := by
    have c := ad_antisymmetry_lie_algebra_adjoint_properties (L := L) y q
    rw [k, ad_zero_simultaneous_diagonalization_lie] at c
    simp only [neg_j_times_tau, left_mult_conjugation, two_smul]
    linear_combination (norm := noncomm_ring) 2 * (transpose_relation L ℝ * (c * ad L ℝ y + ad L ℝ y * c)) -
      ad_transpose_anti_commute (L := L) q * (1 + 2 * ad L ℝ y ^ 2)
  have z : ∀ (r : ℝ) x, ad L ℝ q *ᵥ x = r • x → r • x = 0 := fun r x a => by_contra fun n => by
    have b := (posDef_simultaneous_diagonalization_lie p).dotProduct_mulVec_pos (right_ne_zero_of_smul n)
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ x) s
    simp only [← mulVec_mulVec, neg_mulVec, dotProduct_mulVec x (ad L ℝ q)ᵀ, vecMul_transpose, a, mulVec_smul, smul_dotProduct,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at this
    exact mul_ne_zero (left_ne_zero_of_smul n) b.ne' (by rw [star_trivial]; linarith)
  rw [e', ad_subtractive_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds] at h'
  rw [e, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds] at h
  have : ad L ℂ (unit_conjugate q) = 0 := matrix_determined_by_eigenvector_action (h := fun b : Bool => ad L ℂ (unit_conjugate a) + (if b then I else -I) • ad L ℂ (unit_conjugate q))
    (fun b => ⟨by cases b <;> simpa only [if_true, if_false, Bool.false_eq_true, neg_smul, ← sub_eq_add_neg], fun b' => by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c]; module⟩) fun ε v boolean_component_weight => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ε.1 true - ε.1 false = 2 * I * r := ⟨(ε.1 true - ε.1 false).im / 2, by
      rcases three_way_shifted_sum (ε.2 true) with a | a | a <;> rcases three_way_shifted_sum (ε.2 false) with b | b | b <;> rw [a, b] <;>
        apply Complex.ext <;> norm_num⟩
    have t : ad L ℂ (unit_conjugate q) *ᵥ v = (r : ℂ) • v := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      have a := boolean_component_weight true
      have b := boolean_component_weight false
      simp only [if_true, if_false, Bool.false_eq_true, add_mulVec, smul_mulVec] at a b
      linear_combination (norm := module) a - b + hr • v)
    rw [t, zero_mulVec]
    rw [ad_complex_lifts_real] at t
    have t1 := z r (re ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun t i))
    have t2 := z r (im ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun t i))
    exact funext fun i => Complex.ext (by simpa using congrFun t1 i) (by simpa using congrFun t2 i)
  rw [e, ad_trivial_kernel p this, smul_zero, add_zero]

theorem param_matrix (h : D.matrix_entrywise_bounded_analytic y) : ∃ (Y : Type) (_ : Fintype Y) (w : Y → vec_2 D.n ℝ) (a₀ : Y) (π : ℂ ≃+* ℂ → Y ≃ Y), w a₀ = y ∧
    Function.Injective w ∧ (∀ a, w a ∈ real_span_lie (D.minimal_sub_object y)) ∧ (∀ a, D.embed_right_real (w a) ^ 3 = -D.embed_right_real (w a) ∧
      ∀ b, D.embed_right_real (w a) * D.embed_right_real (w b) = D.embed_right_real (w b) * D.embed_right_real (w a)) ∧ ∀ (σ : ℂ ≃+* ℂ) a i, σ (w a i) = w (π σ a) i := by
  have p : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h.1
  have m := (projection_satisfies_relation h.1).2.2
  have ci : Function.Injective (unit_conjugate : vec_2 D.n ℝ → _) := fun a b e => funext fun i => ofReal_injective (congrFun e i)
  let Y := {w : vec_2 D.n ℝ // w ∈ real_span_lie (D.minimal_sub_object y) ∧ D.embed_right_real w ^ 3 = -D.embed_right_real w}
  have c : ∀ a : Y, D.embed_right_real a ^ 3 = -D.embed_right_real a ∧ ∀ b : Y, D.embed_right_real a * D.embed_right_real b = D.embed_right_real b * D.embed_right_real a :=
    fun a => ⟨a.2.2, fun b => mapped_G_satisfies_condition (trivial_action_on_orthogonal_complement h.2 _ a.2.1 _ b.2.1)⟩
  have := injective_hom_implies_finite_index_set c fun a b e => Subtype.ext (ci (ad_L_injective_char_zero p e))
  have k : ∀ (σ : ℂ ≃+* ℂ) (a : Y), ∃ b : Y, ∀ i, σ (a.1 i) = b.1 i := fun σ a => by
    have r : ∀ f : ℂ →+ ℝ, f ∘ (σ : ℂ →+* ℂ) ∘ unit_conjugate a.1 ∈ real_span_lie (D.minimal_sub_object y) := fun f => toR_mem_span_toR.2 fun φ => toR_mem_span_toR.1 a.2.1
      (φ ∘ₗ (f.comp ((σ : ℂ →+* ℂ).comp ofRealHom).toAddMonoidHom).toRatLinearMap)
    have c := uniform_ball (σ : ℂ →+* ℂ) a.2.2
    have e := exp_action_on_X p c (trivial_action_on_orthogonal_complement h.2 _ (r reAddGroupHom) _ (r imAddGroupHom)) (trivial_action_on_orthogonal_complement h.2 _ m _ (r imAddGroupHom))
    exact ⟨⟨_, r reAddGroupHom, by rw [e] at c; exact c⟩, congrFun e⟩
  choose π hπ using k
  exact ⟨Y, .ofFinite Y, (·.1), ⟨y, m, ad_left_cubed_is_neg_self p⟩, fun σ => .ofBijective (π σ) (Finite.injective_iff_bijective.1
    fun a b e => Subtype.ext (ci (funext fun i => σ.injective ((hπ σ a i).trans (e ▸ (hπ σ b i).symm))))), rfl,
    Subtype.val_injective, fun a => a.2.1, c, hπ⟩

theorem equiv_extension_pointwise_iff {x : vec_2 D.n ℚ} : D.Sub (LinearMap.ker (ad D.L ℚ x).mulVecLin) ∧ ∀ y, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0 →
    y ∈ real_span_lie (LinearMap.ker (ad D.L ℚ x).mulVecLin) := by
  refine ⟨fun a (c : ad D.L ℚ x *ᵥ a = 0) b (d : ad D.L ℚ x *ᵥ b = 0) => show ad D.L ℚ x *ᵥ _ = 0 by
    rw [twisted_discriminant, c, d, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero], fun y k => toR_mem_span_toR.2 fun φ => show ad D.L ℚ x *ᵥ _ = 0 from ?_⟩
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq, k, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem iff_bijective_x {α : sq_matrix D.n ℚ} : D.matroid_isomorphism D α ↔ matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (map_to_real_x α) := by
  exact ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (equiv_implies_bijective_and_image_containment h).1.2), hom_equivariance_of_ad h.2.2⟩, h.2.2.2⟩,
    fun ⟨⟨u, a⟩, b⟩ => ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => u.ne_zero
      (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))))).trans (Fintype.card_fin _), rfl, fun x => division_uniqueness_mod_q (by
        rw [rat_det_mul, rat_det_mul, ← ad_real_commutes_with_coe, ← ad_real_commutes_with_coe, a, coe_matrix_vecMul_commute]), b⟩⟩
theorem exp_adjoint_gives_unit_and_fixes_y (h : D.matrix_entrywise_bounded_analytic y) {Z : vec_2 D.n ℝ} (m : Z ∈ real_span_lie (D.minimal_sub_object y)) {α : sq_matrix D.n ℚ} (e : map_to_real_x α = NormedSpace.exp (ad D.L ℝ Z)) :
    degree_bound_transfer D α ∧ map_to_real_x α *ᵥ y = y := by
  have fx : ∀ v, ad D.L ℝ Z *ᵥ v = 0 → map_to_real_x α *ᵥ v = v := fun v k => by
    rw [e, (N.matrix_exponential_convergence.matrix_exp_properties_hold.1 _ _).1 0 v (k.trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  refine ⟨⟨iff_bijective_x.2 (e ▸ exp_ad_preserves_data_structure D Z), fun x k => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((coe_matrix_vecMul_commute α x).symm.trans (fx _ ?_)) i)⟩, fx _ (trivial_action_on_orthogonal_complement h.2 _ m _ (projection_satisfies_relation h.1).2.2)⟩
  have : D.minimal_sub_object y ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := sInf_le ⟨equiv_extension_pointwise_iff.1, equiv_extension_pointwise_iff.2 y (k y h.1)⟩
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
  exact ad_real_span_closure (W := ⊥) (fun a c => (ad_real_mulVec_coe x a).trans ((congrArg int_to_rat_coe (this c)).trans (funext fun _ => Rat.cast_zero))) Z m

def compose_power_map (σ : ℂ ≃+* ℂ) : AddSubgroup (ℝ × ℝ) where
  carrier := {p | σ (Real.cos p.1) = Real.cos p.2 ∧ σ (Real.sin p.1) = Real.sin p.2}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Real.cos_add, Real.sin_add, ofReal_add, ofReal_sub, ofReal_mul,
      map_add, map_sub, map_mul, a.1, a.2, b.1, b.2, and_self]
  zero_mem' := by simp
  neg_mem' a := by
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, Real.cos_neg, Real.sin_neg, ofReal_neg, map_neg, a.1, a.2, and_self]
section
variable {Y : Type} [Fintype Y] {N : Matrix Y Y ℤ} {t : Y → ℝ}
theorem cos_sin_preserved_under_linear_combination {σ : ℂ ≃+* ℂ} {π : Y ≃ Y} (n : ∀ a a', N (π a) (π a') = N a a') (c : ∀ a, σ (Real.cos (t a)) = Real.cos (t (π a)))
    (s : ∀ a, σ (Real.sin (t a)) = Real.sin (t (π a))) (a : Y) :
    σ (Real.cos ((N.map Int.cast).mulVecLin t a)) = Real.cos ((N.map Int.cast).mulVecLin t (π a)) ∧
      σ (Real.sin ((N.map Int.cast).mulVecLin t a)) = Real.sin ((N.map Int.cast).mulVecLin t (π a)) := by
  have k : ∀ a, (t a, t (π a)) ∈ compose_power_map σ := fun a => ⟨c a, s a⟩
  have : ∑ a', N a a' • (t a', t (π a')) ∈ compose_power_map σ := sum_mem fun a' _ => (compose_power_map σ).zsmul_mem (k a') _
  rwa [show ∑ a', N a a' • (t a', t (π a')) = ((N.map Int.cast).mulVecLin t a, (N.map Int.cast).mulVecLin t (π a)) from
    Prod.ext (by simp [Prod.fst_sum, mulVec, dotProduct]) (by
      simp only [Prod.snd_sum, Prod.smul_snd, zsmul_eq_mul (t _), ← n a]
      exact π.sum_comp fun a' => (N (π a) a' : ℝ) * t a')] at this
variable (N t) in
theorem exp_sum_factorization (ε ε' : Y → ℂ) : exp (∑ a, (N.map Int.cast).mulVecLin t a * ε a) =
    exp (∑ a', t a' * ∑ a, N a a' * (ε a - ε' a)) * exp (∑ a, (N.map Int.cast).mulVecLin t a * ε' a) := by
  refine (congrArg exp (sub_eq_iff_eq_add.1 ?_)).trans (exp_add _ _)
  simp only [← Finset.sum_sub_distrib, ← mul_sub, mulVecLin_apply, mulVec, dotProduct, map_apply, ofReal_sum, ofReal_mul,
    ofReal_intCast]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end
theorem tor (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (h : D.matrix_entrywise_bounded_analytic y) : (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ (Y : Type) (_ : Fintype Y)
    (Z : (Y → ℝ) →ₗ[ℝ] vec_2 D.n ℝ) (Λ : Set (Y → ℝ)), y ∈ LinearMap.range Z ∧ (∀ t, Z t ∈ real_span_lie (D.minimal_sub_object y)) ∧ Dense Λ ∧
    (∀ t ∈ Λ, ∃ α, map_to_real_x α = NormedSpace.exp (ad D.L ℝ (Z t))) ∧
    (∃ x ∈ D.minimal_sub_object y, ∀ t α, map_to_real_x α = NormedSpace.exp (ad D.L ℝ (Z t)) → α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}) ∧ ∀ x ∈ D.minimal_sub_object y,
      ∃ (N : (Y → ℝ) →ₗ[ℝ] Y → ℝ) (U : Set (Y → ℝ)), IsOpen U ∧ Dense U ∧ (∀ t ∈ Λ, N t ∈ Λ) ∧ ∀ t ∈ U, ∀ α,
        map_to_real_x α = NormedSpace.exp (ad D.L ℝ (Z (N t))) → Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x} := by
  classical
  obtain ⟨Y, _, w, a₀, π, w_is_grade_zero, wi, equiv_gamma_in_lie_algebra, c, hπ⟩ := param_matrix h
  refine ⟨fun i => countable_orbit_implies_algebraic_galois_eigenvalue_adjoint_action a2 (Set.countable_range fun a => (w a i : ℂ)) fun σ => ⟨_, w_is_grade_zero ▸ (hπ σ a₀ i).symm⟩, ?_⟩
  let K : Subring (Y → ℝ) := ⨅ (σ : ℂ ≃+* ℂ) (a : Y), RingHom.eqLocus ((σ : ℂ →+* ℂ).comp (ofRealHom.comp
    (Pi.evalRingHom (fun _ => ℝ) a))) (ofRealHom.comp (Pi.evalRingHom (fun _ => ℝ) (π σ a)))
  have hK : ∀ b, b ∈ K ↔ ∀ (σ : ℂ ≃+* ℂ) a, σ (b a) = b (π σ a) := fun b => by
    simp only [K, Subring.mem_iInf]; rfl
  clear_value K
  have h_integral_5 : ∀ r : ℚ, (fun _ => (r : ℝ)) ∈ K := fun r => (hK _).2 fun σ _ => by rw [ofReal_ratCast, map_ratCast]
  have iterated_shift_composition := integrand K h_integral_5 fun a b e =>
    (Function.ne_iff.1 (wi.ne e)).elim fun i e => ⟨fun a => w a i, (hK _).2 fun σ a => hπ σ a i, e⟩
  obtain ⟨Λ, h_lambda_exists, hΛ⟩ := lam K iterated_shift_composition fun f m => (hK _).2 fun σ a => by
    rw [Pi.inv_apply, Pi.inv_apply, ofReal_inv, ofReal_inv, map_inv₀, (hK _).1 m]
  have := finite_dual_of_finite Y
  have ring_hom_agreement_on_vanishing_elements : ∀ B : sq_matrix D.n ℚ, B.map (Rat.cast : ℚ → ℂ) = (map_to_real_x B).map ofReal := fun B =>
    Matrix.ext fun i j => (ofReal_ratCast _).symm
  have sZ : ∀ (t : Y → ℝ) (ε : p_adic_condition Y) v, (∀ a, D.embed_right_real (w a) *ᵥ v = ε.1 a • v) →
      (ad D.L ℝ (Fintype.linearCombination ℝ w t)).map ofReal *ᵥ v = (∑ a, t a * ε.1 a) • v := fun t ε v boolean_component_weight => by
    rw [← ad_complex_lifts_real, show unit_conjugate (Fintype.linearCombination ℝ w t) = ∑ a, (t a : ℂ) • unit_conjugate (w a) from funext fun i => by
      simp [unit_conjugate, Fintype.linearCombination_apply], ad_finset_sum, sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ← smul_smul, ← boolean_component_weight]; rfl
  have matrix_int_cast : ∀ t, Fintype.linearCombination ℝ w t ∈ real_span_lie (D.minimal_sub_object y) := fun t => sum_mem fun a _ => Submodule.smul_mem _ _ (equiv_gamma_in_lie_algebra a)
  have z0 : Fintype.linearCombination ℝ w (Pi.single a₀ 1) = y := by simp [w_is_grade_zero]
  have r2 : ∀ b ∈ K, ∃ x, int_to_rat_coe x = Fintype.linearCombination ℝ w b := fun b hb => by
    choose x hx using fun i => galois_fixed_by_valuation_approximation a2 (c := (Fintype.linearCombination ℝ w b i : ℝ)) fun σ => by
      simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul,
        map_sum, map_mul, hπ, (hK _).1 hb]
      exact (π σ).sum_comp fun a => (b a : ℂ) * w a i
    exact ⟨x, funext fun i => ofReal_injective ((ofReal_ratCast _).trans (hx i))⟩
  have s1 := fun t α (e : map_to_real_x α = _) ε v boolean_component_weight => (congrArg (· *ᵥ v) ((ring_hom_agreement_on_vanishing_elements α).trans (congrArg (·.map ofReal) e))).trans
    (lie_algebra_consequence _ (sZ t ε v boolean_component_weight))
  have s2 := fun b x (e : int_to_rat_coe x = _) ε v boolean_component_weight => (congrArg (· *ᵥ v) ((ring_hom_agreement_on_vanishing_elements _).trans (congrArg (·.map ofReal)
    ((ad_real_commutes_with_coe x).symm.trans (congrArg (ad D.L ℝ) e))))).trans (sZ b ε v boolean_component_weight)
  refine ⟨Y, inferInstance, Fintype.linearCombination ℝ w, Λ, ⟨_, z0⟩, matrix_int_cast, h_lambda_exists, fun t ht => ?_, ?_, fun x hx => ?_⟩
  · have k : ∀ σ : ℂ ≃+* ℂ, ((NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal).map (σ : ℂ →+* ℂ) =
        (NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal := fun σ => matrix_determined_by_eigenvector_action c fun ε v boolean_component_weight => by
      obtain ⟨v, rfl⟩ : ∃ u, v = (σ : ℂ →+* ℂ) ∘ u := ⟨σ.symm ∘ v, funext fun i => (σ.apply_symm_apply _).symm⟩
      let ε' : p_adic_condition Y := ⟨fun a => σ.symm (ε.1 (π σ a)), fun a => by rw [← map_pow, ε.2, map_neg]⟩
      rw [lie_algebra_consequence _ (sZ t ε _ boolean_component_weight), ← map_submodule_by_linear, lie_algebra_consequence _ (sZ t ε' v fun a => funext fun i => σ.injective ?_)]
      · refine funext fun i => (map_mul σ _ _).trans (congrArg (· * σ (v i)) ?_)
        rw [exp_sum, exp_sum, map_prod, ← (π σ).prod_comp fun a => exp (t a * ε.1 a)]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [exp_formula_for_cube_neg_self (ε.2 _), exp_formula_for_cube_neg_self (ε'.2 a)]
        simp only [ε', map_add, map_mul, map_sub, map_pow, map_one, RingEquiv.apply_symm_apply, (hK _).1 ((hΛ t).1 ht).1 σ a,
          (hK _).1 ((hΛ t).1 ht).2 σ a]
      · refine (congrFun (map_submodule_by_linear (σ : ℂ →+* ℂ) _ v) i).trans ?_
        rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, map_ad_map, show (σ : ℂ →+* ℂ) ∘ unit_conjugate (w a) = unit_conjugate (w (π σ a)) from funext (hπ σ a), ← data_bundle_almost_complex_lattice_automorphic.embed_right_real, boolean_component_weight]
        simp [ε']
    choose α hα using fun i j => galois_fixed_by_valuation_approximation a2 fun σ => congrFun (congrFun (k σ) i) j
    exact ⟨of α, Matrix.ext fun i j => ofReal_injective ((ofReal_ratCast _).trans (hα i j))⟩
  · obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := gen fun p : p_adic_condition Y × p_adic_condition Y => p.1.1 - p.2.1
    obtain ⟨b, k, m⟩ := iterated_shift_composition.exists_mem_open u1 double_submodule_via_product.nonempty
    obtain ⟨x, e⟩ := r2 b k
    refine ⟨x, coe_mem_real_span_iff.1 (e ▸ matrix_int_cast b), fun t α a => val_adjugate c (fun ε ε' s => ?_) (fun ε v boolean_component_weight => ⟨s2 b x e ε v boolean_component_weight, s1 t α a ε v boolean_component_weight⟩)
      (Algebra.self_mem_adjoin_singleton ℚ α)⟩
    rw [sub_eq_zero.1 (triple_product_of_t_minus_one_is_zero b m (ε, ε') (by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, s, sub_self, exp_zero]))]
  let V : nat_le_mul_class D.n := ⟨⟨⟨{x | ∃ b ∈ K, int_to_rat_coe x = Fintype.linearCombination ℝ w b}, fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', add_mem p p',
    by rw [coe_add_2, map_add, q, q']⟩⟩, 0, zero_mem _, (funext fun _ => Rat.cast_zero).trans (map_zero _).symm⟩,
    fun r x ⟨b, p, q⟩ => ⟨(r : ℝ) • b, mul_mem (h_integral_5 r) p, by rw [map_smul, ← q]; exact funext fun _ => Rat.cast_mul _ _⟩⟩
  obtain ⟨b, k, e⟩ := (sInf_le ⟨fun a ⟨b, _, q⟩ a' ⟨b', _, q'⟩ => coe_mem_real_span_iff.1 (by
    rw [← ad_real_mulVec_coe, q, q', trivial_action_on_orthogonal_complement h.2 _ (matrix_int_cast b) _ (matrix_int_cast b')]; exact zero_mem _), z0 ▸ (real_span_lie V).closed_of_finiteDimensional.closure_subset
      (map_mem_closure (LinearMap.continuous_of_finiteDimensional _) (iterated_shift_composition _) fun b k => (r2 b k).elim fun x e =>
        e ▸ coe_mem_real_span ⟨b, k, e⟩)⟩ : D.minimal_sub_object y ≤ V) hx
  obtain ⟨N, n1, shift_two⟩ := equivariant_integer_matrix_characterization a2 ((hK b).1 k)
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := gen fun (p : p_adic_condition Y × p_adic_condition Y) a' => ∑ a, N a a' * (p.1.1 a - p.2.1 a)
  refine ⟨(N.map (Int.cast : ℤ → ℝ)).mulVecLin, U, u1, double_submodule_via_product, fun t ht => ?_, fun t ht α a => ?_⟩
  · have := fun σ => cos_sin_preserved_under_linear_combination (n1 σ) ((hK _).1 ((hΛ t).1 ht).1 σ) ((hK _).1 ((hΛ t).1 ht).2 σ)
    exact (hΛ _).2 ⟨(hK _).2 fun σ a => (this σ a).1, (hK _).2 fun σ a => (this σ a).2⟩
  have s := fun ε ε' : p_adic_condition Y => exp_sum_factorization N t ε.1 ε'.1
  refine le_antisymm (val_adjugate c (fun ε ε' p => ?_) fun ε v boolean_component_weight => ⟨s2 b x e ε v boolean_component_weight, s1 _ α a ε v boolean_component_weight⟩)
    (val_adjugate c (fun ε ε' p => (shift_two ε ε').2 (congrFun (triple_product_of_t_minus_one_is_zero t ht (ε, ε') ?_))) fun ε v boolean_component_weight => ⟨s1 _ α a ε v boolean_component_weight, s2 b x e ε v boolean_component_weight⟩)
  · simp only [s ε ε', (shift_two ε ε').1 p, mul_zero, Finset.sum_const_zero, exp_zero, one_mul]
  · exact (mul_eq_right₀ (exp_ne_zero _)).1 ((s ε ε').symm.trans p)

theorem exp_scaled_by_y_in_closure (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (h : D.matrix_entrywise_bounded_analytic y) : (∀ x ∈ D.minimal_sub_object y, ∀ O ∈ 𝓝 (1 : sq_matrix D.n ℝ), ∃ α, bounded_by_iterated D α y x ∧ map_to_real_x α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (map_to_real_x '' {α | ∃ x ∈ D.minimal_sub_object y, grid_pair D α y x}) := by
  obtain ⟨-, Y, _, Z, Λ, ⟨t₀, z0⟩, matrix_int_cast, h_lambda_exists, r1, ⟨x₀, m, r2⟩, minimum_exponential_sum_implies_zero_derivative⟩ := tor a2 h
  have cF := (N.matrix_exponential_convergence.matrix_exp_properties_hold.2 D).1.comp Z.continuous_of_finiteDimensional
  refine ⟨fun x hx O o => ?_, fun s => ?_⟩
  · obtain ⟨N, U, u1, double_submodule_via_product, n, k⟩ := minimum_exponential_sum_implies_zero_derivative x hx
    obtain ⟨t, a, c, d⟩ := h_lambda_exists.exists_mem_open (isOpen_interior.inter u1) (double_submodule_via_product.inter_open_nonempty _ isOpen_interior
      ⟨0, mem_interior_iff_mem_nhds.2 ((cF.comp N.continuous_of_finiteDimensional).continuousAt.preimage_mem_nhds (t := O)
        (by simpa [ad_zero_simultaneous_diagonalization_lie] using o))⟩)
    obtain ⟨α, e⟩ := r1 _ (n t a)
    exact ⟨α, ⟨(exp_adjoint_gives_unit_and_fixes_y h (matrix_int_cast _) e).1, h, (exp_adjoint_gives_unit_and_fixes_y h (matrix_int_cast _) e).2, hx, k t d α e⟩, e ▸ (interior_subset c :)⟩
  · rw [show s • y = Z (s • t₀) by rw [map_smul, z0]]
    exact map_mem_closure (f := fun t => NormedSpace.exp (ad D.L ℝ (Z t))) cF (h_lambda_exists _) fun t a => (r1 t a).imp fun α e =>
      ⟨⟨x₀, m, (exp_adjoint_gives_unit_and_fixes_y h (matrix_int_cast _) e).1, (exp_adjoint_gives_unit_and_fixes_y h (matrix_int_cast _) e).2, r2 t α e⟩, e⟩

section
variable {g g' : sq_matrix D.n ℚ}
theorem unit_mul_inv_eq_one_galois_eigenvalue_adjoint_action (h : degree_bound_transfer D g) : g * g⁻¹ = 1 := by
  exact mul_nonsing_inv g (Ne.isUnit fun z => (iff_bijective_x.1 h.1).1.1.ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero])))
theorem is_unit_inverse (h : degree_bound_transfer D g) : degree_bound_transfer D g⁻¹ := by
  have e := unit_mul_inv_eq_one_galois_eigenvalue_adjoint_action h
  have e' := (rat_det_mul _ _).symm.trans ((congrArg map_to_real_x e).trans coe_matrix_one)
  refine ⟨iff_bijective_x.2 ⟨⟨isUnit_det_of_left_inverse e', parabolic_automorphism_structure.action_preserves_membership (iff_bijective_x.1 h.1).1.2 e'⟩, fun y hy => ?_⟩, fun x k => ?_⟩
  · obtain ⟨x, m, rfl⟩ := (equiv_implies_bijective_and_image_containment h.1).2 hy
    rwa [mulVec_mulVec, mul_eq_one_comm.1 e', one_mulVec]
  · conv_lhs => rw [← h.2 x k, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
theorem character_mul_homomorphism (h : degree_bound_transfer D g) (h' : degree_bound_transfer D g') : degree_bound_transfer D (g * g') := by
  obtain ⟨⟨a, b⟩, c⟩ := iff_bijective_x.1 h.1
  obtain ⟨⟨a', b'⟩, c'⟩ := iff_bijective_x.1 h'.1
  exact ⟨iff_bijective_x.2 (rat_det_mul g g' ▸ ⟨⟨det_mul (map_to_real_x g) _ ▸ a.mul a', parabolic_automorphism_structure.mul b b'⟩, fun y m => mulVec_mulVec y _ (map_to_real_x g') ▸ c _ (c' y m)⟩),
    fun x k => by rw [← mulVec_mulVec, h'.2 x k, h.2 x k]⟩
theorem conjugation_preserves_relation_galois_eigenvalue_adjoint_action (h : degree_bound_transfer D g) {x : vec_2 D.n ℚ} (k : bounded_by_iterated D g' y x) : bounded_by_iterated D (g * g' * g⁻¹) (map_to_real_x g *ᵥ y) (g *ᵥ x) := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := k
  have e := unit_mul_inv_eq_one_galois_eigenvalue_adjoint_action h
  have e' := mul_eq_one_comm.1 e
  have m := (f_property D D g _ y h.1 (strong_implies_weak_condition (projection_satisfies_relation matrix_left_inverse.1))).2.2.2.1
  refine ⟨character_mul_homomorphism (character_mul_homomorphism h matrix_right_inverse) (is_unit_inverse h), ⟨h.1.2.2.2 y matrix_left_inverse.1, Submodule.span_eq_bot.2 ?_⟩, by
    rw [mulVec_mulVec, ← rat_det_mul, mul_assoc, e', mul_one, rat_det_mul, ← mulVec_mulVec, unit_shift_lemma], m ▸ ⟨x, pair_four_eq_neg_2, rfl⟩, ?_⟩
  · rw [m]
    rintro _ ⟨_, ⟨a, p, rfl⟩, _, ⟨b, q, rfl⟩, rfl⟩
    exact (parabolic_automorphism_structure.commutator_x h.1.2.2.1 a b).symm.trans (by rw [Submodule.span_eq_bot.1 matrix_left_inverse.2 _ ⟨a, p, b, q, rfl⟩, mulVec_zero])
  · let φ := AlgHom.ofLinearMap (LinearMap.mulLeftRight ℚ (g, g⁻¹)) ((congrArg (· * g⁻¹) (mul_one g)).trans e) fun a b => by
      simp only [LinearMap.mulLeftRight_apply]
      linear_combination (norm := noncomm_ring) -(g * a * e' * b * g⁻¹)
    rw [parabolic_automorphism_structure.ad_linear_expansion h.1.2.2.1 e]
    exact (φ.map_adjoin_singleton _).symm.trans ((congrArg (Subalgebra.map φ) K_difference_in_span).trans (φ.map_adjoin_singleton _))
end

theorem tangent_space_def (h : y ∈ D.X) {W : Submodule ℝ (vec_2 D.n ℝ)} (e : ∀ᶠ x in 𝓝[D.X] y, x - y ∈ W) : D.pp y ≤ W := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨f, f1, f2⟩ := strict_fderiv_exp_composition_simultaneous_diagonalization_lie (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) 0 y
  simp only [zero_mulVec, add_zero, zero_add] at f1 f2
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have t : Tendsto (fun v => NormedSpace.exp (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ v) *ᵥ y) (𝓝 0) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using f2.continuousAt.tendsto, .of_forall fun v => exp_ad_preserves_set v h⟩
  have := (l.toContinuousLinearMap.hasFDerivAt.comp 0 f2.hasFDerivAt).unique ((hasFDerivAt_const (l y) 0).congr_of_eventuallyEq
    ((t.eventually e).mono fun v k => sub_eq_zero.1 ((map_sub l _ _).symm.trans ((Submodule.mem_dualAnnihilator l).1 hl _ k))))
  rw [mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie, map_neg, ad_eq_linear_map, ← f1, neg_eq_zero]
  exact congrArg (· w) this
theorem mem_ball_self_2 (h : y ∈ D.X) {U : nat_le_mul_class D.n} (s : D.Sub U) (p : D.pp y ≤ real_span_lie U) : y ∈ real_span_lie U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl => ?_
  have u := (M_nonsingular (R := ℝ) D.mem).isUnit
  obtain ⟨z, hz⟩ : ∃ z, ∀ v, l v = v ⬝ᵥ transpose_relation D.L ℝ *ᵥ z := ⟨(transpose_relation D.L ℝ)⁻¹ *ᵥ fun i => l (Pi.single i 1), fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul l _ _⟩
  have k : transpose_relation D.L ℝ * (ad D.L ℝ y * ad D.L ℝ z * ad D.L ℝ y) = transpose_relation D.L ℝ * 0 := matrix_bilinear_form_injective fun a b => by
    have := (Submodule.mem_dualAnnihilator l).1 hl _ (sub_implies_lie_sub s _ (p ⟨b, rfl⟩) _ (p ⟨a, rfl⟩))
    change l (ad D.L ℝ (ad D.L ℝ y *ᵥ b) *ᵥ ad D.L ℝ y *ᵥ a) = 0 at this
    rw [hz, ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie _ z, ad_skew_orthogonality] at this
    simpa [← mulVec_mulVec, mulVec_neg] using this
  replace k := congrArg (fun M => (ad D.L ℝ y * M).trace) (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel k)
  simp only [mul_zero, trace_zero] at k
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← pow_three', (X_mem_domain_of_L h).1, neg_mul, trace_neg, neg_eq_zero] at k
  rw [hz, ad_trace_bilinear_form, k]

theorem group_action_closure_from_field_properties (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (lv : F.theta_abelian_variety_heights) (field_descent_valuation_3 : F.field_descent_valuation) (field_special_element_in_closure : F.special_element_in_closure) (c2 : F.main_rank_bound) : group_action_closure_axioms := by
  refine fun D => ⟨fun y h => ⟨(tor a2 h).1, exp_scaled_by_y_in_closure a2 h⟩, fun g h => ⟨is_unit_inverse h, iff_bijective_x.1 h.1, fun _ => character_mul_homomorphism h,
    fun _ _ _ => conjugation_preserves_relation_galois_eigenvalue_adjoint_action h⟩, fun γ m => ?_, fun c h Z m => ?_, fun U t e c h => ?_⟩
  · have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
    have a := (((lv D 3).1 γ).1 m).1
    obtain ⟨U, -, t, e⟩ := (field_descent_valuation_3 D ⊤ _).1 ⟨y0_in_domain_X, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
    replace e : D.shifted_set U D.y₀ = D.X := e.trans (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_real_span_top)
    refine ⟨(lv D 3).2 γ a, fun x k => (c2 D U _ γ m t (e ▸ a.2)).2 x (mem_iff_ad_zero.2 fun u hu => ?_)⟩
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
    exact ((field_descent_valuation_3 D U _).2 t).2.2 _ _ (strong_implies_weak_condition ⟨y0_in_domain_X, equiv_extension_pointwise_iff.1, equiv_extension_pointwise_iff.2 _ (k _ y0_in_domain_X)⟩)
      (fun v b => ⟨b.1, sub_mem (equiv_extension_pointwise_iff.2 _ (k _ b.1)) (equiv_extension_pointwise_iff.2 _ (k _ y0_in_domain_X))⟩) hu
  · have sp : geodesic_trace_ball_properties.density_of_submonoid_orbit := fun D y h => closure_mono (Set.image_mono fun _ k => k.elim fun _ k => k.2.1) ((exp_scaled_by_y_in_closure a2 h).2 _)
    have := map_mem_closure₂ (f := fun a b : sq_matrix D.n ℝ => a * b) (u := map_to_real_x '' {g | degree_bound_transfer D g}) continuous_mul (geodesic_trace_ball_properties.limit_point_in_closure_of_image h sp)
      (geodesic_trace_ball_properties.limit_point_in_closure_of_image (exp_ad_preserves_set ((-2⁻¹ : ℝ) • Z) h) sp) (by
        rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
        exact ⟨_, character_mul_homomorphism p q, rat_det_mul a b⟩)
    beta_reduce at this
    rwa [(geodesic_trace_ball_properties.geodesic_direction_scalar_closed ((pp_membership_iff (X_mem_domain_of_L h)).1 m) _).e_is_idempotent (X_mem_domain_of_L h) rfl, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_negation_simultaneous_diagonalization_lie,
      ← ad_additive_adjoint_structure_constants, ← neg_smul, ← add_smul, show (- -2⁻¹ + - -2⁻¹ : ℝ) = 1 by norm_num, one_smul] at this
  · have w : ∀ x ∈ D.X, x - D.y₀ ∈ real_span_lie U := fun x m => (e.ge m).2
    refine ⟨sInf_le ⟨t.1.2.1, mem_ball_self_2 h t.1.2.1 (tangent_space_def h (eventually_mem_nhdsWithin.mono fun x m =>
      sub_sub_sub_cancel_right x c D.y₀ ▸ sub_mem (w x m) (w c h)))⟩, fun S s V v k => ?_⟩
    obtain ⟨O, o, m, le⟩ := mem_nhdsWithin.1 s
    have r : ∀ x ∈ D.X ∩ O, x ∈ real_span_lie V := fun x b => (real_span_lie V).closed_of_finiteDimensional.closure_subset_iff.2
      (fun y q => real_span_mono.2 (k y (le ⟨q.1, q.2.2.1⟩) q.2.2) (projection_satisfies_relation q.2.2.1).2.2)
      (o.inter_closure ⟨b.2, (field_special_element_in_closure D).2.2 ⊤ x ⟨b.1, fun _ _ _ _ => trivial, mem_real_span_top⟩⟩)
    exact (((field_descent_valuation_3 D U _).2 t).1 c (e.ge h)).2 V v (inf_le_right.trans (tangent_space_def h (mem_of_superset
      (inter_mem_nhdsWithin _ (o.mem_nhds m)) fun x b => sub_mem (r x b) (r c ⟨h, m⟩))))

end almost_complex_lattice_automorphic.galois_descent_framework.galois_eigenvalue_adjoint_action
