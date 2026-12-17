import Proofs.galois_descent_twist_analytic
import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L
open NormedSpace (exp)
variable {D : flatness_data} {e : sq_matrix D.n ℝ} {u v : vec_2 D.n ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem eval_composed_with_w_is_zero {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ δ) 0 :=
  (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const δ 0)).congr_deriv (by simp)
open scoped Matrix.Norms.Operator in
theorem standard_derivative_on_ratfunc {n : ℕ} (A : sq_matrix n ℝ) (x : vec_2 n ℝ) (l : vec_2 n ℝ →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => l (exp (t • A) *ᵥ x)) (l (A *ᵥ x)) 0 := eval_composed_with_w_is_zero A (l ∘ₗ toLin'.toLinearMap.flip x)
end

variable (D) in
abbrev aux_mvpoly_construction : Submodule ℝ (vec_2 D.n ℝ) := Submodule.span ℝ D.X
variable (D) in
def is_annihilated_by_ad (v : vec_2 D.n ℝ) : Prop := ∀ y ∈ D.X, ad D.L ℝ y *ᵥ v = 0
theorem y0_in_X_adjoint_action_invariant_subspace : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem composition_bound {g g' : sq_matrix D.n ℝ} (a : equivariant_matrix D.L g) (i : g * g' = 1) (h : u ∈ D.X) (k : g *ᵥ u ∈ D.X) (ratio_le_sum_cross : v ∈ D.X) : g *ᵥ v ∈ D.X :=
  (on_X_is_X k).le ((isPreconnected_connectedComponentIn.image (g *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn ⟨u, h, rfl⟩
      (by rintro _ ⟨w, m, rfl⟩; exact a.matrix_factorization_consequence i (X_mem_domain_of_L m)) ⟨v, ratio_le_sum_cross, rfl⟩)
theorem invariant_subspace_under_lie_action (Z : vec_2 D.n ℝ) (h : v ∈ aux_mvpoly_construction D) : ad D.L ℝ Z *ᵥ v ∈ aux_mvpoly_construction D :=
  (Submodule.span_le (p := (aux_mvpoly_construction D).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y hy =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (aux_mvpoly_construction D) _).1 fun l hl => (standard_derivative_on_ratfunc _ y l).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun t => (Submodule.mem_dualAnnihilator l).1 hl _
        (Submodule.subset_span (by rw [← ad_smul_rational_to_real_matrix_lie_algebra]; exact exp_ad_preserves_set _ hy))))) h
theorem ad_action_by_element_preserves_subspace (Z : vec_2 D.n ℝ) (h : v ∈ aux_mvpoly_construction D) : ad D.L ℝ v *ᵥ Z ∈ aux_mvpoly_construction D := by rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (invariant_subspace_under_lie_action Z h)
theorem is_annihilated_by_ad.aux_mvpoly_construction (h : is_annihilated_by_ad D v) (hu : u ∈ aux_mvpoly_construction D) : ad D.L ℝ v *ᵥ u = 0 :=
  (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ v).mulVecLin)).2
    (fun y hy => show ad D.L ℝ v *ᵥ y = 0 by rw [ad_antisymmetric_simultaneous_diagonalization_lie, h y hy, neg_zero]) hu
theorem is_annihilated_by_ad.single_element (h : is_annihilated_by_ad D v) (Z : vec_2 D.n ℝ) : is_annihilated_by_ad D (ad D.L ℝ Z *ᵥ v) := fun y hy => by
  rw [to_matrix, h y hy, mulVec_zero, add_zero, ad_antisymmetric_simultaneous_diagonalization_lie, h.aux_mvpoly_construction (ad_action_by_element_preserves_subspace Z (Submodule.subset_span hy)), neg_zero]
theorem is_annihilated_by_ad.zero_2 (h : is_annihilated_by_ad D v) (k : v ⬝ᵥ kernel_span_preserved D.L ℝ *ᵥ v = 0) : v = 0 := by_contra fun z =>
  ((posDef_simultaneous_diagonalization_lie D.mem).dotProduct_mulVec_pos z).ne' (by
    rw [neg_j_times_tau, neg_mulVec, ← mulVec_mulVec, left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h _ y0_in_X_adjoint_action_invariant_subspace,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, k, neg_zero])
theorem and_subspace_intersection_trivial (h : is_annihilated_by_ad D v) (k : v ∈ aux_mvpoly_construction D) : v = 0 := h.zero_2 (by
  rw [ad_trace_bilinear_form, show ad D.L ℝ v * ad D.L ℝ v = 0 from mulVec_injective (funext fun z => by
    rw [← mulVec_mulVec, h.aux_mvpoly_construction (ad_action_by_element_preserves_subspace z k), zero_mulVec]), trace_zero])
theorem ex (D : flatness_data) : ∃ e, idempotent_projection D e := by
  have o : ∀ w ∈ (toBilin' (kernel_span_preserved D.L ℝ)).orthogonal (aux_mvpoly_construction D), is_annihilated_by_ad D w := fun w h y hy =>
    eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) (dotProduct_eq_zero_iff.1 fun z => by
      rw [dotProduct_comm, ← neg_eq_zero, ← ad_skew_orthogonality, ← toBilin'_apply']
      exact h _ (ad_action_by_element_preserves_subspace z (Submodule.subset_span hy)))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (kernel_span_preserved D.L ℝ)) (W := aux_mvpoly_construction D) fun a b h => by
    rwa [toBilin'_apply', bilinear_form_symmetric_ad, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => and_subspace_intersection_trivial (o v b) a)
  refine ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c (aux_mvpoly_construction D).subtype 0), fun y hy => (LinearMap.toMatrix'_mulVec _ _).trans
    (LinearMap.ofIsCompl_apply_left c ⟨y, Submodule.subset_span hy⟩), fun v => ?_⟩
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  rw [LinearMap.toMatrix'_mulVec, map_add, LinearMap.ofIsCompl_apply_left c ⟨a, p⟩, LinearMap.ofIsCompl_apply_right c ⟨b, q⟩]
  simpa using ⟨p, o b q⟩

section
variable {R : Type} [Field R] [CharZero R] {S T : sq_matrix D.n R}
variable (D) in
def number_field_discriminant_height_bounds (T : sq_matrix D.n R) : Prop := ∀ x, ad D.L R x * T = T * ad D.L R x
theorem number_field_discriminant_height_bounds.ad (b : number_field_discriminant_height_bounds D T) (x : vec_2 D.n R) : ad D.L R (T *ᵥ x) = T * ad D.L R x := mulVec_injective (funext fun z => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, b, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie z, mulVec_neg, neg_neg, mulVec_mulVec])
theorem number_field_discriminant_height_bounds.independent_family_Z (a : number_field_discriminant_height_bounds D S) (b : number_field_discriminant_height_bounds D T) : S * T = T * S := mulVec_injective (funext fun x => ad_injective_simultaneous_diagonalization_lie D.mem (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, a.ad (T *ᵥ x), b.ad (S *ᵥ x), a.ad, ← a (T *ᵥ x), b.ad, mul_assoc, a]))
theorem number_field_discriminant_height_bounds.kernel_span_preserved (b : number_field_discriminant_height_bounds D T) : Tᵀ * kernel_span_preserved D.L R = kernel_span_preserved D.L R * T := mv_mv_eval_injective fun p q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec p, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, b.ad, b.ad, ← mul_assoc, b]
theorem number_field_discriminant_height_bounds.map (b : number_field_discriminant_height_bounds D T) {R' : Type} [Field R'] (φ : R →+* R') : number_field_discriminant_height_bounds D (T.map φ) := fun x => by
  have c : ∀ i, (D.L.c i).map (Int.cast : ℤ → R') * T.map φ = T.map φ * (D.L.c i).map (Int.cast : ℤ → R') := fun i => by
    have k : (D.L.c i).map (Int.cast : ℤ → R') = (almost_complex_lattice_automorphic.ad D.L R (Pi.single i 1)).map φ := by
      ext p q; simp [almost_complex_lattice_automorphic.ad, Pi.single_apply]
    rw [k, ← Matrix.map_mul, b, Matrix.map_mul]
  simp only [almost_complex_lattice_automorphic.ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, c]
end

theorem trace_congruence_mod_N {n : ℕ} {Q m m' : sq_matrix n ℝ} (h : Q.PosDef) (s : mᵀ * Q = Q * m') (t : (m * m').trace = 0) : m = 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := q_selfadjoint_factorization h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have it : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have k : (P' * m * P)ᴴ = P' * m' * P := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * mᵀ * P'ᵀ * i' + it * P' * m' * P
  have z : P' * m * P = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [k, show P' * m * P * (P' * m' * P) = P' * (m * m') * P by
      linear_combination (norm := noncomm_ring) P' * m * i * m' * P, trace_mul_cycle, i, one_mul, t])
  linear_combination (norm := noncomm_ring) P * z * P' - i * m * P * P' - m * i

variable (h : idempotent_projection D e)
include h
theorem val (a : u ∈ aux_mvpoly_construction D) (b : is_annihilated_by_ad D (v - u)) : e *ᵥ v = u := sub_eq_zero.1 (and_subspace_intersection_trivial (fun y hy => by
  rw [show e *ᵥ v - u = v - u - (v - e *ᵥ v) by abel, mulVec_sub, b y hy, (h.2 v).2 y hy, sub_zero]) (sub_mem (h.2 v).1 a))
theorem independent_family_Z {T : sq_matrix D.n ℝ} (a : ∀ u ∈ aux_mvpoly_construction D, T *ᵥ u ∈ aux_mvpoly_construction D) (b : ∀ v, is_annihilated_by_ad D v → is_annihilated_by_ad D (T *ᵥ v)) : T * e = e * T :=
  mulVec_injective (funext fun v => (mulVec_mulVec _ _ _).symm.trans ((val h (a _ (h.2 v).1) (by
    rw [← mulVec_sub]; exact b _ (h.2 v).2)).symm.trans (mulVec_mulVec v e T)))
theorem state_constructor : number_field_discriminant_height_bounds D e := fun Z => independent_family_Z h (fun _ => invariant_subspace_under_lie_action Z) fun _ k => k.single_element Z
theorem c_smul_formula : e * e = e := mulVec_injective (funext fun v => (mulVec_mulVec v e e).symm.trans
  (val h (h.2 v).1 fun y _ => by rw [sub_self, mulVec_zero]))
theorem adjoin_algebraic_of_algebraically_independent (h_fixed_field_alg : fixed_field_is_algebraic) (i j : Fin D.n) : IsAlgebraic ℚ (e i j) := by
  have t : Tendsto (fun σ : ℂ ≃+* ℂ => e.map (σ.toRingHom.comp ofRealHom)) galois_topology_filter (𝓝 (e.map ofRealHom)) :=
    tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => tendsto_inf_right (tendsto_iInf' (e p q : ℂ) tendsto_comap)
  refine (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).1 (h_fixed_field_alg _ (((((continuous_const (y := 1)).sub
    ((continuous_id.sub (continuous_const (y := e.map ofRealHom))).pow 2)).matrix_det.tendsto _).comp t).eventually_ne
      (show _ ≠ (0 : ℂ) by simp) |>.mono fun σ d => ?_))
  have s : ∀ φ : ℝ →+* ℂ, e.map φ * e.map φ = e.map φ := fun φ => by rw [← Matrix.map_mul, c_smul_formula h]
  have c := ((state_constructor h).map (σ.toRingHom.comp ofRealHom)).independent_family_Z ((state_constructor h).map ofRealHom)
  have hA := s (σ.toRingHom.comp ofRealHom)
  have hE := s ofRealHom
  refine congrFun (congrFun (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit d)).mul_right_eq_zero.1
    (show (1 - (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) ^ 2) *
      (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) = 0 from ?_))) i) j
  generalize e.map (σ.toRingHom.comp ofRealHom) = A at c hA ⊢
  generalize e.map ofRealHom = E at c hE ⊢
  linear_combination (norm := noncomm_ring) c - hA * A - hA + hA * E + hA * E - A * c - A * hE + E * hA - hE * A - hE * A -
    E * c + hE * E + hE
theorem addition_is_invariant {g : sq_matrix D.n ℝ} (a : height_growth_analytic.uniformly_expressible_family D g) : g * e = e * g := by
  have i := mul_nonsing_inv g a.1.1
  refine independent_family_Z h (fun u k => (Submodule.span_le (p := (aux_mvpoly_construction D).comap g.mulVecLin)).2
    (fun y hy => Submodule.subset_span (a.2 y hy)) k) fun v k y hy => ?_
  have := equivariant_matrix.single_element a.1.2 (g⁻¹ *ᵥ y) v
  rwa [k _ (composition_bound (equivariant_matrix.inv_2 a.1.2 i) (mul_eq_one_comm.1 i) (a.2 _ hy) (by
    rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]) hy), mulVec_zero, mulVec_mulVec y, i, one_mulVec, eq_comm] at this
theorem kernel_trivial_on_subspace {U : rational_submodule D.n} (t : D.stewart_theorem_identity U D.y₀) {x : vec_2 D.n ℚ} (m : x ∈ U) (z : e *ᵥ int_to_rat_coe x = 0) : x = 0 := by
  have k : ∀ c, kernel_span_preserved D.L ℝ *ᵥ int_to_rat_coe c = int_to_rat_coe (kernel_span_preserved D.L ℚ *ᵥ c) := fun c => funext fun i => by simp [int_to_rat_coe, kernel_span_preserved, mulVec, dotProduct]
  have cast_to_complex : is_annihilated_by_ad D (int_to_rat_coe x) := fun y hy => by simpa only [z, sub_zero] using (h.2 (int_to_rat_coe x)).2 y hy
  let V : rational_submodule D.n :=
    { carrier := {a | ∀ c, is_annihilated_by_ad D (int_to_rat_coe c) → a ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ c = 0}
      add_mem' := fun a b c p => by rw [add_dotProduct, a c p, b c p, add_zero]
      zero_mem' := fun c _ => zero_dotProduct _
      smul_mem' := fun r a b c p => by rw [smul_dotProduct, b c p, smul_zero] }
  have := t.2 V (fun a _ b q c p => by rw [ad_skew_orthogonality, q _ (by rw [← ad_real_mulVec_coe]; exact p.single_element _), neg_zero]) (by
    rintro _ ⟨-, w, rfl⟩
    refine toR_mem_span_toR.2 fun φ c p => ?_
    have := congrArg φ (ad_skew_orthogonality (L := D.L) D.y₀ w (int_to_rat_coe c))
    rw [p _ y0_in_X_adjoint_action_invariant_subspace, mulVec_zero, dotProduct_zero, neg_zero, map_zero, k, dotProduct, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by
      rw [int_to_rat_coe, mul_comm _ (_ : ℝ), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]; rfl).trans this) m x cast_to_complex
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (cast_to_complex.zero_2 (by
    rw [k]; simpa [int_to_rat_coe, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) this)) i)
theorem Q_to_B {a : sq_matrix D.n ℝ} (m : a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X))
    (t : ∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) : e * a = 0 := by
  obtain ⟨b, p, q⟩ : ∃ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), aᵀ * neg_j_times_tau D.L D.y₀ = neg_j_times_tau D.L D.y₀ * b := by
    clear t
    induction m using Algebra.adjoin_induction with
    | mem _ m =>
      obtain ⟨y, hy, rfl⟩ := m
      refine ⟨-ad D.L ℝ (left_mult_conjugation D.L D.y₀ *ᵥ y), neg_mem ((Submodule.span_le (p := (Subalgebra.toSubmodule
        (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (polar_linear_map D.L ℝ))).2 (fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩) ?_), ?_⟩
      · rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem (Submodule.subset_span hy) (Submodule.smul_mem _ _ (ad_action_by_element_preserves_subspace _ (Submodule.subset_span y0_in_X_adjoint_action_invariant_subspace)))
      · rw [neg_j_times_tau, neg_mul_neg, mul_assoc, left_mult_matrix_is_invertible D.mem.1, tower_monotonicity_hilbert_irreducibility_nullstellensatz D.mem, mul_neg, ← mul_assoc, ad_transpose_anti_commute, neg_mul, neg_neg, mul_assoc]
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨b + c, add_mem p.1 q.1, by
        rw [transpose_add, add_mul, mul_add, p.2, q.2]⟩
    | mul _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨c * b, mul_mem q.1 p.1, by
        rw [transpose_mul, mul_assoc, p.2, ← mul_assoc, q.2, mul_assoc]⟩
  refine trace_congruence_mod_N (m' := b * e) (posDef_simultaneous_diagonalization_lie D.mem) ?_ ?_
  · rw [transpose_mul, mul_assoc, ← mul_assoc _ b, ← q, mul_assoc, neg_j_times_tau, mul_neg, ← mul_assoc eᵀ, (state_constructor h).kernel_span_preserved, neg_mul, mul_assoc,
      mul_assoc, left_mult_conjugation, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, (Commute.pow_left (state_constructor h _) 2).eq]
  · rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, c_smul_formula h, t b p]
omit h
theorem poly_range_in_domain (h_fixed_field_alg : fixed_field_is_algebraic) : eventually_periodic_derivation_conductor_valuation := fun D => (ex D).imp fun _ h =>
  ⟨h, adjoin_algebraic_of_algebraically_independent h h_fixed_field_alg, fun _ => addition_is_invariant h, fun _ t _ => ⟨fun _ => kernel_trivial_on_subspace h t, fun _ => Q_to_B h⟩⟩

end almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace
