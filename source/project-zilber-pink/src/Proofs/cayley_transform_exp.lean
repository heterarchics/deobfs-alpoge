import Proofs.eigenbasis_weight_decomposition
import Proofs.valuation_ring_lift
import Proofs.scaled_homomorphism_action
import Proofs.holomorphic_domain_equivalence
import Proofs.distinguished_set_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.p_adic_quotient_completion
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data
open NormedSpace (exp)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸))
include cl
theorem canonical_cone_element {c : ℝ → 𝔸} {X : 𝔸} (d : HasDerivAt c X 0) (e : c 0 = exp 0) (m : ∀ᶠ t in 𝓝 0, c t ∈ C) : exp X ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  have t := (tendsto_nat_floor_div_atTop.comp tendsto_inv_nhdsGT_zero).smul k
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [(m.and ((e ▸ d.continuousAt.tendsto).eventually h.eventually_right_inverse)).filter_mono nhdsWithin_le_nhds,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul, a.2]
  exact pow_mem a.1 _
theorem exp_double_in_closed_set {A : 𝔸} (m : ∀ᶠ t : ℝ in 𝓝 0, Ring.inverse (1 - t • A) * (1 + t • A) ∈ C) : exp (A + A) ∈ C := by
  have a := (hasDerivAt_id (0 : ℝ)).smul_const A
  have b := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : 𝔸ˣ)).comp_hasDerivAt_of_eq 0 (a.const_sub 1) (by simp)
  exact canonical_cone_element cl (by simpa using b.fun_mul (a.const_add 1)) (by simp) m
end

section
variable {n : ℕ} {L : structure_alt_jac n} {R S : Type} [CommRing R] [CommRing S] {A : sq_matrix n R}
def cayley_transform_cayley_transform_exponential (A : sq_matrix n R) : sq_matrix n R := (1 - A)⁻¹ * (1 + A)
variable (L R) in
def triple_product_vanishes_cayley_transform_exponential : Prop := ∀ x u v, ad L R x *ᵥ ad L R (ad L R x *ᵥ u) *ᵥ ad L R x *ᵥ v = 0
theorem good_filter (τ : R →+* S) (v : vec_2 n R) : ad L S (τ ∘ v) = (ad L R v).map τ := by ext; simp [ad, Matrix.sum_apply]
theorem triple_product_vanishes_cayley_transform_exponential.bounded_of_succ (h : triple_product_vanishes_cayley_transform_exponential L S) (τ : R →+* S) (i : Function.Injective τ) : triple_product_vanishes_cayley_transform_exponential L R := fun x u v => funext fun k => i (by
  have m : ∀ a b : vec_2 n R, ad L S (τ ∘ a) *ᵥ (τ ∘ b) = τ ∘ (ad L R a *ᵥ b) := fun a b => funext fun k => by
    rw [good_filter]; exact (τ.map_mulVec _ _ k).symm
  have := congrFun (h (τ ∘ x) (τ ∘ u) (τ ∘ v)) k
  simp only [m] at this
  exact this.trans (map_zero τ).symm)
theorem cayley_transform_right_inverse (u : IsUnit (1 - A).det) : (1 - A) * cayley_transform_cayley_transform_exponential A = 1 + A := mul_nonsing_inv_cancel_left _ _ u
theorem cayley_transform_left_cancellation (u : IsUnit (1 - A).det) {B C : sq_matrix n R} (h : (1 - A) * B = (1 - A) * C) : B = C :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel h
theorem cayley_transform_inverse_of_neg (u : IsUnit (1 - A).det) (u' : IsUnit (1 - -A).det) : cayley_transform_cayley_transform_exponential A * cayley_transform_cayley_transform_exponential (-A) = 1 := cayley_transform_left_cancellation u (by
  rw [← mul_assoc, cayley_transform_right_inverse u, ← sub_neg_eq_add, cayley_transform_right_inverse u', mul_one, sub_eq_add_neg])
theorem cayley_inverse_commute (u : IsUnit (1 - A).det) {B : sq_matrix n R} (h : B * A = A * B) : cayley_transform_cayley_transform_exponential A * B = B * cayley_transform_cayley_transform_exponential A := cayley_transform_left_cancellation u (by
  rw [← mul_assoc, cayley_transform_right_inverse u, ← mul_assoc, show (1 - A) * B = B * (1 - A) by rw [sub_mul, mul_sub, h, one_mul, mul_one],
    mul_assoc, cayley_transform_right_inverse u, add_mul, mul_add, h, one_mul, mul_one])
theorem det_one_minus_A_map (τ : R →+* S) : (1 - A.map τ).det = τ (1 - A).det := by rw [τ.map_det, map_sub, map_one]; rfl
theorem cayley_transform_map (u : IsUnit (1 - A).det) (τ : R →+* S) : (cayley_transform_cayley_transform_exponential A).map τ = cayley_transform_cayley_transform_exponential (A.map τ) := by
  have u' : IsUnit (1 - A.map τ).det := det_one_minus_A_map τ ▸ u.map τ
  have := congrArg τ.mapMatrix (cayley_transform_right_inverse u)
  rw [map_mul, map_sub, map_add, map_one] at this
  exact cayley_transform_left_cancellation u' (this.trans (cayley_transform_right_inverse u').symm)
theorem inverse_implies_property (h : triple_product_vanishes_cayley_transform_exponential L R) {x : vec_2 n R} (u : IsUnit (1 - ad L R x).det) : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (cayley_transform_cayley_transform_exponential (ad L R x)) := fun a => by
  have s : ∀ a, ∃ b, a = (1 - ad L R x) *ᵥ b := fun a => ⟨(1 - ad L R x)⁻¹ *ᵥ a, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  have r : cayley_transform_cayley_transform_exponential (ad L R x) * (1 - ad L R x) = 1 + ad L R x := (cayley_inverse_commute u (by noncomm_ring)).trans (cayley_transform_right_inverse u)
  refine cayley_transform_left_cancellation u (ext_iff_mulVec.2 fun b => ?_)
  obtain ⟨a, rfl⟩ := s a
  obtain ⟨b, rfl⟩ := s b
  rw [← mul_assoc, cayley_transform_right_inverse u, mulVec_mulVec a, r, ← mul_assoc, mulVec_mulVec b (_ * _ * _), mul_assoc (_ * _), r]
  simp only [← mulVec_mulVec, sub_mulVec, add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants, ad_subtractive_simultaneous_diagonalization_lie, mulVec_add, mulVec_sub, h x a b]
  rw [twisted_discriminant x a b]
  abel
end

theorem cayley_transform_continuous_at_cayley_transform_exponential {n : ℕ} {A : sq_matrix n ℝ} (u : IsUnit (1 - A).det) : ContinuousAt cayley_transform_cayley_transform_exponential A :=
  ((continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt u.unit)).comp (f := fun A => 1 - A) (by fun_prop)).mul (by fun_prop)

open scoped Matrix.Norms.Operator in
theorem exp_in_closed_submonoid {n : ℕ} {C : Submonoid (sq_matrix n ℝ)} (cl : IsClosed (C : Set (sq_matrix n ℝ))) {A : sq_matrix n ℝ}
    (m : ∀ᶠ t : ℝ in 𝓝 0, cayley_transform_cayley_transform_exponential (t • A) ∈ C) : exp (A + A) ∈ C := exp_double_in_closed_set cl (by simpa only [cayley_transform_cayley_transform_exponential, nonsing_inv_eq_ringInverse] using m)

theorem exp_ad_in_closure (gp : matrix_determinant_diophantine_approximation.gl_n_over_l) {D : data_bundle_almost_complex_lattice_automorphic} (h : triple_product_vanishes_cayley_transform_exponential D.L ℂ) (S : Submonoid (sq_matrix D.n ℝ)) (hS : ∀ x d, IsUnit (1 - ad D.L ℚ x).det →
    matrix_degree_bounded.multiplier_structure D D d (cayley_transform_cayley_transform_exponential (ad D.L ℚ x)) → (cayley_transform_cayley_transform_exponential (ad D.L ℚ x)).map (Rat.castHom ℝ) ∈ S) (v : vec_2 D.n ℝ) :
    exp (ad D.L ℝ v) ∈ closure (S : Set (sq_matrix D.n ℝ)) := by
  have hr := h.bounded_of_succ Complex.ofRealHom Complex.ofReal_injective
  have hq := hr.bounded_of_succ (Rat.castHom ℝ) Rat.cast_injective
  have c : Continuous (ad D.L ℝ) := (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional
  have star_pair_index : ∀ {p : vec_2 D.n ℝ → Prop}, (∀ᶠ x in 𝓝 0, p x) → ∀ᶠ x in 𝓝 0, p x ∧ p (-x) := fun e =>
    e.and ((continuous_neg.tendsto' 0 0 neg_zero).eventually e)
  have e1 : ∀ᶠ x in 𝓝 0, IsUnit (1 - ad D.L ℝ x).det :=
    (((continuous_const.sub c).matrix_det.continuousAt (x := 0)).eventually_ne (by simp [ad_zero_simultaneous_diagonalization_lie])).mono fun _ => Ne.isUnit
  have e2 : ∀ᶠ x in 𝓝 0, uniformly_expressible_family D (cayley_transform_cayley_transform_exponential (ad D.L ℝ x)) := by
    have t : Tendsto (fun x => cayley_transform_cayley_transform_exponential (ad D.L ℝ x)) (𝓝 0) (𝓝[{g | N.is_good_transform D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨by simpa [ad_zero_simultaneous_diagonalization_lie, cayley_transform_cayley_transform_exponential, Function.comp_def] using ((cayley_transform_continuous_at_cayley_transform_exponential e1.self_of_nhds).comp c.continuousAt).tendsto, (star_pair_index e1).mono fun x a =>
        ⟨isUnit_det_of_right_inverse (cayley_transform_inverse_of_neg a.1 (ad_negation_simultaneous_diagonalization_lie (L := D.L) x ▸ a.2)), inverse_implies_property hr a.1⟩⟩
    exact (t.eventually ((gp D).2.2.2.1 _ univ_mem)).mono fun x ⟨w, _, e⟩ => e ▸ ((gp D).2.2.1 _ ((gp D).2.1 w)).1
  have g_inverse_lipschitz : ∀ᶠ x in 𝓝 0, cayley_transform_cayley_transform_exponential (ad D.L ℝ x) ∈ S.topologicalClosure := by
    refine (star_pair_index (e1.and e2)).eventually_nhds.mono fun x a => mem_closure_of_frequently_of_tendsto
      (((mem_closure_iff_frequently.1 (DenseRange.piMap (fun _ => Rat.denseRange_cast (𝕜 := ℝ)) x)).and_eventually a).mono ?_)
      ((cayley_transform_continuous_at_cayley_transform_exponential a.self_of_nhds.1.1).comp c.continuousAt).tendsto
    rintro _ ⟨⟨q, rfl⟩, b⟩
    have k : ∀ q : vec_2 D.n ℚ, IsUnit (1 - ad D.L ℝ (Rat.castHom ℝ ∘ q)).det ∧ uniformly_expressible_family D (cayley_transform_cayley_transform_exponential (ad D.L ℝ (Rat.castHom ℝ ∘ q))) →
        IsUnit (1 - ad D.L ℚ q).det ∧ D.Hom D (cayley_transform_cayley_transform_exponential (ad D.L ℚ q)) := fun q b => by
      rw [good_filter, det_one_minus_A_map, isUnit_map_iff] at b
      exact ⟨b.1, inverse_implies_property hq b.1, (cayley_transform_map b.1 (Rat.castHom ℝ) ▸ b.2.2 :)⟩
    obtain ⟨u, a1⟩ := k q b.1
    obtain ⟨u', a2⟩ := k (-q) (by rw [show Rat.castHom ℝ ∘ (-q) = -(Rat.castHom ℝ ∘ q) from funext fun _ => map_neg _ _]; exact b.2)
    rw [ad_negation_simultaneous_diagonalization_lie] at u' a2
    obtain ⟨d, hd⟩ := almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.inverse_pair_gives_scaled_hom a1 a2 (mul_eq_one_comm.1 (cayley_transform_inverse_of_neg u u')) (cayley_transform_inverse_of_neg u u')
    have := hS q d u hd
    rwa [cayley_transform_map u, ← good_filter] at this
  have := exp_in_closed_submonoid S.isClosed_topologicalClosure (A := ad D.L ℝ ((2 : ℝ)⁻¹ • v)) (by
    simp only [← ad_smul_linear_bilinear_symplectic_bounds]
    exact ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ ((2 : ℝ)⁻¹ • v))).eventually g_inverse_lipschitz)
  rwa [← ad_additive_adjoint_structure_constants, ← two_smul ℝ, smul_inv_smul₀ two_ne_zero] at this

theorem main_lie_theorem (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (ch : N.arc_relation_property) (gp : matrix_determinant_diophantine_approximation.gl_n_over_l) (nat_literal_bound : valuation_frobenius_approximation.basis_diagonalization) : commutation_vanishing :=
    fun D 𝔱 ρ C M T o m one M0 block_matrix_type is => by
  have y0_in_domain_X : D.y₀ ∈ D.X := one.1.1.1
  obtain ⟨x, hx, rat⟩ : ∃ x, o.pr x = D.y₀ ∧ m.rational_point_def algebraic_closure_Q_in_C x := by
    obtain ⟨a, e, h, -⟩ := is.deriv_coefficient_vanishing
    obtain ⟨s, hs⟩ := h (o.sec D.y₀)
    rw [(o.sc _ y0_in_domain_X).1, show matrix_degree_bounded.transpose_2 (D := D) (D' := D) 1 D.y₀ = D.y₀ by simp [matrix_degree_bounded.transpose_2]] at hs
    by_cases z : ∀ i, T.ev (o.sec D.y₀) (m.z i) = 0
    · exact ⟨_, (o.sc _ y0_in_domain_X).1, fun i => z i ▸ zero_mem _⟩
    obtain ⟨i₀, z⟩ := not_forall.1 z
    refine ⟨(Units.mk0 _ z)⁻¹ • o.sec D.y₀, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc _ y0_in_domain_X).1, fun i => ?_⟩
    rw [show T.ev _ (m.z i) = _ * T.ev _ (m.z i) from m.integer_matrix_one i _ _, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_div, hs i, hs i₀,
      mul_div_mul_left _ _ (left_ne_zero_of_mul (hs i₀ ▸ z)), ← Finset.prod_div_distrib]
    exact prod_mem fun j _ => transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result C M0 block_matrix_type (nat_literal_bound D _ 𝔱 one.1).1 _ _
  refine ⟨x, hx, rat, fun d f hf h => ?_⟩
  have one_point_to_k : ∀ x, o.pr x ∈ D.X := fun x => o.im.1.le ⟨x, rfl⟩
  have integer_matrix_one : ∀ x, T.ev x f = 0 ↔ T.ev (o.sec (o.pr x)) f = 0 := fun x => by
    obtain ⟨s, e⟩ := (o.im.2 _ x).1 (o.sc _ (one_point_to_k x)).1
    nth_rewrite 1 [e]
    rw [show T.ev (s • _) f = _ * T.ev _ f from hf s _, mul_eq_zero_iff_left (pow_ne_zero d s.ne_zero)]
  have cont : ContinuousOn (fun y => T.ev (o.sec y) f) D.X := by
    obtain ⟨A, a, b⟩ := T.cocycle_ray_open f
    obtain ⟨N, p, q⟩ := (o.op A).1 a
    obtain ⟨φ, c, e⟩ := ((o.theta_specialization N d (fun y => T.ev (o.sec y) f) p).2 ⟨1, fun _ => 1, fun _ => f, fun _ => ⟨hf, fun g γ r e => b g (q g γ r e)⟩,
      fun y _ => by simp⟩).1.1
    exact (c.continuousOn.comp ((ch D).1 _ y0_in_domain_X).1 (Set.mapsTo_image _ _)).congr e
  let S := ((Submonoid.centralizer {matrix_degree_bounded.map_int_to_rat ρ.ω}).comap o.mat).map ((Rat.castHom ℝ).mapMatrix.toMonoidHom.comp o.mat)
  by_contra f_i_nonzero
  refine (T.ind {f} ((linearIndepOn_singleton_iff algebraic_closure_Q_in_C).2 f_i_nonzero)).ne_zero rfl (funext fun x' => (integer_matrix_one x').2 ?_)
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ y0_in_domain_X).2.2.1 _ (one_point_to_k x')
  have a := exp_ad_in_closure gp (fixed_weight_structure.jacobi_identity_triple ρ.wt) S (fun q d u k => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨d, k⟩
    refine ⟨g, ?_, congrArg (·.map (Rat.castHom ℝ)) hg⟩
    rintro _ rfl
    rw [hg]
    refine (cayley_inverse_commute u ?_).symm
    simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.exists_commute.2.1 (Pi.single i 1))
    rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by
      simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl] at this
    exact this) v
  have b : o.pr x' ∈ closure {y ∈ D.X | T.ev (o.sec y) f = 0} := e ▸ map_mem_closure (f := (· *ᵥ D.y₀))
    (continuous_id.matrix_mulVec continuous_const) a (by
      rintro _ ⟨g, k, rfl⟩
      have e : o.pr (g • x) = _ := hx ▸ o.eqv g x
      exact (e ▸ ⟨one_point_to_k _, (integer_matrix_one _).1 (h g (k _ rfl).symm)⟩ : matrix_degree_bounded.transpose_2 (o.mat g) D.y₀ ∈ {y ∈ D.X | T.ev (o.sec y) f = 0}))
  exact ((cont _ (one_point_to_k x')).mono fun _ h => h.1).eq_const_of_mem_closure b fun _ h => h.2

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.p_adic_quotient_completion
