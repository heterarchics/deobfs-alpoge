import Proofs.matrix_exp_structural_axioms
import Proofs.exp_conjugation_automorphism

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace almost_complex_lattice_automorphic.N.exp_derivative_projection
open Matrix Filter Topology almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic NormedSpace almost_complex_lattice_automorphic.L
open Complex hiding exp

theorem mem_open_map_mul {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (c : 𝔸 →ₗ[ℝ] F) :
    HasStrictFDerivAt (fun z => c (exp (a z))) (c ∘ₗ a).toContinuousLinearMap 0 := by
  have h : HasStrictFDerivAt exp (1 : 𝔸 →L[ℝ] 𝔸) (a.toContinuousLinearMap 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  exact c.toContinuousLinearMap.hasStrictFDerivAt.comp 0 (h.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)
def cast_vec_to_field (n : ℕ) : sq_matrix n ℝ →ₗ[ℝ] bracket_structure n where
  toFun A := A.map ofReal
  map_add' _ _ := funext₂ fun _ _ => ofReal_add _ _
  map_smul' _ _ := funext₂ fun _ _ => ofReal_mul _ _
section
open scoped Matrix.Norms.Operator
theorem strict_fderiv_matrix_exp {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] sq_matrix n ℝ) :
    HasStrictFDerivAt (fun z => cast_vec_to_field n (exp (a z))) (cast_vec_to_field n ∘ₗ a).toContinuousLinearMap 0 := mem_open_map_mul a (cast_vec_to_field n)
theorem matrix_exp_continuous {n : ℕ} (A : sq_matrix n ℝ) : (exp A).map ofReal = exp (A.map ofReal) :=
  map_exp (ofRealHom.mapMatrix (m := Fin n)) (continuous_id.matrix_map continuous_ofReal) A
end

theorem cocycle_ray_open {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] sq_matrix n ℝ)
    (b : E →ₗ[ℝ] vec_2 n ℂ) {Φ : bracket_structure n → vec_2 n ℂ} {g : bracket_structure n} (e1 : cast_vec_to_field n (exp (a 0)) = g) (analytic : AnalyticAt ℂ Φ g)
    (s : ∀ ξ, ∃ p, fderiv ℂ Φ g (cast_vec_to_field n (a p)) + b p = ξ) : Tendsto (fun p => cast_vec_to_field n (exp (a p))) (𝓝 0) (𝓝 g) ∧
      ∀ U ∈ 𝓝 (0 : E), (fun p => Φ (cast_vec_to_field n (exp (a p))) + b p) '' U ∈ 𝓝 (Φ g) := by
  subst e1
  have k := strict_fderiv_matrix_exp a
  have := FiniteDimensional.complete ℝ E
  have d : HasStrictFDerivAt (fun p => Φ (cast_vec_to_field n (exp (a p))) + b p) _ 0 :=
    ((analytic.hasStrictFDerivAt.restrictScalars ℝ).comp 0 k).add b.toContinuousLinearMap.hasStrictFDerivAt
  refine ⟨k.continuousAt.tendsto, fun U u => ?_⟩
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 s)
  rw [b.map_zero, add_zero] at e
  rw [← e]
  exact image_mem_map u

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} (hy : y ∈ D.X)
include hy
theorem poly_q_is : D.pm y * D.embed_right_real y = -I • D.pm y := by
  have abs_le_one_cases : D.embed_right_real y ^ 3 = -D.embed_right_real y := ad_left_cubed_is_neg_self (connectedComponentIn_subset _ _ hy)
  rw [pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, abs_le_one_cases, ← pow_two, smul_comm (-I), smul_sub (-I), smul_smul,
    neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
theorem p_ne_two_jet_integral_uniqueness : D.pm y * (1 - D.pm y) = 0 := by
  nth_rw 2 [pm]
  rw [mul_sub, mul_one, mul_smul_comm, mul_sub, mul_smul_comm, pow_two, ← mul_assoc, poly_q_is hy, smul_mul_assoc, poly_q_is hy, smul_smul,
    smul_smul, ← sub_smul, smul_smul, neg_mul_neg, mul_neg, I_mul_I]
  norm_num
theorem two_pow_le_ack_three {s : vec_2 D.n ℝ} {ξ : vec_2 D.n ℂ} (e : commutator_x D ℝ y (((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im) - s) = 0) :
    D.pm y *ᵥ ξ = D.pm y *ᵥ unit_conjugate s := by
  have block_extract_lower_right : ∀ u v : vec_2 D.n ℝ, unit_conjugate (u - v) = unit_conjugate u - unit_conjugate v := fun u v => funext fun _ => ofReal_sub _ _
  have e2 := congrArg (fun v => D.pm y *ᵥ unit_conjugate v) e
  have g_inverse_lipschitz : unit_conjugate (fun i => (ξ i).re) = ξ - I • unit_conjugate fun i => (ξ i).im := funext fun i =>
    eq_sub_of_add_eq ((congrArg (_ + ·) (mul_comm _ _)).trans (re_add_im (ξ i)))
  have eventually_property_c_at_top : ∀ v, D.pm y *ᵥ unit_conjugate (ad D.L ℝ y *ᵥ v) = -I • D.pm y *ᵥ unit_conjugate v := fun v => by
    rw [mat_vec_mul_commutes_real_embedding, ← ad_complex_lifts_real, mulVec_mulVec, ← smul_mulVec, ← poly_q_is hy, embed_right_real]
  simp only [commutator_x] at e2
  rwa [eventually_property_c_at_top, show unit_conjugate (0 : vec_2 D.n ℝ) = 0 from rfl, mulVec_zero, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero), block_extract_lower_right, block_extract_lower_right,
    mulVec_sub, mulVec_sub, eventually_property_c_at_top, g_inverse_lipschitz, mulVec_sub, mulVec_smul, neg_smul, sub_neg_eq_add, sub_add_cancel, sub_eq_zero] at e2
theorem inj (ch : arc_relation_property) (property_N : structural_axioms) {x x' : vec_2 D.n ℝ} (hx : x ∈ D.X) (hx' : x' ∈ D.X) {η : vec_2 D.n ℂ}
    (e : D.co y x' + (1 - D.pm y) *ᵥ η = D.co y x) : x = x' := by
  have c2 := ((ch D).1 y hy).2
  obtain ⟨-, a1, -, a2⟩ := (property_N D).2.2 y hy
  have delta_le_v0_times_two_pow_T := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, (c2 _ hx').1, (c2 x hx).1, mulVec_mulVec, p_ne_two_jet_integral_uniqueness hy, zero_mulVec, add_zero] at delta_le_v0_times_two_pow_T
  have t : D.structure_morphism_data (D.co y x') y x := by rw [delta_le_v0_times_two_pow_T]; exact (c2 x hx).2.1
  exact (a2 _ _ ((property_N D).1 _ (a1 _ (c2 _ hx').1)) (c2 _ hx').2.1).1 x t
theorem co_exp_ad_eq_xi (ch : arc_relation_property) (property_N : structural_axioms) (Z : vec_2 D.n ℝ) {ξ : vec_2 D.n ℂ} (h : is_good_transform D ((exp (ad D.L ℝ Z)).map ofReal) →
    ∃ y' ∈ Set.univ, is_fixed_point_condition D ((exp (ad D.L ℝ Z)).map ofReal) y y' ∧ D.co y y' = ξ) : D.co y (exp (ad D.L ℝ Z) *ᵥ y) = ξ := by
  have A : is_good_transform D ((exp (ad D.L ℝ Z)).map ofReal) := by
    rw [matrix_exp_continuous, ← ad_complex_lifts_real]; exact ⟨isUnit_det_of_right_inverse (exp_delta_mul_exp_neg_delta _), exp_conjugation_formula _⟩
  obtain ⟨y', -, t1, t2⟩ := h A
  rw [(((property_N D).2.2 y hy).2.2.2 _ y' A t1).1 _ ⟨((ch D).2 Z).2 y hy, by rw [mat_vec_mul_commutes_real_embedding, sub_self, mulVec_zero]⟩, t2]
end

theorem unit_avoidance_subset (ch : arc_relation_property) (property_N : structural_axioms) (jet_universe_contains_special_set : spectral_data_statement) (D : data_bundle_almost_complex_lattice_automorphic) (S : Submodule ℝ (vec_2 D.n ℝ)) {y} (hy : y ∈ D.X)
    (h : ∀ v, ∃ s ∈ S, commutator_x D ℝ y (v - s) = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y := by
  obtain ⟨Φ, analytic, fderiv_phi_at_identity, o⟩ := jet_universe_contains_special_set D y hy y hy
  obtain ⟨a, ha⟩ : ∃ a : S × vec_2 D.n ℂ →ₗ[ℝ] sq_matrix D.n ℝ, ∀ p, a p = ad D.L ℝ p.1 :=
    ⟨ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ S.subtype ∘ₗ LinearMap.fst ℝ _ _, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : S × vec_2 D.n ℂ →ₗ[ℝ] vec_2 D.n ℂ, ∀ p, b p = (1 - D.pm y) *ᵥ p.2 :=
    ⟨(1 - D.pm y).mulVecLin.restrictScalars ℝ ∘ₗ LinearMap.snd ℝ _ _, fun _ => rfl⟩
  have e1 : cast_vec_to_field D.n (exp (a 0)) = (1 : sq_matrix D.n ℂ) := by
    rw [map_zero, NormedSpace.exp_zero]; exact Matrix.map_one _ ofReal_zero ofReal_one
  obtain ⟨t, u⟩ := cocycle_ray_open a b e1 analytic fun ξ => by
    obtain ⟨s, hs, e⟩ := h ((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im)
    refine ⟨(⟨s, hs⟩, ξ), ?_⟩
    rw [ha, hb, show cast_vec_to_field D.n (ad D.L ℝ s) = ad D.L ℂ (unit_conjugate s) from (ad_complex_lifts_real s).symm, fderiv_phi_at_identity _ rfl, ← two_pow_le_ack_three hy e, sub_mulVec, one_mulVec,
      add_sub_cancel]
  have q : ∀ᶠ p in 𝓝 (0 : S × vec_2 D.n ℂ), D.co y (exp (ad D.L ℝ p.1) *ᵥ y) = Φ (cast_vec_to_field D.n (exp (a p))) :=
    (t.eventually (o _ univ_mem)).mono fun p hp => by
      rw [ha] at hp ⊢
      exact co_exp_ad_eq_xi hy ch property_N _ hp
  have z : Φ (1 : sq_matrix D.n ℂ) = D.co y y := by
    rw [← e1, ← q.self_of_nhds, Prod.fst_zero, ZeroMemClass.coe_zero, ad_zero_simultaneous_diagonalization_lie, NormedSpace.exp_zero, one_mulVec]
  replace u := u _ (q.and (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖(0 : S)‖ < ε by simpa using ε0)))
  rw [z] at u
  filter_upwards [((ch D).1 y hy).1 y hy u, self_mem_nhdsWithin] with x hx combined_left_adjustment
  obtain ⟨p, ⟨x1, c0_prime_bound⟩, n0_times_c0_cubed_bound⟩ := hx
  exact ⟨p.1, p.1.2, c0_prime_bound, inj hy ch property_N combined_left_adjustment (((ch D).2 p.1).2 y hy) (η := p.2) (by rw [x1, ← hb]; exact n0_times_c0_cubed_bound)⟩

theorem lt_of_lt_x : main_implication_analytic_structural_axioms := by
  intro ch property_N jet_universe_contains_special_set _ D S h
  refine ⟨fun y hy ε => unit_avoidance_subset ch property_N jet_universe_contains_special_set D S hy (h y hy), fun p hp x hx y hy =>
    isPreconnected_connectedComponentIn.induction₂' (fun x y => p x → p y) (fun x hx => ?_)
      (fun _ _ _ _ _ _ a b => b ∘ a) hx hy⟩
  filter_upwards [unit_avoidance_subset ch property_N jet_universe_contains_special_set D S hx (h x hx) one_pos, self_mem_nhdsWithin] with y ⟨Z, z, _, e⟩ Y_main
  refine ⟨fun a => e ▸ hp x hx Z z a, fun a => ?_⟩
  have := hp y Y_main _ (neg_mem z) a
  rwa [e, mulVec_mulVec, ad_negation_simultaneous_diagonalization_lie, mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta _), one_mulVec] at this

end almost_complex_lattice_automorphic.N.exp_derivative_projection
