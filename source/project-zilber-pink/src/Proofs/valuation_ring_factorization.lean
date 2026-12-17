import Proofs.valuation_ring_gluing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open Subring (inclusion closure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {y y' : vec_2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : sq_matrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : transcendental_witness p} {H : frobenius_lift_framework.graded_structure s.N l}
open IsLocalRing
theorem is_alg_closed_of (V : ValuationSubring ℂ) : IsAlgClosed (ResidueField V) := IsAlgClosed.of_exists_root _ fun P m ir => by
  obtain ⟨Q, e, d, map_int_poly_to_rat⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts P).2
    (Polynomial.map_surjective (residue V) residue_surjective P)) m
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ (R := V) Subtype.val_injective Q
    (d ▸ (Polynomial.degree_pos_of_irreducible ir).ne')
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨Q, map_int_poly_to_rat, hz⟩ : IsIntegral V z)
  refine ⟨residue V z, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective V ℂ), Polynomial.coe_aeval_eq_eval] at hz
  rw [← e, Polynomial.eval_map, Polynomial.eval₂_at_apply, hz, map_zero]
theorem p_mem_E (v : transcendental_witness p) : (p : v.V) ∈ maximalIdeal v.V := (v.V.valuation_lt_one_iff p).2 v.lt
theorem prime_maps_to_zero_in_residue (v : transcendental_witness p) : (p : ResidueField v.V) = 0 := (map_natCast (residue v.V) p).symm.trans ((residue_eq_zero_iff _).2 (p_mem_E v))
theorem ring_hom_uniqueness_ring_hom_extension_gluing {ε ε' : S →+* v.V} (h : W.triplet_structure y (orbit_embedding v ε)) (h' : W.triplet_structure y (orbit_embedding v ε')) : ε = ε' :=
  RingHom.ext fun a => Subtype.ext ((h a).is_lift_unique (h' a))
section
variable {S₀ S₁ : Type} [CommRing S₀] [CommRing S₁] (𝔪 : Ideal S₀) [𝔪.IsMaximal]
theorem to_transfer_data : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (x : S₀ →+* k), RingHom.ker x = 𝔪 := by
  let := Ideal.Quotient.field 𝔪
  exact ⟨_, _, inferInstance, (algebraMap (S₀ ⧸ 𝔪) (AlgebraicClosure (S₀ ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem pair_shift [Algebra.FiniteType ℤ S₀] (hp : p.Prime) (m : (p : S₀) ∈ 𝔪) {k : Type} [Field k] [IsAlgClosed k] (e : (p : k) = 0) :
    ∃ x : S₀ →+* k, RingHom.ker x = 𝔪 := by
  have := Fact.mk hp
  let := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType ℤ (S₀ ⧸ 𝔪) := .of_surjective (Ideal.Quotient.mk 𝔪).toIntAlgHom Ideal.Quotient.mk_surjective
  have : CharP (S₀ ⧸ 𝔪) p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (Ideal.Quotient.mk 𝔪) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 e
  let := ZMod.algebra (S₀ ⧸ 𝔪) p
  let := ZMod.algebra k p
  have : Algebra.FiniteType (ZMod p) (S₀ ⧸ 𝔪) := .of_restrictScalars_finiteType ℤ _ _
  have := finite_of_finite_type_of_isJacobsonRing (ZMod p) (S₀ ⧸ 𝔪)
  exact ⟨(IsAlgClosed.lift (R := ZMod p) (S := S₀ ⧸ 𝔪) (M := k)).toRingHom.comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem chevalley_extension_main (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (cmp : composition_compatibility) (pushout_derivation_lifting : pushout_and_derivation_lifting) (lift_zeros_mod_nilpotent : etale_valuation_lifting) (block_to_move_alt : function_growth_property) {n : ℕ} {t : Fin n → S₀} (int_weight_to_lie : good_homomorphism_data t) {ψ : S₀ →+* S₁}
    (etale_and_subring : ψ.Etale) (hp : p.Prime) (v : transcendental_witness p) (e7_structure : ∀ (R : Type) [CommRing R], (S₀ →+* R) → Prop)
    (mp : ∀ (R R' : Type) [CommRing R] [CommRing R'] φ (η : R →+* R'), e7_structure R φ → e7_structure R' (η.comp φ))
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S₀ →+* k), ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R) (y : R →+* k),
      φ.Etale ∧ e7_structure R φ ∧ y.comp φ = x) : ∃ (ι : Type) (_ : Finite ι) (Q : ι → Type) (_ : ∀ a, CommRing (Q a)) (μ : ∀ a, S₁ →+* Q a),
      (∀ a, fast_growing_structure p ((μ a).comp ψ ∘ t) ∧ e7_structure _ ((μ a).comp ψ)) ∧ ∀ ε : S₁ →+* v.V, ∃ (a : ι) (x : Q a →+* v.V), x.comp (μ a) = ε := by
  have : ∀ 𝔪 : MaximalSpectrum S₀, ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R), φ.Etale ∧ e7_structure R φ ∧
      ∃ q : Ideal R, q.IsPrime ∧ q.comap φ = 𝔪.1 := fun 𝔪 => by
    have := 𝔪.2
    obtain ⟨k, _, _, x, e⟩ := to_transfer_data 𝔪.1
    obtain ⟨R, _, φ, y, a, b, rfl⟩ := h k x
    exact ⟨R, _, φ, a, b, _, RingHom.ker_isPrime y, e⟩
  choose R _ φ h_phi_compat h_vanishing_factor q using this
  obtain ⟨E, hE⟩ := (block_to_move_alt _ _ R φ h_phi_compat).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, q _⟩
  choose Q _ η η' e1 _ g_inverse_lipschitz _ bounded_height_and_index_main_implication _ using fun b => pushout_derivation_lifting S₀ (R b) S₁ (φ b) ψ
  choose F f1 f2 using fun b => cmp _ _ _ (((etale_eval2_hom_property _ _ t int_weight_to_lie).2.2.2.1 _ _).1.2 (etale_composition_padic_valuation_ring (h_phi_compat b) (g_inverse_lipschitz b etale_and_subring))) p (.inr hp)
  refine ⟨Σ b : E, F b, inferInstance, fun z => Localization.Away z.2.1, inferInstance, fun z => (algebraMap (Q z.1) _).comp (η' z.1),
    fun z => ?_, fun ε => ?_⟩
  · rw [RingHom.comp_assoc, ← e1]
    exact ⟨(f1 _ _ z.2.2).2, mp _ _ _ _ (mp _ _ _ _ (h_vanishing_factor _))⟩
  have := is_alg_closed_of v.V
  obtain ⟨b, hb, x₀, e⟩ := hE _ ((residue v.V).comp (ε.comp ψ)) fun a m => by rw [Ideal.mem_bot.1 m, map_zero]
  obtain ⟨x, x1, -⟩ := ((lift_zeros_mod_nilpotent _ _ _ (h_phi_compat b)).1 v.V _ x₀ e).exists
  obtain ⟨ζ, -, rfl⟩ := bounded_height_and_index_main_implication b _ x ε x1
  obtain ⟨w, hw, h1⟩ := f2 b _ ((residue v.V).comp ζ) ((map_natCast _ p).trans (prime_maps_to_zero_in_residue v))
  have u : IsUnit (ζ w) := (residue_ne_zero_iff_isUnit _).1 (h1.trans_ne one_ne_zero)
  exact ⟨⟨⟨b, hb⟩, w, hw⟩, IsLocalization.Away.lift w u, by rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp]⟩
end
variable (A : W.main_axioms_valuation_subring_equivalence H N)
include A
theorem jac_times_prod (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) {R : Type} [CommRing R] (δ : W.quaternion_structure v M R) (e : j = δ.j) : ∃ φ : W.S j →+* R, φ.Etale ∧
    (∀ b, φ b = δ.φ ⟨b.1, e ▸ b.2⟩) ∧ ∀ x y, δ.shift_le_x x y → W.triplet_structure y (orbit_embedding v (RingHom.comp x φ)) := by
  subst e
  exact ⟨δ.φ, (etale_iff_composite_ring_hom A etale_eval2_hom_property _).1 δ.to_onnf_abbrev.1, fun _ => rfl, fun _ _ h => h.lift_zmod_equidistribution_approximation δ.left_right_mul.le⟩
variable (P : W.valuation_subring_properties N v)
include P
theorem existence_of_approximating_hom (h : has_good_index v C y) : ∃ j, ∃ ε : W.S j →+* v.V, W.triplet_structure y (orbit_embedding v ε) := by
  obtain ⟨i, m, n, boolean_component_weight, T, hT, hu⟩ := h
  obtain ⟨ε, t⟩ := weierstrass_hyp_of_approximation (S := W.NonnegMulHom y v.V.toSubring) v fun s => (mem_integral_closure_subring_iff m).1
  have k := fun a => (mem_integral_closure_subring_iff (O := v.V.toSubring) m).2 ⟨_, (eventually_relation_at_top A v.V a).2, A.relation_kappa_a m a⟩
  have f := fun l => (mem_integral_closure_subring_iff (O := v.V.toSubring) m).2 ⟨_, boolean_component_weight l, A.theta_ratio_membership m n l⟩
  have inv_apply_2 : ∀ a, IsUnit (ε a) → a.1⁻¹ ∈ W.NonnegMulHom y v.V.toSubring := fun a u => (mem_integral_closure_subring_iff m).2 ⟨_, by
    obtain ⟨b, e⟩ := u.exists_right_inv
    exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val e) ▸ b.2 : (ε a).1⁻¹ ∈ v.V), A.action_preserves_membership (t a) (u.map v.V.subtype).ne_zero⟩
  have z := ((A.reg y m i).1 n).1
  have h_indep_pair_17 : IsUnit (ε N) := (map_natCast ε N).symm ▸ (v.V.valuation_eq_one_iff N).2 (valuation_of_N_is_trivial P)
  obtain ⟨a, r, b, e⟩ := A.block_to_move_alt T hT i z
  let F : _ → W.NonnegMulHom y v.V.toSubring := fun l => ⟨_, f l⟩
  let G : _ → W.NonnegMulHom y v.V.toSubring := fun Q => ⟨_, eval2_mv_poly_in_S k f Q⟩
  have e' : (N : W.NonnegMulHom y v.V.toSubring) ^ a * (∏ l ∈ T, F l) ^ r = ∑ j, G (b j) * G (W.U j) := (Subring.subtype_injective _) (by
    simp only [map_mul, map_pow, map_natCast, map_prod, map_sum]
    simp only [eval₂_mul] at e
    exact e)
  have u := (h_indep_pair_17.pow a).mul (((IsUnit.prod_iff (s := T) (f := fun l => ε (F l))).2 fun l c => (v.V.valuation_eq_one_iff _).2
    ((congrArg _ ((t (F l)).is_lift_unique (A.theta_ratio_membership m n l))).trans (hu l c))).pow r)
  rw [← map_prod, ← map_pow, ← map_pow, ← map_mul, e', map_sum] at u
  obtain ⟨j, -, u⟩ := exists_of_isUnit_sum u
  rw [map_mul] at u
  have le := A.pS_one_equals_S.ge.trans (A.pS_alpha_le_S (j' := j) positive_d z k (inv_apply_2 _ h_indep_pair_17) f (inv_apply_2 _ (isUnit_of_mul_isUnit_right u)))
  exact ⟨j, ε.comp (inclusion le), t.lift_zmod_equidistribution_approximation le⟩
theorem truncated_composition_in_kernel (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (lift_zeros_mod_nilpotent : etale_valuation_lifting) (pt : embedding_existence_property) (𝔪 : Ideal (W.S j)) [𝔪.IsMaximal] (h : ∀ a, eventually_relation_at_top A v.V a ∈ maximalIdeal v.V → cod_restrict_ring_hom A j a ∈ 𝔪) :
    ∃ (ε : W.S j →+* v.V) (y : _), W.triplet_structure y (orbit_embedding v ε) ∧ RingHom.ker ((residue v.V).comp ε) = 𝔪 := by
  have := is_alg_closed_of v.V
  have := (etale_eval2_hom_property _ _ _ (A.etale_and_subring j).1).2.1
  obtain ⟨x, rfl⟩ := pair_shift 𝔪 P.pr.1 (map_natCast (cod_restrict_ring_hom A j) p ▸ h p ((map_natCast (eventually_relation_at_top A v.V) p).symm ▸ p_mem_E v)) (prime_maps_to_zero_in_residue v)
  choose τ hτ using fun b => residue_surjective (x ((W.P j).t b))
  have k : ∀ a, x (cod_restrict_ring_hom A j a) = residue v.V (eventually_relation_at_top A v.V a) := fun a => by
    obtain ⟨z, m⟩ := P.pr.2.2.2 _ (a : K).2 (eventually_relation_at_top A v.V a).2
    have q : eventually_relation_at_top A v.V (a - z) ∈ maximalIdeal v.V := by
      rw [show eventually_relation_at_top A v.V (a - z) = p * ⟨_, m⟩ from Subtype.ext (by
        rw [map_sub, map_intCast]; exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)]
      exact Ideal.mul_mem_right _ _ (p_mem_E v)
    have q_bracket_bound := RingHom.mem_ker.1 (h _ q)
    have pm_identity := (residue_eq_zero_iff _).2 q
    rw [map_sub, map_sub, map_intCast, map_intCast, sub_eq_zero] at q_bracket_bound pm_identity
    exact q_bracket_bound.trans pm_identity.symm
  obtain ⟨ε, e1, e2⟩ := ((lift_zeros_mod_nilpotent _ _ _ ((A.etale_and_subring j).2.2.2.2 (cod_restrict_ring_hom A j) fun _ => rfl)).1 v.V (eval₂Hom (eventually_relation_at_top A v.V) τ) x (ringHom_ext
    (fun a => by simp only [RingHom.comp_apply, eval₂Hom_C, k]) fun b => by simp only [RingHom.comp_apply, eval₂Hom_X', hτ])).exists
  obtain ⟨y, t⟩ := ((pt D C s K W l H N A j).2.1 (orbit_embedding v ε)).1.2 fun b a e => by
    have := DFunLike.congr_fun e1 (.C a)
    rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C, ← show b = cod_restrict_ring_hom A j a from Subtype.ext e] at this
    exact congrArg Subtype.val this
  exact ⟨ε, y, t, by rw [e2]⟩
end almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
