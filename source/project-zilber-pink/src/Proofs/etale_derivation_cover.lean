import Proofs.idempotent_lift_etale

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.R
open pade_approximation_main.E IsLocalRing Polynomial
open Ideal.Quotient (mk mk_surjective)

variable {p n : ℕ} {R S B : Type} [CommRing R] [CommRing S] [CommRing B] {t : Fin n → R} {ι : R →+* S} {d : Fin n → Derivation ℤ S S}
theorem fderiv_eval2_mv_polynomial (h : good_homomorphism_data t) (i : matroid_isomorphism p ι) (hd : dual_basis_pair_for_submodule d (ι ∘ t)) (b : IsHausdorff (I p B) B) {θ : S →+* B} {δ : S →+ B} (l : good_structure_bundle θ δ) (a : S) :
    δ a = ∑ j, δ (ι (t j)) * θ (d j a) := by
  let D : S →+ B := δ - .mk' (fun a => ∑ j, δ (ι (t j)) * θ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  obtain ⟨d0, h0⟩ := (shift_deriv n R t h).1
  refine sub_eq_zero.1 (adic_complete_add_hom_zero i.1 b pm D (fun z => (error_bound_for_injective_evaluation h h0 (φ := θ.comp ι) (δ := D.comp ι.toAddMonoidHom) (fun x y => ?_) z).trans ?_) a)
  · simp [D, l _ _, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, mul_comm, mul_left_comm]; ring
  · simp [D, show ∀ i j, d i (ι (t j)) = _ from hd, apply_ite θ]
theorem derivation_vanishes_idempotent (c : main_structure_valuation_subgroup_factorization p S) (δ : Derivation ℤ S S) {q : ℕ} {τ : S} (a : p ∣ q) (e : τ ^ q = τ) : δ τ = 0 := by
  obtain ⟨k, rfl⟩ := a
  have := δ.leibniz_pow τ (p * k)
  rw [e] at this
  exact (lift_mul_invariance c (x := 1 - (p * k) • τ ^ (p * k - 1)) (by simp [zeta_eval_pair (pm (A := S))])).mul_right_eq_zero.1 (by
    simp at this ⊢; linear_combination this)
theorem cast_vec_int_to_rat {V : ValuationSubring ℂ} (hp : p.Prime) (boolean_component_weight : V.valuation p < 1) (v : main_structure_valuation_subgroup_factorization p V) (g : fast_growing_structure p t) (c : subspace_data_structure p S) (i : matroid_isomorphism p ι)
    (hd : dual_basis_pair_for_submodule d (ι ∘ t)) (x : S →+* V) {s : S} (s1 : ∀ j, d j s = 0) (s2 : residue V (x s) = 0) : (p : S) ∣ s := by_contra fun z => by
  obtain ⟨h, -, _⟩ := g
  have := domain_quotient_transfer i
  have := residue_field_alg_closed_etale_ring_hom (V := V)
  have := prime_ideal_maximal hp
  let := Ideal.Quotient.field (I p ℤ)
  obtain ⟨f, f1, w, f2⟩ := integrality_transfer_through_injective_map (etale_iff_reduction_etale.1 (show frame_structure_pade_approximation_main p (ev (ι ∘ t)) from comp_ev_commutes ι t ▸ (etale_of_quotient_map h).comp i.etale_and_subring)) (mt mk_eq_zero_iff_dvd.1 z)
  obtain ⟨a, ha⟩ := bounded_factorial_instance (mk (I p ℤ)) mk_surjective (Int.castRingHom (ResidueField V)) fun r q => zero_dvd_iff.1 (conditional_select boolean_component_weight ▸ dvd_map _ (mk_eq_zero_iff_dvd.1 q))
  refine f1 (MvPolynomial.map_injective a a.injective (MvPolynomial.funext fun u => ?_ : f.map a = MvPolynomial.map a 0) ▸ map_zero _)
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective _ (mk_surjective (I := I p ℤ)) f
  obtain ⟨w, rfl⟩ := mk_surjective w
  obtain ⟨w', e⟩ := mk_eq_mk_iff_dvd_sub.1 ((reduction_commutes_with_eval f).symm.trans f2)
  choose u' hu using fun j => residue_surjective (u j)
  let P : Fin n → V[X] := fun j => C (x (ι (t j))) + C (u' j - x (ι (t j))) * X
  have k : main_structure_valuation_subgroup_factorization p (PowerSeries V) := adic_completeness_via_equiv (.refl _) v
  obtain ⟨θ, t1, t2⟩ := etale_lifting_to_power_series h (coeToPowerSeries.ringHom.comp (ev P)) (x.comp ι) (ring_hom_ext_on_generators (by simp [P]))
  obtain ⟨θ, rfl, -⟩ := extend_2 c.1 i k pm θ
  have : θ s = .C (x s) := PowerSeries.derivative.ext ((fderiv_eval2_mv_polynomial h i hd k.toIsHausdorff (θ := θ) (δ := (PowerSeries.derivative (R := V)).toAddMonoidHom.comp
    θ.toAddMonoidHom) (fun a b => by simp [mul_comm]) s).trans (by simp [s1]))
    (DFunLike.congr_fun (ring_hom_ext_via_adic_hausdorff i.1 v.toIsHausdorff pm (g := PowerSeries.constantCoeff.comp θ) (RingHom.ext t1)) s)
  have e := congrArg (PowerSeries.map (residue V) ∘ θ) (eq_add_of_sub_eq e)
  simp only [Function.comp_apply, map_add, map_mul, this, PowerSeries.map_C, s2, map_natCast, map_zero, zero_mul, add_zero] at e
  rw [← map_natCast PowerSeries.C, conditional_select boolean_component_weight, map_zero, zero_mul, ← ev, ← comp_ev_commutes, show θ ((ι.comp (ev t)) f) = _ from DFunLike.congr_fun t2 f] at e
  rw [MvPolynomial.map_map, ha, MvPolynomial.eval_map, map_zero, map_zero]
  exact (DFunLike.congr_fun (ring_hom_ext_on_generators (g := ev u) (g' := (evalRingHom 1).comp ((mapRingHom (residue V)).comp (ev P))) (by simp [P, hu])) f).trans
    ((congrArg (eval 1) (coe_eq_zero_iff.1 (polynomial_map_coe.trans e))).trans eval_zero)
theorem cover_family_is_cover : valuation_subring_determination_by_jacobian := fun p V n R _ t hp boolean_component_weight v g S A _ _ ι d W j c hd a _ hW => by
  obtain ⟨c, i⟩ := equiv_iff_matrix_eq.1 c
  have := g.2.2
  have := domain_quotient_transfer i
  refine ⟨fun ζ => ?_, fun x x' e r l => (ring_hom_extension_lemma hp g c i).1 V (x.comp (Subring.subtype _)) (x'.comp (Subring.subtype _)) v.toIsHausdorff
    (fun q τ b u => ?_) ⟨r, l⟩⟩
  swap
  · replace u : τ.1 ^ q = τ := congrArg Subtype.val u
    have w := fun x => hW x τ fun _ => derivation_vanishes_idempotent c.2 _ b u
    have k : ∀ x : S →+* V, (⟨_, w x⟩ : W) ^ q = ⟨_, w x⟩ := fun x => Subtype.ext ((map_pow x _ q).symm.trans (congrArg x u))
    exact congrArg Subtype.val (idempotent_injectivity_mod_p b (k x) (k x') ((mk (I p A)).comp j) (zeta_eval_pair pm) (congrArg (mk _) (e τ τ.2 _ _ rfl rfl)))
  let K : Subring S :=
    { carrier := {r | ∀ i, d i r = 0}, mul_mem' a b i := by simp [a i, b i], one_mem' i := by simp, add_mem' a b i := by simp [a i, b i]
      zero_mem' i := by simp, neg_mem' a i := by simp [a i] }
  obtain ⟨x, -, -, N, l, e⟩ := space_nonempty hp boolean_component_weight g (r := 1) (mt mk_eq_zero_iff_dvd.2 one_ne_zero)
  obtain ⟨x, rfl, -⟩ := extend_2 c.1 i v pm x
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := normal_basis_exists hp (comp_ev_commutes ι t ▸ (etale_of_quotient_map g.1).comp i.etale_and_subring) c K
    (fun r m i => c.1.1.mul_left_eq_zero_iff.1 (by simpa using m i))
    (fun r m => ⟨_, (Z_make_monic l).isPrimitive, cast_vec_int_to_rat hp boolean_component_weight v g c i hd x (fun i => by simp [show d i r = 0 from m i]) (by
      obtain ⟨z, w, rfl⟩ := i.1 r
      simpa [conditional_select boolean_component_weight, sub_eq_zero] using e z)⟩) fun q τ b _ u _ => derivation_vanishes_idempotent c.2 _ b u
  let J (y : S →+* V) : K →+* A := j.comp ((y.comp K.subtype).codRestrict W fun r => hW y r r.2)
  obtain ⟨m, f⟩ := matrix_left_inverse _ ((mk (I p A)).comp (J x)) (((mk _).comp ζ).comp K.subtype) (zeta_eval_pair pm)
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 (zeta_eval_pair (pm (A := S)))
  obtain ⟨Φ, b, -⟩ := extend_v_to_sum_type g.1 (mk (I p S)) mk_surjective ((I p S).mk_ker.symm ▸ c.2) (ev fun i => ι (t i) ^ p ^ m)
    (((iterateFrobenius _ p m).comp (mk _)).comp ι) (ring_hom_ext_on_generators (by simp [iterateFrobenius_def]))
  obtain ⟨Φ, rfl, -⟩ := extend_2 c.1 i c.2 pm Φ
  replace b := DFunLike.congr_fun (ring_hom_ext_via_adic_hausdorff i.1 (IsHausdorff.bot _) (zeta_eval_pair pm) (g := (mk _).comp Φ) (RingHom.ext b))
  refine ⟨x.comp Φ, fun r m => ⟨_, rfl, matrix_right_inverse A (ζ.comp K.subtype) (J (x.comp Φ)) a.toIsHausdorff (fun q τ s u => quotient_idempotent_injectivity a s
    (by rw [← map_pow, u]) (by rw [← map_pow, u]) ((f τ).trans ?_)) ⟨r, m⟩⟩⟩
  replace u : τ.1 ^ q = τ := congrArg Subtype.val u
  rw [← map_pow]
  exact congrArg ((mk _).comp j) (Subtype.ext (congrArg x (quotient_idempotent_injectivity c.2 s (by rw [← map_pow, u]) (by rw [pow_right_comm, u]) (b τ)).symm))

end almost_complex_lattice_automorphic.integral_extension_automorphism.R
