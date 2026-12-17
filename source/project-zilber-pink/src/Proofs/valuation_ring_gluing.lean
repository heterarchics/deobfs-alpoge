import Proofs.ring_hom_extension_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open Subring (inclusion closure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {y y' : vec_2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : sq_matrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : transcendental_witness p} {H : frobenius_lift_framework.graded_structure s.N l}
variable {R R' Q : Type} [CommRing R] [CommRing R'] [CommRing Q]
theorem den {k : Type} [Field k] [NumberField k] (f : k →+* ℂ) (g : 𝓞 k →+* V) (e : ∀ a, (g a).1 = f a) (hp : p ≠ 0)
    (lt : V.valuation p < 1) (w : k) (m : f w ∈ V) : ∃ s b : 𝓞 k, IsUnit (g s) ∧ (s : k) * w = b := by
  let 𝔭 := (IsLocalRing.maximalIdeal V).comap g
  have n : 𝔭 ≠ ⊥ := fun z => Nat.cast_ne_zero.2 hp (z.le (show (p : 𝓞 k) ∈ 𝔭 from by
    rw [Ideal.mem_comap, map_natCast]; exact (V.valuation_lt_one_iff p).2 lt))
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) n (Localization.AtPrime 𝔭)
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) w
  have c0 : algebraMap _ k c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  obtain ⟨r, h⟩ := ValuationRing.cond (algebraMap _ (Localization.AtPrime 𝔭) a) (algebraMap _ _ c)
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl r
  have u : IsUnit (g s) := IsLocalRing.notMem_maximalIdeal.1 s.2
  simp only [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul,
    (IsLocalization.injective _ 𝔭.primeCompl_le_nonZeroDivisors).eq_iff] at h
  rcases h with h | h <;> have h := congrArg (algebraMap _ k) h <;> rw [map_mul, map_mul] at h
  · have q : algebraMap _ k b * (algebraMap _ k a / algebraMap _ k c) = algebraMap _ k s.1 := by field_simp; linear_combination h
    exact ⟨b, s, isUnit_of_mul_isUnit_left (y := ⟨_, m⟩) (by
      rwa [show g b * ⟨_, m⟩ = g s from Subtype.ext ((congrArg (· * _) (e b)).trans
        ((f.map_mul _ _).symm.trans ((congrArg f q).trans (e s).symm)))]), q⟩
  · exact ⟨s, b, u, show algebraMap _ k s.1 * _ = algebraMap _ k b by field_simp; linear_combination -h⟩
theorem T_decomposition [IsDomain R] : IsDomain (R ⧸ Ideal.span {((0 : ℕ) : R)}) :=
  (Ideal.Quotient.isDomain_iff_prime _).2 (by rw [Nat.cast_zero, Ideal.span_singleton_zero]; exact Ideal.isPrime_bot)
variable (A : W.main_axioms_valuation_subring_equivalence H N)
def cod_restrict_ring_hom (j) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.kappa_in_S_j
def element_of_S_j (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨W.f (W.i j) l, A.f_in_S_j l⟩
def mackey_prime_characteristic (j j' : Fin W.n) : W.S j := ⟨_, A.h_in_S_j j'⟩
def eventually_relation_at_top (V : ValuationSubring ℂ) : 𝓞 K →+* V := ((algebraMap K ℂ).comp (algebraMap _ K)).codRestrict V fun a => by
  obtain ⟨c, x, -, z⟩ := A.entropy_bound_function a
  obtain ⟨c', m, e⟩ := mem_span_iff_algebra_map.1 (A.kappa_in_valuation_subring_image V a)
  rw [(algebraMap algebraic_closure_Q_in_C W.F).injective (e.trans z), x] at m
  exact m
theorem eval_formula_for_transition (μ : W.S j →+* R) : μ (mackey_prime_characteristic A j j') = eval₂ (μ.comp (cod_restrict_ring_hom A j)) (μ ∘ element_of_S_j A j) (W.U j') := by
  rw [← eval₂_comp_left]
  exact congrArg μ (Subtype.ext (eval₂_comp_left (W.S j).subtype (cod_restrict_ring_hom A j) (element_of_S_j A j) (W.U j')).symm)
theorem transition_self_product_is_one : mackey_prime_characteristic A j j * ⟨_, (A.s_le_t_pow.1 le_rfl).2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)
theorem ring_hom_uniqueness_by_composition {μ ν : W.S j →+* R} (k : μ.comp (cod_restrict_ring_hom A j) = ν.comp (cod_restrict_ring_hom A j)) (f : μ ∘ element_of_S_j A j = ν ∘ element_of_S_j A j) : μ = ν := by
  have i : ∀ a b, b * a = 1 → μ b = ν b → μ a = ν a := fun a b e h => left_inv_eq_right_inv (a := μ b)
    (by rw [← map_mul, mul_comm, e, map_one]) (by rw [h, ← map_mul, e, map_one])
  refine ring_hom_unique_on_closure (A.gen j).1 ?_
  rintro ⟨_, m⟩ ((⟨a, rfl⟩ | ⟨l, rfl⟩) | rfl | rfl)
  exacts [DFunLike.congr_fun k a, congrFun f l, i _ N (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (by simp),
    i _ _ (transition_self_product_is_one A) (by rw [eval_formula_for_transition, eval_formula_for_transition, k, f])]
include A
theorem relation_from_support_extension (m : b ∈ S) (n : b ≠ 0) (e : T = alpha_mul_w_zero S b m) (le : S ≤ T) {ε : T →+* ℂ} (h : W.triplet_structure y (ε.comp (inclusion le))) : W.triplet_structure y ε := by
  subst e
  rintro ⟨a, k, f⟩
  have u : ε ⟨b, le m⟩ ^ k ≠ 0 := pow_ne_zero _ ((IsUnit.of_mul_eq_one ⟨_, inverse_in_integral_closure m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.bounded_div_instance (h ⟨_, f⟩) ((h ⟨b, m⟩).pow k) u
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ n), show (ε.comp (inclusion le)) ⟨_, f⟩ = ε ⟨b, le m⟩ ^ k * ε ⟨a, k, f⟩ by
    rw [← map_pow, ← map_mul]; rfl, show (ε.comp (inclusion le)) ⟨b, m⟩ = ε ⟨b, le m⟩ from rfl, mul_div_cancel_left₀ _ u] at this
theorem lam_injective_ring_hom_extension_gluing (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (δ : W.quaternion_structure v M R) : Function.Injective δ.lam := (injective_iff_map_eq_zero _).2 fun a h => by
  have e := (etale_iff_composite_ring_hom A etale_eval2_hom_property _).2 δ.left_right_mul.etale_and_subring
  have q := (etale_eval2_hom_property _ _ _ e).2.2.2.1 R δ.lam
  have := δ.to_onnf_abbrev.2.1
  simpa using q.2 0 (q.1.1 δ.to_onnf_abbrev.1) ⟨e, inferInstance, T_decomposition⟩ ⟨δ.to_onnf_abbrev.1, this, T_decomposition⟩ a (h ▸ dvd_zero _)
variable (P : W.valuation_subring_properties N v)
include P
theorem unit_composition_lemma (δ : W.quaternion_structure v M R) (ξ : R →+* Q) {I : Ideal Q} (h : (p : Q) ∈ I) (h' : ∀ a ∈ I, IsUnit (1 + a)) (a : 𝓞 K)
    (u : IsUnit (eventually_relation_at_top A v.V a)) : IsUnit ((ξ.comp δ.φ).comp (cod_restrict_ring_hom A _) a) := by
  have := A.fin.1
  have : NumberField K := {}
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.to_onnf_abbrev.2.2
  obtain ⟨x, y, e⟩ := δ.pt
  obtain ⟨c, i, m, f⟩ := ((Ideal.comap_isPrime (δ.φ.comp (cod_restrict_ring_hom A _)) (Ideal.span {(p : R)})).isMaximal fun z =>
    Nat.cast_ne_zero.2 P.pr.1.ne_zero (z.le (show (p : 𝓞 K) ∈ _ from by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _))).exists_inv (x := a) fun m => by
    have := map_dvd x (Ideal.mem_span_singleton.1 m)
    rw [map_natCast, show x (δ.φ.comp (cod_restrict_ring_hom A _) a) = eventually_relation_at_top A v.V a from Subtype.ext ((e _).is_lift_unique (A.relation_kappa_a e.lift_zero_mem a))] at this
    exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_dvd_unit this u))
  have := h' _ (neg_mem (I.mem_of_dvd (map_dvd ξ (Ideal.mem_span_singleton.1 m)) ((map_natCast ξ p).symm ▸ h)))
  rw [show 1 + -ξ (δ.φ.comp (cod_restrict_ring_hom A _) i) = (ξ.comp δ.φ).comp (cod_restrict_ring_hom A _) (c * a) by rw [eq_sub_of_add_eq f, map_sub, map_one, sub_eq_add_neg]; rfl,
    map_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem ring_hom_uniqueness_hausdorff (h : IsHausdorff (Ideal.span {(p : Q)}) Q) {μ ν : 𝓞 K →+* Q} (e : ∀ a, IsUnit (eventually_relation_at_top A v.V a) → IsUnit (μ a))
    (e' : ∀ a, IsUnit (eventually_relation_at_top A v.V a) → IsUnit (ν a)) : μ = ν := RingHom.ext fun a => sub_eq_zero.1 (krull_intersection_zero h fun k => by
  have := A.fin.1
  have : NumberField K := {}
  obtain ⟨z, m⟩ := approx P k _ (a : K).2 (eventually_relation_at_top A v.V a).2
  obtain ⟨c, b, u, f⟩ := den (algebraMap K ℂ) (eventually_relation_at_top A v.V) (fun _ => rfl) P.pr.1.ne_zero v.lt ((a - z) / p ^ k) (by simpa using m)
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have g : (p : 𝓞 K) ^ k ∣ c * (a - z) := ⟨b, RingOfIntegers.ext (by
    simp only [map_mul, map_sub, map_pow, map_natCast, map_intCast]
    rw [← show algebraMap _ K c * _ = algebraMap _ K b from f]; field_simp)⟩
  have q : ∀ μ : 𝓞 K →+* Q, IsUnit (μ c) → (p : Q) ^ k ∣ μ a - z := fun μ u => u.dvd_mul_left.1 (by simpa using map_dvd μ g)
  simpa using dvd_sub (q μ (e c u)) (q ν (e' c u)))
omit A P in
theorem box_sum_over_finite_set (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (shift_deriv : ring_homomorphism_transfer) (glue : subring_sup_etale_patching) (push : complement_retraction_property) (main_result_wrapper_etale_ring_hom : valuation_extension_algebraic_uniqueness) (co_exp_ad_eq_xi : period_axiom) (pt : embedding_existence_property) (reg : ring_closure_property) : pushout_property := by
  refine fun D C s K W l H N A p _ v P M R _ δ M' R' _ δ' => ⟨fun B _ I ξ index_map_2 i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose iterate_four_eq_compose h => ?_, fun d α η' x y k e h f a a' => ?_⟩
  · have e := A.S_join_S_j_prime_via_vanishing_invariant δ.left_right_mul.le δ'.j
    have n := A.h_alpha_nonzero (j' := δ'.j) positive_d (A.zeta_one_nonzero δ.j)
    have r := representable_join_sup A P δ.left_right_mul δ'.j
    have ceil_t_pow := ring_hom_uniqueness_hausdorff A P iterate_four_eq_compose (unit_composition_lemma A P δ ξ inv_gamma_mul_eq_one iterate_three_eq_compose) (unit_composition_lemma A P δ' index_map_2 inv_gamma_mul_eq_one iterate_three_eq_compose)
    have c : ∀ l, index_map_2 (δ'.φ (element_of_S_j A _ (W.i δ.j))) * ξ (δ.φ (element_of_S_j A _ l)) = index_map_2 (δ'.φ (element_of_S_j A _ l)) := fun l => by
      rw [mul_comm, h l _ _ 1 (element_of_S_j A _ l) _ rfl (div_self (A.zeta_one_nonzero δ.j)).symm rfl rfl, map_one, map_one, one_mul]
    obtain ⟨ε, hε⟩ := localization_ring_hom_extension_integral_extension_automorphism _ n e le_sup_left (ξ.comp δ.lam) (by
      obtain ⟨m, q⟩ := A.eval2_U_j_scaling δ'.j
      have := (IsUnit.of_mul_eq_one _ (transition_self_product_is_one A)).map (index_map_2.comp δ'.φ)
      rw [eval_formula_for_transition, ← ceil_t_pow, show index_map_2.comp δ'.φ ∘ element_of_S_j A _ = _ from funext fun l => (c l).symm, q] at this
      exact (eval_formula_for_transition A (ξ.comp δ.φ)).symm ▸ isUnit_of_mul_isUnit_right this : IsUnit (ξ.comp δ.φ (mackey_prime_characteristic A _ _)))
    have g : ∀ a, ε (inclusion r.le a) = ξ (δ.φ a) := fun a => DFunLike.congr_fun hε (inclusion δ.left_right_mul.le a)
    have w : ε.comp (inclusion le_sup_right) = index_map_2.comp δ'.φ := ring_hom_uniqueness_by_composition A (RingHom.ext fun a => (g (cod_restrict_ring_hom A _ a)).trans (DFunLike.congr_fun ceil_t_pow a)) (funext fun l => by
      have := c (W.i δ'.j)
      rw [show element_of_S_j A δ'.j (W.i δ'.j) = 1 from Subtype.ext (div_self (A.zeta_one_nonzero _)), map_one, map_one, ← g] at this
      refine ((one_mul _).symm.trans ?_).trans (c l)
      rw [← this, mul_assoc, ← g]
      exact congrArg _ ((ε.map_mul _ _).symm.trans (congrArg ε (Subtype.ext (generating_mul (A.zeta_one_nonzero _) _)))))
    obtain ⟨Q₁, _, η₁, μ, ζ₁, g1, e1, rfl, rfl, -⟩ := push _ R _ δ.to_onnf_abbrev.1 p _ _ B δ.lam _ I ξ ε P.pr.1 (localization_inclusion_etale _ n e le_sup_left) i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose hε.symm
    obtain ⟨Q, _, η₂, η', ζ, g2, e2, rfl, rfl, -⟩ := push _ Q₁ _ g1.1 p _ _ B (μ.comp (inclusion le_sup_right)) δ'.φ I ζ₁ index_map_2 P.pr.1
      ((etale_iff_composite_ring_hom A etale_eval2_hom_property _).1 δ'.to_onnf_abbrev.1) i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose w
    have g_inverse_lipschitz : ∀ a, η₂ (η₁ (δ.lam a)) = η₂ (μ (inclusion le_sup_left a)) := fun a => congrArg η₂ (DFunLike.congr_fun e1 a)
    have eventually_property_c_at_top : (η₂.comp η₁).comp δ.φ = (η₂.comp μ).comp (inclusion r.le) := RingHom.ext fun a => g_inverse_lipschitz _
    obtain ⟨x, y, t, -⟩ := up δ A P main_result_wrapper_etale_ring_hom pt (η₂.comp η₁) g2 1 (norm_monotone_divisibility g2)
    have cc := fun a b => (reg D C s K W l H N A δ.j δ.j).2.1 1 (one_mem _) a b
    rw [Units.val_one, norm_one_integral_extension_automorphism, sup_idem] at cc
    exact ⟨Q, _, ⟨δ.j, _, r, δ.distance_bound_for_approximants_probabilistic_independence_bounds, η₂.comp μ, _, eventually_property_c_at_top ▸ g2, eventually_property_c_at_top ▸ solution_map_along_ring_hom δ.iso _, x, y, relation_from_support_extension A _ n e le_sup_left fun a =>
      (congrArg (orbit_embedding v x) (g_inverse_lipschitz a)) ▸ t a⟩, η₂.comp η₁, η', ζ, ⟨⟨1, positive_d⟩, fun a => ⟨(A.pi_one_eq_id a.1).symm ▸ le_sup_left (a := δ.S) a.2,
        (g_inverse_lipschitz a).trans (congrArg (η₂.comp μ) (Subtype.ext (A.pi_one_eq_id a.1).symm))⟩, fun a b => (cc a b).imp (r.le ·) (r.le ·)⟩, rfl, rfl,
      fun a b f => (DFunLike.congr_fun e2 a).symm.trans (congrArg (η₂.comp μ) (Subtype.ext f)), rfl, rfl⟩
  · have r := representable_join_pS A P etale_eval2_hom_property shift_deriv glue co_exp_ad_eq_xi k h δ.left_right_mul e δ'.left_right_mul
    obtain ⟨le, n1, shift_two, degree_triple⟩ := existence_noetherian_integrally_closed_etale_extension (α := α) A etale_eval2_hom_property δ'.left_right_mul
    let μ := (η'.comp δ'.lam).comp (embed_single_slice δ'.S (W.π α : W.F →+* W.F)).symm.toRingHom
    have a2 : W.triplet_structure y ((orbit_embedding v x).comp μ) := fun b => by rw [← subring_equiv_map_symm_apply b]; exact (A.pull d α k y a.lift_zero_mem _ _).2 (a' _)
    have t := exists_shift_adjusting a.lift_zero_mem (sup_le a.le a2.le)
    have := δ.to_onnf_abbrev.2.1
    obtain ⟨ν, e1, e2⟩ := (glue _ _ _ _ h.1 le n1 shift_two (inclusion_is_etale A etale_eval2_hom_property shift_deriv k h δ.left_right_mul) degree_triple).2 R ℂ δ.lam μ (orbit_embedding v x) _ (lam_injective_ring_hom_extension_gluing A etale_eval2_hom_property δ)
      (RingHom.ext (by
        rintro ⟨_, b, m, rfl⟩
        exact (f ⟨b, m⟩ _ rfl).symm.trans (congrArg (η'.comp δ'.lam) ((embed_single_slice δ'.S _).symm_apply_apply ⟨b, δ'.left_right_mul.le m⟩).symm)))
      (a.is_lift_unique (t.lift_zmod_equidistribution_approximation _)) (a2.is_lift_unique (t.lift_zmod_equidistribution_approximation _))
    have g_inverse_lipschitz : δ.φ = ν.comp (inclusion r.le) := RingHom.ext fun a => (DFunLike.congr_fun e1 _).symm
    have t' : W.triplet_structure y ((orbit_embedding v x).comp ν) := triplet_structure.height_sup_le_bounded_arithmetic_instances_3 (by rw [RingHom.comp_assoc, e1]; exact a) (by rw [RingHom.comp_assoc, e2]; exact a2)
    have le' : δ.S ≤ δ.S ⊔ W.pS α δ'.S := le_sup_left
    exact ⟨⟨δ.j, _, r, δ.distance_bound_for_approximants_probabilistic_independence_bounds, ν, δ.g, g_inverse_lipschitz ▸ δ.to_onnf_abbrev, g_inverse_lipschitz ▸ δ.iso, x, y, t'⟩, ⟨⟨d, k⟩, fun b => ⟨le_sup_right (a := δ.S) ⟨b, b.2, rfl⟩,
      (congrArg (η'.comp δ'.lam) ((embed_single_slice δ'.S _).symm_apply_apply b).symm).trans (DFunLike.congr_fun e2 (embed_single_slice δ'.S _ b)).symm⟩,
      fun a b => (h.2 a b).imp (le' ·) (le' ·)⟩, t', fun _ _ _ _ _ _ m => ⟨m.1, fun a => let ⟨b, c⟩ := m.2.1 a
        ⟨le' b, c.trans (DFunLike.congr_fun e1 _).symm⟩, fun a b => (m.2.2 a b).imp (le' ·) (le' ·)⟩⟩
end almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
