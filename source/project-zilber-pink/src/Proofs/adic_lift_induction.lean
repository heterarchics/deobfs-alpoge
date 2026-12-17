import Proofs.adic_completion_induction
import Proofs.adic_hensel_lifting
import Proofs.etale_lift_kernel_control
import Proofs.integrality_local_dvr

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Matrix Filter almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
variable {n l m p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : sq_matrix n A}

theorem PerfectoidData.etale_and_subring (r : PerfectoidData p t) : frame_structure_pade_approximation_main p t := fun B _ I c project_onto_lie_g x τ s =>
  by simpa only [RingHom.ext_iff, RingHom.comp_apply, Ideal.Quotient.eq] using
    etale_lift_kernel_control.fixed_point_neighborhood_convergence p m R t r.1 r.2.2 B I c project_onto_lie_g ((Ideal.Quotient.mk I).comp x) τ fun i => Ideal.Quotient.eq.2 (s i)
theorem PerfectoidData.ker_2 (r : PerfectoidData p t) : Prime (p : R) :=
  have := r.2.1
  have := (Ideal.Quotient.mk (Ideal.span {(p : R)})).domain_nontrivial
  (Ideal.span_singleton_prime r.1.1.ne_zero).1 ((Ideal.Quotient.isDomain_iff_prime _).1 r.2.1)
theorem PerfectoidData.prime_implies_char_p_quotient (r : PerfectoidData p t) (hp : p.Prime) : CharP (R ⧸ Ideal.span {(p : R)}) p :=
  have := r.2.1
  (CharP.charP_iff_prime_eq_zero hp).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
theorem good_point_structure_analytic_rigidity_jet_transfer.spectrum_ncard (P : Prime (p : R)) (c : good_point_structure_analytic_rigidity_jet_transfer p η h) : ¬ (p : R) ∣ h := fun d => P.not_dvd_one (c.2.2.1 1
  ((map_natCast η p ▸ map_dvd η d).trans c.2.1.dvd))
theorem main_result_inductive_hypothesis : inductive_hypothesis_master_statement := fun p m R _ t hp r => by
  have := Fact.mk hp
  have := r.prime_implies_char_p_quotient hp
  obtain ⟨pa, _, f, algebraic_extension_formally_etale, amf_construction⟩ := id r
  obtain ⟨_, _, -⟩ := tale_quotient_properties algebraic_extension_formally_etale amf_construction
  have := pa.2
  obtain ⟨φ, ⟨e, -⟩, -⟩ := etale_lift_kernel_control.fixed_point_neighborhood_convergence p m R t pa r.2.2 R _ this (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => t i ^ p) fun i => rfl
  refine ⟨r.ker_2, (prime_regular_adic_complete_implies_domain_integrally_closed r.ker_2 pa.1).1, (prime_regular_adic_complete_implies_domain_integrally_closed r.ker_2 pa.1).2, r.etale_and_subring, ⟨φ, fun f => Ideal.Quotient.eq.1
    (DFunLike.congr_fun e f)⟩, fun S _ η h c => ?_⟩
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := quotient_map_injective_and_localization c.2.1 c.2.2.1 c.2.2.2
  let _ := (Ideal.quotientMap _ η (span_le_comap_span (p := p) η)).toAlgebra
  have r' : PerfectoidData p (η ∘ t) := ⟨c.1, IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (c.spectrum_ncard r.ker_2))), _, RingHom.Etale.stableUnderComposition _ _ algebraic_extension_formally_etale
      (Algebra.Etale.of_isLocalizationAway (Ideal.Quotient.mk _ h)), fun i => congrArg (Ideal.quotientMap _ η (span_le_comap_span η)) (amf_construction i)⟩
  refine ⟨r', (injective_iff_map_eq_zero _).2 fun z e => (discrete_valuation_ring_factorization (π := (p : R))).1 z fun k =>
    dvd_lift_of_regular c.1.1 c.2.2.1 k z (e ▸ dvd_zero _), fun A _ I x _ project_onto_lie_g u => existsUnique_of_exists_of_unique ?_ fun y y' a b => ?_⟩
  · have u' : IsUnit (Ideal.quotientMap (I := .span {(p : R)}) I x ((Ideal.span_singleton_le_iff_mem _).2 (by simpa))
      (Ideal.Quotient.mk _ h)) := u.map (Ideal.Quotient.mk I)
    have k := fun z => IsLocalization.Away.lift_eq (S := S ⧸ Ideal.span {(p : S)}) _ u' (Ideal.Quotient.mk _ z)
    obtain ⟨y, ⟨one_le_y_x, y2⟩, -⟩ := etale_lift_kernel_control.fixed_point_neighborhood_convergence p m S _ c.1 r'.2.2 A I ‹_› project_onto_lie_g ((IsLocalization.Away.lift _ u').comp
      (Ideal.Quotient.mk (.span {(p : S)}))) (fun i => x (t i)) fun i => (k _).symm
    exact ⟨y, r.etale_and_subring.ext project_onto_lie_g (fun z => Ideal.Quotient.eq.1 ((DFunLike.congr_fun one_le_y_x _).trans (k z))) y2⟩
  · have a : ∀ z, y (η z) = x z := DFunLike.congr_fun a
    have b : ∀ z, y' (η z) = x z := DFunLike.congr_fun b
    refine r'.etale_and_subring.ext project_onto_lie_g (fun s => ?_) fun i => (a _).trans (b _).symm
    obtain ⟨k, z, w, e⟩ := c.2.2.2 s
    have e1 := congrArg y e
    have e2 := congrArg y' e
    simp only [map_sub, map_mul, map_pow, map_natCast, a, b] at e1 e2
    rw [← I.unit_mul_mem_iff_mem (u.pow k), show x h ^ k * (y s - y' s) = p * (y w - y' w) by linear_combination e1 - e2]
    exact I.mul_mem_right _ project_onto_lie_g
theorem lift_conjugation_transfer (hp : p.Prime) {t' : Fin m → S} (r : PerfectoidData p t') (e : frame_structure_pade_approximation_main p t) (e' : frame_structure_pade_approximation_main p (η ∘ t)) {φ : R →+* R} (c : Lift p φ) :
    ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ := by
  obtain ⟨ψ, k⟩ := (main_result_inductive_hypothesis p m S t' hp r).2.2.2.2.1
  have := r.1.2
  obtain ⟨φ', ⟨a, b⟩, -⟩ := e' S _ this (Ideal.mem_span_singleton_self _) ψ (fun i => η (φ (t i))) fun i => by
    simpa using neg_mem (lift_ring_homomorphism_compat (x := η) k c (t i))
  have k' : Lift p φ' := fun f => by simpa using add_mem (a f) (k f)
  exact ⟨φ', k', e.ext (Ideal.mem_span_singleton_self _) (lift_ring_homomorphism_compat k' c) b⟩
theorem condition_preserved_under_map_adic_completion_fundamentals (d : jacobian_criterion_structure A) (a : strict_weight_vanishing H μ M) : strict_weight_vanishing H μ (M.map d) := fun i j c => (congrArg d (a i j c)).trans (map_zero d)
theorem auxiliary_uniqueness_inductive_claim : uniqueness_part_inductive_claim := fun _ _ H s => (lift_preserves_property_probabilistic_independence_bounds s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' property_N proper_subgroup_existence fl => by
  have := o'.pad.2
  have := Fact.mk hp
  have G := (g.2 p μ hp l w).2 S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have J : IsUnit (of fun i j => b.d i (η (a.t j))).det := by
    refine isUnit_of_mul_isUnit_left (y := (of fun i j => (k⁻¹ *ᵥ fun c => η (a.A i c)) (e j).1).det) ?_
    rw [← det_mul]
    convert he using 2
    ext i j
    have q : ∀ v, (matrix_mv_polynomial_entries H μ S *ᵥ ad H.L S v *ᵥ G.h) (e j).1 = v (e j).1 := fun v => by
      rw [L.ad_antisymmetric_simultaneous_diagonalization_lie _ G.h, G.ad_h_maps_to_mu]; simp [matrix_mv_polynomial_entries, weight_diagonal_matrix, mulVec_diagonal, (e j).2.1]
    have := congrArg (fun M => (matrix_mv_polynomial_entries H μ S *ᵥ (k⁻¹ * M) *ᵥ G.h) (e j).1) (fl i)
    simp only [mul_add, nonsing_inv_mul_cancel_left _ _ (bounded_det_F property_N), ← mul_assoc k⁻¹ _ k, (action_inverse_id property_N).1.2,
      nonsing_inv_mul_cancel_right _ _ (bounded_det_F property_N), add_mulVec, mulVec_add, G.pred_implies_annihilates_fGh (relation_mul_limit_integral_valuation (product_inverse_in_S proper_subgroup_existence (bounded_det_F property_N)) (condition_preserved_under_map_adic_completion_fundamentals _ proper_subgroup_existence)),
      zero_add, q] at this
    simpa [o'.dt, mulVec_sum, mulVec_smul, mul_apply, ite_apply] using this.symm
  have e' : frame_structure_pade_approximation_main p (η ∘ a.t) := o'.etale_and_subring.epsilon_ratio_multiplicative o'.dt J
  obtain ⟨-, _, f, algebraic_extension_formally_etale, amf_construction⟩ := id r
  obtain ⟨-, _, f', ceil_bound, ft'⟩ := id r'
  have := r'.prime_implies_char_p_quotient hp
  refine ⟨J, fun z d => by_contra fun c => ?_, fun φ => lift_conjugation_transfer hp r' o.etale_and_subring e', fun V _ _ x x' _ u v =>
    (tale_quotient_properties ceil_bound ft').2.2.1.elim fun _ y => e'.unit_avoidance_subset y u fun i => DFunLike.congr_fun v _⟩
  obtain ⟨Q, q, y⟩ := (tale_quotient_properties algebraic_extension_formally_etale amf_construction).2.2.2 z c
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 y
  refine e'.indep_2 (Ideal.Quotient.mk (.span {(p : S)})) q ?_
  rw [show MvPolynomial.aeval (η ∘ a.t) Q = η (MvPolynomial.aeval a.t Q) from
    ((MvPolynomial.map_aeval _ η Q).trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)).symm, ← y, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (d.mul_left _) (dvd_mul_left _ _)⟩

theorem specialization_commutes_with_map_adic_completion_fundamentals (τ : A →+* S) : τ (filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ M) = filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ (M.map τ) := τ.map_det _
theorem has_sum_mul_pair (c : ∀ i j k, H.wt i ⬝ᵥ μ = 1 → H.wt j ⬝ᵥ μ = 1 → H.wt k ⬝ᵥ μ ≠ 1 → M i k * N k j = 0) :
    filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ (M * N) = filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ M * filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ N := (congrArg det (Matrix.ext fun i j => by
  rw [submatrix_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := .univ) fun (k : {k // ¬ H.wt k ⬝ᵥ μ = 1}) _ => c _ _ _ i.2 j.2 k.2, add_zero]; rfl)).trans (det_mul _ _)
theorem specialization_multiplicative_weight_bound (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (f : strict_weight_vanishing H μ N) : filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ (M * N) = filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ M * filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ N :=
  has_sum_mul_pair fun _ j k _ a b => mul_eq_zero_of_right _ (f k j (by have := abs_le.1 (w k); omega))
theorem specialization_is_unit (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : weight_condition_and_lattice_diff H Λ M) (f : strict_weight_vanishing H μ M) : IsUnit (filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ M) :=
  isUnit_of_mul_isUnit_right (x := filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ M⁻¹) (by
    rw [← specialization_multiplicative_weight_bound w f, nonsing_inv_mul _ (bounded_det_F a), filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant, submatrix_one _ Subtype.val_injective, det_one]; exact isUnit_one)
theorem base_case_specialization {a : matrix_inverse_data n m R} {I : Ideal A} {x : R →+* A} : weight_decomposition_data H a I x x 1 := by
  refine ⟨fun _ => by simp, fun J => if J = 0 then 1 else 0, fun J => ?_, fun j => (eventually_gt_atTop 0).mono fun N z r c => ?_⟩
  · by_cases c : J = 0
    · simp [c]
    · simp only [if_neg c, sub_self, smul_zero]; exact (polynomial_function_family.monomial_at_zero_is_zero c).symm
  · rw [Finset.sum_eq_single_of_mem 0 (by simpa using fun _ => z) fun J _ c => by simp only [if_neg c, zero_smul],
      show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] from
        List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
    simp [filtration_structure_module_map_teichmuller_2.cons_vector]
theorem lift_factorization_existence : valuation_agreement_on_range := fun _ _ H s => (lift_preserves_property_probabilistic_independence_bounds s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ => by
  have o := lift_condition_for_members ok
  have p2 : p ≠ 2 := by have := (g.2 p μ hp l w).1; omega
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := ok.wn
  refine ⟨?_, fun φ x e => ⟨1, e ▸ base_case_specialization, (one_mul _).symm⟩, ?_, fun f => ?_, fun u => ?_⟩
  · rintro m' b η k _ galois_span fl ⟨Y₀, t₀, rfl⟩ cm B _ ψ x _ _ pa p_lifts_to_ring ⟨Y₁, t₁, rfl⟩ ⟨Y₂, t₂, rfl⟩
    have h := prime_span_self_condition hp p2 pa
    obtain ⟨Y₃, t₃, -⟩ := o.unique_transition_matrix hp h (x := (x.comp b.φ).comp η) (x' := (ψ.comp x).comp η) fun f => t₁.1 (η f)
    have z := lift_ideal_map x (span_t_le_R_one x) t₀
    rw [commutes_with_all_tovs, (o.unique_transition_matrix hp h t₂.1).unique t₂ (o.transition_matrix_transitivity hp h z.1 z t₃.1 t₃), show a.G.map (x.comp η) = (a.G.map η).map x from rfl,
      mul_assoc Y₃, mul_assoc Y₃, ← Matrix.map_mul, ← Matrix.map_mul, cm, Matrix.map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) ((lift_condition_for_members galois_span).transition_matrix_ring_homomorphism_compat hp h t₁.1 t₁ o fl t₃)
  · rintro φ x _ _ f pa p_lifts_to_ring ⟨Y, y, rfl⟩ ⟨k', -, rfl⟩ property_N proper_subgroup_existence cm
    have a' := map_weight_support_and_adic_conditions_3 property_N φ
    refine ⟨⟨fun z => by
      simpa only [cm.trans rfl, nonsing_inv_mul_cancel_left _ _ (bounded_det_F a')] using relation_mul_limit_integral_valuation (product_inverse_in_S (quotient_ker_map_first proper_subgroup_existence φ) (bounded_det_F a')) (relation_mul_limit_integral_valuation z proper_subgroup_existence),
      fun z => cancel_2 proper_subgroup_existence (bounded_det_F property_N).isRegular (cm.symm ▸ relation_mul_limit_integral_valuation (quotient_ker_map_first proper_subgroup_existence φ) z)⟩, ?_⟩
    obtain ⟨u, hu⟩ := specialization_is_unit w a' (quotient_ker_map_first proper_subgroup_existence φ)
    obtain ⟨v, boolean_component_weight⟩ := specialization_is_unit w property_N proper_subgroup_existence
    refine ⟨u⁻¹ * v, u.isUnit.dvd_mul_left.1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)⟩
    have := congrArg (fun M => Ideal.Quotient.mk (.span {(p : A)}) (filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ M)) cm
    beta_reduce at this
    rw [specialization_multiplicative_weight_bound w proper_subgroup_existence, map_mul, specialization_commutes_with_map_adic_completion_fundamentals, specialization_commutes_with_map_adic_completion_fundamentals (M := _ * _), Matrix.map_mul, 
      show Y.map (Ideal.Quotient.mk (.span {(p : A)})) = (1 : sq_matrix _ A).map (Ideal.Quotient.mk _) from
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((o.implies_conditions hp (prime_span_self_condition hp p2 pa) y.1 y).2 i j)),
      ← Matrix.map_mul, one_mul, Matrix.map_mul, has_sum_mul_pair (N := (weight_condition_commute_frobenius p H μ A * k').map (Ideal.Quotient.mk (.span {(p : A)}))) fun i j r _ _ z => mul_eq_zero_of_right _
        ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (by
          rw [weight_condition_commute_frobenius, diagonal_mul]; exact (dvd_pow_self _ (by have := abs_le.1 (w r); omega)).mul_right _))] at this
    simp only [← specialization_commutes_with_map_adic_completion_fundamentals] at this hu
    rw [← hu, ← boolean_component_weight] at this
    rw [mul_sub, Units.val_mul, mul_assoc, u.mul_inv_cancel_left, map_sub, map_mul, map_mul, ← this, mul_comm, sub_self]
  · rw [matrix_left_inverse, show filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ (weight_condition_commute_frobenius p H μ R * k) = filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ k from congrArg det (Matrix.ext fun i j => by simp [weight_condition_commute_frobenius, i.2])]
    exact specialization_is_unit w matrix_right_inverse fun i j c => (o.pad.1.pow _).1 ((diagonal_mul _ k i j).symm.trans
      ((congrFun₂ matrix_left_inverse i j).symm.trans ((f i j c).trans (mul_zero _).symm)))
  have G := (g.2 p μ hp l w).2 R _ o.pad.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨Z, ⟨integer_matrix_one, total_scale⟩, -⟩ := G.tower_one_lower_bound (action_inverse_id matrix_right_inverse) (G.unit_det_neg_mu_implies_unit_inverse matrix_right_inverse (by rwa [matrix_left_inverse, det_product_identity_weight_support_and_adic_conditions] at u))
  have y : a.G * (k⁻¹ * ex H Z) = ex H ((p : R) • Z) * weight_condition_commute_frobenius p H μ R := by
    rw [matrix_left_inverse, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F matrix_right_inverse), G.mul_ex_right integer_matrix_one]
  have d : strict_weight_vanishing H μ (weight_condition_commute_frobenius p H μ R) := fun i j c => diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) c.ne)
  have q : ∀ Y, strict_weight_vanishing H μ (Y * ex H ((p : R) • Z)) ↔ strict_weight_vanishing H μ (Y * a.G) := fun Y =>
    ⟨fun z => cancel_2 total_scale (bounded_det_F (bounded_mul_F (action_inverse_id matrix_right_inverse) (G.ex_mul_vec_eq_id integer_matrix_one))).isRegular (by rw [mul_assoc, y, ← mul_assoc]; exact relation_mul_limit_integral_valuation z d),
      fun z => cancel_2 d (by rw [weight_condition_commute_frobenius, det_diagonal, Finset.prod_pow_eq_pow_sum]; exact o.pad.1.pow _)
        (by rw [mul_assoc, ← y, ← mul_assoc]; exact relation_mul_limit_integral_valuation z total_scale)⟩
  obtain ⟨e, he⟩ := ok.global_lift_condition
  exact (existsUnique_congr fun φ => ⟨fun ⟨b, Y, c, d⟩ => ⟨fun f => by simpa using add_mem (b f) (ok.pad.2 f), _, ⟨Y, c, rfl⟩,
    (q Y).1 d⟩, fun ⟨_, _, ⟨Y, c, e⟩, d⟩ => ⟨c.1, Y, c, (q Y).2 (e ▸ d :)⟩⟩).1 (o.action_identity_compat hp (prime_span_self_condition hp p2 o.pad) G e he a.φ Z integer_matrix_one)⟩

end almost_complex_lattice_automorphic.weight_decomposition_data
