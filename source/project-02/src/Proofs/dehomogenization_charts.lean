import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace definition_condition_holds

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem loc_scale {N : ℕ} {S : Type} [CommRing S] [Algebra L S] {G : MvPolynomial (Fin N) L} {e : ℕ}
    (hG : G.IsHomogeneous e) (c : S) (v : Fin N → S) :
    aeval (fun i => c * v i) G = c ^ e * aeval v G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hG (mem_support_iff.mp hd)
    rw [← this]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem eval_minus_constant_in_ideal {N : ℕ} (g : Fin N → L) (P : MvPolynomial (Fin N) L) :
    P - C (aeval g P) ∈
      Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L)) := by
  set I := Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L))
  rw [← Ideal.Quotient.eq]
  have h : Ideal.Quotient.mkₐ L I =
      (Ideal.Quotient.mkₐ L I).comp ((Algebra.ofId L _).comp (aeval g)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, aeval_X, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      MvPolynomial.algebraMap_eq]
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  have := DFunLike.congr_fun h P
  simpa [MvPolynomial.algebraMap_eq] using this

def de_homogenization_alg_hom (V : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (V.M + 1)) : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] V.local_deriv_bound b :=
  aeval fun a => ⟨V.x a / V.x b, ratio_in_localization V b a⟩

theorem de_homogenization_coeval (V : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (V.M + 1)) (P : MvPolynomial (Fin (V.M + 1)) L) :
    (de_homogenization_alg_hom V b P : K) = aeval (fun a => V.x a / V.x b) P := by
  rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, de_homogenization_alg_hom, comp_aeval]
  rfl

theorem de_homogenization_surjective (V : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (V.M + 1)) (c : V.local_deriv_bound b) : ∃ P, de_homogenization_alg_hom V b P = c := by
  have h := c.2
  change (c : K) ∈ Algebra.adjoin L (Set.range fun i => V.x i / V.x b) at h
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, hP⟩ := h
  exact ⟨P, Subtype.ext (by rw [de_homogenization_coeval]; exact hP)⟩

section ev

variable {V : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (V.M + 1)} {y : Fin (V.M + 1) → L}
  (hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
    aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0)

variable (y) in
def analytic_valuation_eval (c : V.local_deriv_bound b) : L := aeval (fun a => y a / y b) (de_homogenization_surjective V b c).choose

include hcp in
theorem chart_coordinate_compatibility (P : MvPolynomial (Fin (V.M + 1)) L) :
    analytic_valuation_eval y (de_homogenization_alg_hom V b P) = aeval (fun a => y a / y b) P := by
  have hQ := (de_homogenization_surjective V b (de_homogenization_alg_hom V b P)).choose_spec
  have h := hcp ((de_homogenization_surjective V b (de_homogenization_alg_hom V b P)).choose - P) (by
    rw [map_sub, ← de_homogenization_coeval, ← de_homogenization_coeval, hQ, sub_self])
  rw [map_sub, sub_eq_zero] at h
  exact h

def chart_to_affine_alg_hom : V.local_deriv_bound b →ₐ[L] L where
  toFun := analytic_valuation_eval y
  map_one' := by rw [← map_one (de_homogenization_alg_hom V b), chart_coordinate_compatibility hcp, map_one]
  map_mul' c d := by
    obtain ⟨P, rfl⟩ := de_homogenization_surjective V b c
    obtain ⟨Q, rfl⟩ := de_homogenization_surjective V b d
    rw [← map_mul, chart_coordinate_compatibility hcp, chart_coordinate_compatibility hcp, chart_coordinate_compatibility hcp, map_mul]
  map_zero' := by rw [← map_zero (de_homogenization_alg_hom V b), chart_coordinate_compatibility hcp, map_zero]
  map_add' c d := by
    obtain ⟨P, rfl⟩ := de_homogenization_surjective V b c
    obtain ⟨Q, rfl⟩ := de_homogenization_surjective V b d
    rw [← map_add, chart_coordinate_compatibility hcp, chart_coordinate_compatibility hcp, chart_coordinate_compatibility hcp, map_add]
  commutes' r := by
    rw [← AlgHom.commutes (de_homogenization_alg_hom V b) r, chart_coordinate_compatibility hcp, AlgHom.commutes]

theorem chart_hom_compatibility (P : MvPolynomial (Fin (V.M + 1)) L) :
    chart_to_affine_alg_hom hcp (de_homogenization_alg_hom V b P) = aeval (fun a => y a / y b) P :=
  chart_coordinate_compatibility hcp P

def int_pair_to_rat_pair : PrimeSpectrum (V.local_deriv_bound b) := ⟨RingHom.ker (chart_to_affine_alg_hom hcp), RingHom.ker_isPrime _⟩

theorem chart_point_membership (c : V.local_deriv_bound b) : c ∈ (int_pair_to_rat_pair hcp).asIdeal ↔ chart_to_affine_alg_hom hcp c = 0 := RingHom.mem_ker

end ev

section loc

variable {V : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (V.M + 1)} (q : PrimeSpectrum (V.local_deriv_bound b))

theorem subalgebra_inclusion : V.local_deriv_bound b ≤ center_subring q := fun _ h => element_in_localization_at_prime q h

def chart_algebra_structure : Algebra (V.local_deriv_bound b) (center_subring q) := (Subalgebra.inclusion (subalgebra_inclusion q)).toRingHom.toAlgebra

attribute [local instance] chart_algebra_structure

theorem sub_fin_succ : IsScalarTower L (V.local_deriv_bound b) (center_subring q) := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem is_localization_at_prime : IsLocalization q.asIdeal.primeCompl (center_subring q) := by
  refine (isLocalization_iff _ _).2 ⟨fun s => ?_, fun r => ?_, fun {a c} h => ?_⟩
  · exact isUnit_iff_exists_inv.2 ⟨⟨((s : V.local_deriv_bound b) : K)⁻¹, inverse_outside_prime_in_localization s.2⟩,
      Subtype.ext (mul_inv_cancel₀ (not_in_span_implies_nonzero s.2))⟩
  · obtain ⟨s, hs, h⟩ := mem_iff_exists_s.1 r.2
    exact ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext (by
      change (r : K) * (s : K) = (s : K) * r
      ring)⟩
  · have h0 := congrArg (fun r : center_subring q => (r : K)) h
    have h' : a = c := Subtype.ext h0
    exact ⟨1, by rw [h']⟩

end loc

attribute [local instance] chart_algebra_structure

theorem h_vanishes_on_U (h_cond_3 : unit_ratio_condition) (abs_fp_eq_fp : dual_number_ring_specialization_property_height_valuation_transfer_2) (h_intro_13 : specialized_aeval_points) : specialization_existence_from_generic_point := by
  intro L K _ _ _ _ V n y hn hy hs
  obtain ⟨b, σ, hyb, hrel⟩ := hs
  have hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
      aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0 :=
    fun P => h_intro_13 L K V y b P hy hyb
  set f : Fin (V.M + 1) → K := fun a => V.x a / V.x b with hf
  set g : Fin (V.M + 1) → L := fun a => y a / y b with hg
  set q := int_pair_to_rat_pair hcp with hq
  have := is_localization_at_prime q
  have := sub_fin_succ q
  have hU : ∀ s : q.asIdeal.primeCompl, IsUnit (chart_to_affine_alg_hom hcp (s : V.local_deriv_bound b)) := fun s =>
    isUnit_iff_ne_zero.2 fun h => s.2 ((chart_point_membership hcp _).2 h)
  let mvpoly_ev_algebraic : center_subring q →ₐ[L] L := IsLocalization.liftAlgHom (M := q.asIdeal.primeCompl) hU
  have ratfunc_eval_quot : ∀ c, mvpoly_ev_algebraic (algebraMap (V.local_deriv_bound b) (center_subring q) c) = chart_to_affine_alg_hom hcp c := fun c =>
    IsLocalization.lift_eq hU c
  have hmul : ∀ (r : center_subring q) (s c : V.local_deriv_bound b), (s : K) * r = c → mvpoly_ev_algebraic r * chart_to_affine_alg_hom hcp s = chart_to_affine_alg_hom hcp c := by
    intro r s c h
    have h' : r * algebraMap _ (center_subring q) s = algebraMap _ _ c :=
      Subtype.ext (by change (r : K) * s = c; rw [mul_comm, h])
    rw [← ratfunc_eval_quot, ← ratfunc_eval_quot, ← map_mul, h']
  let alg_hom_def_2 : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] center_subring q :=
    (IsScalarTower.toAlgHom L (V.local_deriv_bound b) (center_subring q)).comp (de_homogenization_alg_hom V b)
  have h_coeval_eq : ∀ P, (alg_hom_def_2 P : K) = aeval f P := fun P => de_homogenization_coeval V b P
  have ev_algebraic_eq_aeval : ∀ P, mvpoly_ev_algebraic (alg_hom_def_2 P) = aeval g P := fun P => (ratfunc_eval_quot _).trans (chart_hom_compatibility hcp P)
  have hunit : ∀ r : center_subring q, mvpoly_ev_algebraic r ≠ 0 → IsUnit r := by
    intro r h
    obtain ⟨s, hs, hsr⟩ := mem_iff_exists_s.1 r.2
    have hs' : chart_to_affine_alg_hom hcp s ≠ 0 := fun h' => hs ((chart_point_membership hcp _).2 h')
    have hc : chart_to_affine_alg_hom hcp ⟨_, hsr⟩ ≠ 0 := by rw [← hmul r s ⟨_, hsr⟩ rfl]; exact mul_ne_zero h hs'
    have cq_ne_zero : (⟨_, hsr⟩ : V.local_deriv_bound b) ∉ q.asIdeal := fun h' => hc ((chart_point_membership hcp _).1 h')
    have hr0 : (r : K) ≠ 0 := fun h' => not_in_span_implies_nonzero cq_ne_zero (by simp [h'])
    refine isUnit_iff_exists_inv.2 ⟨⟨(r : K)⁻¹, mem_iff_exists_s.2 ⟨⟨_, hsr⟩, cq_ne_zero, ?_⟩⟩,
      Subtype.ext (mul_inv_cancel₀ hr0)⟩
    change (s : K) * r * (r : K)⁻¹ ∈ V.local_deriv_bound b
    rw [mul_inv_cancel_right₀ hr0]
    exact s.2
  let t : Fin n → center_subring q := fun j => alg_hom_def_2 (X (σ j) - C (g (σ j)))
  let z : Fin n → K := fun j => (t j : K)
  have span_range_le_cone : ∀ r : center_subring q, mvpoly_ev_algebraic r = 0 ↔ r ∈ Ideal.span (Set.range t) := by
    intro r
    constructor
    · intro h0
      obtain ⟨s, hs, hsr⟩ := mem_iff_exists_s.1 r.2
      obtain ⟨P, hP⟩ := de_homogenization_surjective V b ⟨_, hsr⟩
      have hPz : aeval g P = 0 := by
        have h1 := hmul r s ⟨_, hsr⟩ rfl
        rw [h0, zero_mul, ← hP, chart_hom_compatibility] at h1
        exact h1.symm
      have aeval_in_k0 := eval_minus_constant_in_ideal g P
      rw [hPz, map_zero, sub_zero] at aeval_in_k0
      have h1 : alg_hom_def_2 P ∈ Ideal.span (Set.range t) := by
        have h2 := Ideal.mem_map_of_mem alg_hom_def_2 aeval_in_k0
        rw [Ideal.map_span] at h2
        refine (Ideal.span_le.2 ?_) h2
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        obtain ⟨subtype_s_mem_T, subtype_mem_t, hsP, h_alg_extension_eq⟩ := hrel i
        have hQ : alg_hom_def_2 (subtype_s_mem_T * (X i - C (y i / y b)) - ∑ j, subtype_mem_t j * (X (σ j) - C (y (σ j) / y b)))
            = 0 := Subtype.ext (by rw [h_coeval_eq]; exact h_alg_extension_eq)
        rw [map_sub, map_mul, map_sum, sub_eq_zero] at hQ
        simp only [map_mul] at hQ
        obtain ⟨w, hw⟩ := (hunit (alg_hom_def_2 subtype_s_mem_T) (by rw [ev_algebraic_eq_aeval]; exact hsP)).exists_left_inv
        have h3 : alg_hom_def_2 (X i - C (g i)) = w * ∑ j, alg_hom_def_2 (subtype_mem_t j) * t j := by
          rw [← hQ, ← mul_assoc, hw, one_mul]
        rw [SetLike.mem_coe, h3]
        exact Ideal.mul_mem_left _ _
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
      have h2 : r * algebraMap _ (center_subring q) s = alg_hom_def_2 P := Subtype.ext (by
        rw [h_coeval_eq, ← de_homogenization_coeval, hP]
        change (r : K) * s = s * r
        ring)
      obtain ⟨w, hw⟩ := (IsLocalization.map_units (center_subring q)
        (⟨s, hs⟩ : q.asIdeal.primeCompl)).exists_right_inv
      have h3 : r = alg_hom_def_2 P * w := by rw [← h2, mul_assoc, hw, mul_one]
      rw [h3]
      exact Ideal.mul_mem_right _ _ h1
    · intro h
      have hle : Ideal.span (Set.range t) ≤ RingHom.ker mvpoly_ev_algebraic := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        simp [t, ev_algebraic_eq_aeval]
      exact hle h
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ r : center_subring q, (r : K) ∈ localization_set V b q ↔ mvpoly_ev_algebraic r = 0 := by
    intro r
    constructor
    · rintro ⟨s, a, hs, ha, h⟩
      have h1 := hmul r s a h
      rw [(chart_point_membership hcp a).1 ha] at h1
      exact (mul_eq_zero.1 h1).resolve_right fun h' => hs ((chart_point_membership hcp _).2 h')
    · intro h0
      obtain ⟨s, hs, hsr⟩ := mem_iff_exists_s.1 r.2
      refine ⟨s, ⟨_, hsr⟩, hs, (chart_point_membership hcp _).2 ?_, rfl⟩
      rw [← hmul r s ⟨_, hsr⟩ rfl, h0, zero_mul]
  have h_deformation : span_closed (V.stalk_image_subring b q) z = localization_set V b q := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      let cr : Fin n → center_subring q := fun i => ⟨c i, mem_iff_exists_s.2 (hc i)⟩
      have h1 : (∑ i, c i * z i) = ((∑ i, cr i * t i : center_subring q) : K) := by
        simp [cr, z]
      rw [h1, house_zero_eq_zero_house_function_and_theta_polynomials]
      exact (span_range_le_cone _).2 (Ideal.mem_span_range_iff_exists_fun.2 ⟨cr, rfl⟩)
    · intro hw
      have h_partial_choice : w ∈ center_subring q := valuation_subring_in_localization q hw
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
        ((span_range_le_cone ⟨w, h_partial_choice⟩).1 ((house_zero_eq_zero_house_function_and_theta_polynomials ⟨w, h_partial_choice⟩).1 hw))
      refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
      have h1 := congrArg Subtype.val hc
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at h1
      exact h1.symm
  have hmax : q.asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (chart_to_affine_alg_hom hcp) fun a => ⟨algebraMap L _ a, by simp⟩
  obtain ⟨D, h_matrix_identity_2, hpres⟩ := h_cond_3 L K V n b q z hn hmax h_deformation
  let polynomial_approximation_and_separation : Fin n → Derivation L (center_subring q) (center_subring q) := fun i => Derivation.mk'
    { toFun := fun r => ⟨D i r, mem_iff_exists_s.2 (hpres q le_rfl i r (mem_iff_exists_s.1 r.2))⟩
      map_add' := fun r s => Subtype.ext (by simp)
      map_smul' := fun c r => Subtype.ext (by simp) }
    (fun r s => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul]))
  have norm_quotient_ge_one : ∀ a i, polynomial_approximation_and_separation a (t i) = if a = i then 1 else 0 := by
    intro a i
    apply Subtype.ext
    change D a (z i) = ((if a = i then (1 : center_subring q) else 0 : center_subring q) : K)
    rw [h_matrix_identity_2.1 a i]
    split_ifs <;> rfl
  have infimum_bound : IsNoetherianRing (V.local_deriv_bound b) := by
    classical
    exact isNoetherianRing_of_fg (R := L) ⟨Finset.univ.image f, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  have : IsNoetherianRing (center_subring q) :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl (center_subring q) infimum_bound
  obtain ⟨-, hK⟩ := abs_fp_eq_fp n L (center_subring q) mvpoly_ev_algebraic t polynomial_approximation_and_separation hunit span_range_le_cone norm_quotient_ge_one
  have : IsFractionRing (center_subring q) K := IsFractionRing.of_field (R := center_subring q) (K := K) fun w => by
    obtain ⟨a, s, ha, hs, -, rfl⟩ := elements_are_fractions V b w
    exact ⟨⟨a, subalgebra_inclusion q ha⟩, ⟨s, subalgebra_inclusion q hs⟩, rfl⟩
  obtain ⟨A, φ, complex_sign_to_zmod2, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hK K
  refine ⟨A, φ, complex_sign_to_zmod2, fun G H e hG hH h_elimination_bound => ?_⟩
  have hxb : V.x b ≠ 0 := V.x_ne b
  have hX : V.x = fun a => V.x b * f a := funext fun a => (mul_div_cancel₀ _ hxb).symm
  have hY : y = fun a => y b * g a := funext fun a => (mul_div_cancel₀ _ hyb).symm
  have scaled_denominator_result : aeval V.x G = V.x b ^ e * aeval f G := by
    conv_lhs => rw [hX]
    exact loc_scale hG _ _
  have h_remaining_21 : aeval V.x H = V.x b ^ e * aeval f H := by
    conv_lhs => rw [hX]
    exact loc_scale hH _ _
  have h_g_exists_2 : aeval y G = y b ^ e * aeval g G := by
    conv_lhs => rw [hY]
    exact loc_scale hG _ _
  have h_aeval_ne_zero_10 : aeval y H = y b ^ e * aeval g H := by
    conv_lhs => rw [hY]
    exact loc_scale hH _ _
  have h_prod_nonneg : aeval g H ≠ 0 := by
    rw [h_aeval_ne_zero_10] at h_elimination_bound
    exact right_ne_zero_of_mul h_elimination_bound
  obtain ⟨v, frame_derivative_formula⟩ := (hunit (alg_hom_def_2 H) (by rw [ev_algebraic_eq_aeval]; exact h_prod_nonneg)).exists_right_inv
  have hv' : aeval f H * (v : K) = 1 := by
    rw [← h_coeval_eq]
    exact congrArg Subtype.val frame_derivative_formula
  have hfH : aeval f H ≠ 0 := left_ne_zero_of_mul_eq_one hv'
  have nat_abs_bound : (v : K) = (aeval f H)⁻¹ := eq_inv_of_mul_eq_one_right hv'
  have hr : ((alg_hom_def_2 G * v : center_subring q) : K) = aeval V.x G / aeval V.x H := by
    rw [Subalgebra.coe_mul, h_coeval_eq, nat_abs_bound, scaled_denominator_result, h_remaining_21]
    field_simp [pow_ne_zero e hxb]
  have h_analytic_eval_2 : mvpoly_ev_algebraic (alg_hom_def_2 H) * mvpoly_ev_algebraic v = 1 := by rw [← map_mul, frame_derivative_formula, map_one]
  rw [ev_algebraic_eq_aeval] at h_analytic_eval_2
  have h_eval_commutes : mvpoly_ev_algebraic (alg_hom_def_2 G * v) = aeval y G / aeval y H := by
    rw [map_mul, ev_algebraic_eq_aeval, eq_inv_of_mul_eq_one_right h_analytic_eval_2, h_g_exists_2, h_aeval_ne_zero_10]
    field_simp [pow_ne_zero e hyb]
  obtain ⟨h, hφ⟩ := homogeneous_form_eval_diophantine_approximation_main_2 (alg_hom_def_2 G * v)
  rw [← hr]
  exact ⟨h, hφ.trans h_eval_commutes⟩

end definition_condition_holds

theorem definition_condition_holds : definition_condition := fun h_cond_3 abs_fp_eq_fp h_intro_13 =>
  definition_condition_holds.h_vanishes_on_U h_cond_3 abs_fp_eq_fp h_intro_13

end bounded_height_framework.height_valuation_transfer
