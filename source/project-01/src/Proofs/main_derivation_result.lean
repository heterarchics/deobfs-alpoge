module
public import Proofs.unit_ball_integral_closure
public import Proofs.valuation_subring_characterization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Algebraic.Integral

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_specialization_derivations

open IsDedekindDomain NumberField main_derivation_theorem
open scoped WithZero

public theorem main_derivation_result : main_derivation_theorem := by
  intro hloc L K _ _ _ _ g δ l w u D hl h_log_height_9 hu hfin hδ h_dual_deriv_2
  classical
  set F := IntermediateField.adjoin L (Set.range u)
  haveI : FiniteDimensional F K := hfin
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  obtain ⟨O, hO, h_extension_5, hq⟩ := valuation_subring_extension_property_holds L K g u w hu inferInstance
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have h_val_lt_one_14 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hrank := (hq π pi_ne_zero_2 h_val_lt_one_14).2
  have valuation_lt_one_5 : w.valuation L (l : L) < 1 := by
    have h := (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_log_height_9
    simpa using h
  have hD : ∀ j k, D j (u k) ∈ ({0, 1} : Set K) := fun j k => by
    rw [h_dual_deriv_2]; split_ifs <;> simp
  let G : ValuationSubring F := O.comap (algebraMap F K)
  haveI : IsDiscreteValuationRing G :=
    discrete_valuation_ring_from_adjoin u w π O hu hO h_extension_5 pi_ne_zero_2 h_val_lt_one_14 hrank
  letI : Algebra G K := ((algebraMap F K).comp (algebraMap G F)).toAlgebra
  haveI : IsScalarTower G F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := integralClosure G K
  haveI : IsDedekindDomain C := integralClosure.isDedekindDomain G F K
  haveI : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  haveI : Module.Finite G C := IsIntegralClosure.finite G F K C
  have h_is_algebraic_3 : ∀ y : K, y ∈ F → y ∈ O → y ∈ C := fun y hy h_key_input =>
    (integralClosure G K).algebraMap_mem (⟨⟨y, hy⟩, h_key_input⟩ : G)
  have hrange : ∀ z : K, z ∈ (algebraMap C K).range ↔ z ∈ C := fun z =>
    ⟨by rintro ⟨c, rfl⟩; exact c.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have algebra_map_in_f : ∀ c : L, algebraMap L K c ∈ F := fun c => IntermediateField.algebraMap_mem F c
  have tensor_lsmul_eq : ∀ i, u i ∈ F := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have h_aeval_in_f : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval u P ∈ F := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (algebra_map_in_f _) (prod_mem fun i _ => pow_mem (tensor_lsmul_eq i) _)
  have u_in_o : ∀ i, u i ∈ O := fun i => by
    have h := (hO (MvPolynomial.X i)).2 (fun d => by
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at h
  have aeval_in_c : ∀ P ∈ unit_ball_subring_unit_ball_integral_closure w g, MvPolynomial.aeval u P ∈ C := fun P hP =>
    h_is_algebraic_3 _ (h_aeval_in_f P) ((hO P).2 hP)
  have coeff_val_le_one : ∀ P : MvPolynomial (Fin g) L, (∀ d, w.valuation L (P.coeff d) ≤ 1) →
      (∃ d, w.valuation L (P.coeff d) = 1) → (MvPolynomial.aeval u P)⁻¹ ∈ C := fun P hP hP1 =>
    h_is_algebraic_3 _ (inv_mem (h_aeval_in_f P)) (inverse_of_aeval_in_valuation_subring u w π O hO pi_ne_zero_2 h_val_lt_one_14 hrank P hP hP1)
  have h_pi_base_change : algebraMap L K π ∈ F := algebra_map_in_f π
  have pi_in_ring : algebraMap L K π ∈ O := (h_extension_5 π).2 h_val_lt_one_14.le
  let g_elem : G := ⟨⟨_, h_pi_base_change⟩, pi_in_ring⟩
  have in_maximal_ideal : g_elem ∈ IsLocalRing.maximalIdeal G := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, ratio_le_sum_cross⟩
    have h1 : ((((v⁻¹ : Gˣ) : G) : F) : K) ∈ O := ((v⁻¹ : Gˣ) : G).2
    have h2 : algebraMap L K π * ((((v⁻¹ : Gˣ) : G) : F) : K) = 1 := by
      have h := congrArg (fun z : G => ((z : F) : K)) v.mul_inv
      rw [ratio_le_sum_cross] at h
      exact h
    have h3 : (algebraMap L K π)⁻¹ ∈ O := by
      rw [inv_eq_of_mul_eq_one_right h2]; exact h1
    rw [← map_inv₀, h_extension_5, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
      WithZero.exp_le_one_iff] at h3
    norm_num at h3
  have h_val_lt_one : ∀ v : HeightOneSpectrum C, v.valuation K (algebraMap L K π) < 1 := by
    intro v
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    haveI : (v.asIdeal.under G).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal v.asIdeal
    have hmax : v.asIdeal.under G = IsLocalRing.maximalIdeal G := IsLocalRing.eq_maximalIdeal this
    have hmem : algebraMap G C g_elem ∈ v.asIdeal := by
      have h : g_elem ∈ v.asIdeal.under G := hmax ▸ in_maximal_ideal
      exact h
    exact (v.valuation_lt_one_iff_mem (K := K) (algebraMap G C g_elem)).2 hmem
  have fderiv_of_smooth_map_differentiable : ∀ j, ∀ x ∈ C, (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D j x ∈ C := by
    intro j x hx
    rw [← hrange]
    exact valuation_range_under_derivation hloc w u hl valuation_lt_one_5 hu hfin hδ hπ C
      (fun c hc => (hrange _).2 (h_is_algebraic_3 _ (algebra_map_in_f c) ((h_extension_5 c).2 hc)))
      (fun i => (hrange _).2 (h_is_algebraic_3 _ (tensor_lsmul_eq i) (u_in_o i)))
      (fun P hP hP1 => (hrange _).2 (coeff_val_le_one P hP hP1)) h_val_lt_one (D j) (hD j) ((hrange x).2 hx)
  obtain ⟨n, c, hc⟩ := Module.Finite.exists_fin (R := G) (M := C)
  have h_deformation : ∀ z : C, ∃ a : Fin n → G, ∑ i, a i • c i = z := fun z => by
    have h : z ∈ Submodule.span G (Set.range c) := hc ▸ Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun G).1 h
  have hcoe : ∀ a : Fin n → G,
      (((∑ i, a i • c i : C)) : K) = ∑ i, ((a i : F) : K) * (c i : K) := by
    intro a
    rw [AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SetLike.val_smul, Algebra.smul_def]
    rfl
  have hgen : ∀ k : Fin n, ∃ (S : MvPolynomial (Fin g) L)
      (P : Polynomial (MvPolynomial (Fin g) L)),
      S ∈ unit_ball_subring_unit_ball_integral_closure w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧ P.Monic ∧
      (∀ i, P.coeff i ∈ unit_ball_subring_unit_ball_integral_closure w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * c k) = 0 := by
    intro k
    obtain ⟨p, pm_intertwining_2, hp⟩ := (mem_integralClosure_iff G K).1 (c k).2
    refine lift_monic_root_to_multivariate w u O hO h_extension_5 hπ hrank hu (p.map (algebraMap G K))
      (pm_intertwining_2.map _) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]; exact ⟨((p.coeff i : G) : F).2, (p.coeff i).2⟩
    · rw [Polynomial.eval_map]; exact hp
  choose S P hS hS1 p_eq_maximal_ideal hPc h_t_3 using hgen
  let b : Fin n → K := fun k => MvPolynomial.aeval u (S k) * c k
  have h_base_param_eq : ∀ k, b k ∈ C := fun k => mul_mem (aeval_in_c _ (hS k)) (c k).2
  have cover_by_balls_2 : ∀ k, MvPolynomial.aeval u (S k) ≠ 0 := fun k =>
    aeval_nonzero_from_unit_coefficient w u hu (hS1 k)
  have h_exists_a : ∀ t : Fin g × Fin n, ∃ a : Fin n → G,
      (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D t.1 (b t.2) =
        ∑ i, ((a i : F) : K) * (c i : K) := by
    intro t
    obtain ⟨a, ha⟩ := h_deformation ⟨_, fderiv_of_smooth_map_differentiable t.1 _ (h_base_param_eq t.2)⟩
    exact ⟨a, by rw [← hcoe, ha]⟩
  choose a ha using h_exists_a
  choose s p hs hs1 hp homogeneous_submodule_as_span using fun sc_inv_lam_pow_c : (Fin g × Fin n) × Fin n =>
    integral_element_clears_denominator_unit_ball_integral_closure w u O hO hu ((a sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2 : G) : F).2 (a sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2).2
  have poly_statement : ∀ P Q : MvPolynomial (Fin g) L,
      (P ∈ unit_ball_subring_unit_ball_integral_closure w g ∧ ∃ d, w.valuation L (P.coeff d) = 1) →
      (Q ∈ unit_ball_subring_unit_ball_integral_closure w g ∧ ∃ d, w.valuation L (Q.coeff d) = 1) →
      (P * Q ∈ unit_ball_subring_unit_ball_integral_closure w g ∧ ∃ d, w.valuation L ((P * Q).coeff d) = 1) :=
    fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      unit_coefficient_product_of_polys w u O hO h_extension_5 hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩
  have h_prim_witness : ∀ t : Finset (Fin n), (∏ k ∈ t, S k) ∈ unit_ball_subring_unit_ball_integral_closure w g ∧
      ∃ d, w.valuation L ((∏ k ∈ t, S k).coeff d) = 1 := fun t =>
    unit_coefficient_finite_product w u O hO h_extension_5 hπ hrank hu t S fun k _ => ⟨hS k, hS1 k⟩
  have finset_product_bound : ∀ t : Finset ((Fin g × Fin n) × Fin n),
      (∏ sc_inv_lam_pow_c ∈ t, s sc_inv_lam_pow_c) ∈ unit_ball_subring_unit_ball_integral_closure w g ∧
      ∃ d, w.valuation L ((∏ sc_inv_lam_pow_c ∈ t, s sc_inv_lam_pow_c).coeff d) = 1 := fun t =>
    unit_coefficient_finite_product w u O hO h_extension_5 hπ hrank hu t s fun sc_inv_lam_pow_c _ => ⟨hs sc_inv_lam_pow_c, hs1 sc_inv_lam_pow_c⟩
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin g) L, h = (∏ k, S k) * ∏ sc_inv_lam_pow_c, s sc_inv_lam_pow_c := ⟨_, rfl⟩
  have h_coeff_bound := hh ▸ poly_statement _ _ (h_prim_witness Finset.univ) (finset_product_bound Finset.univ)
  have forall_k_prop : ∀ k,
      (MvPolynomial.aeval u (S k))⁻¹ ∈ generated_subring_valuation_specialization_derivations w u (MvPolynomial.aeval u h) b := by
    intro k
    have h_prod_bound := poly_statement _ _ (h_prim_witness (Finset.univ.erase k)) (finset_product_bound Finset.univ)
    have e : h = S k * ((∏ k' ∈ Finset.univ.erase k, S k') * ∏ sc_inv_lam_pow_c, s sc_inv_lam_pow_c) := by
      rw [hh, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [e]
    exact inverse_aeval_in_integral_closure w u b _ _ h_prod_bound.1 (aeval_nonzero_from_unit_coefficient w u hu h_prod_bound.2)
  have h_inv_in_set : ∀ sc_inv_lam_pow_c, (MvPolynomial.aeval u (s sc_inv_lam_pow_c))⁻¹ ∈
      generated_subring_valuation_specialization_derivations w u (MvPolynomial.aeval u h) b := by
    intro sc_inv_lam_pow_c
    have h_prod_bound := poly_statement _ _ (h_prim_witness Finset.univ) (finset_product_bound (Finset.univ.erase sc_inv_lam_pow_c))
    have e : h = s sc_inv_lam_pow_c * ((∏ k, S k) * ∏ j_is_integral ∈ Finset.univ.erase sc_inv_lam_pow_c, s j_is_integral) := by
      rw [hh, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ sc_inv_lam_pow_c)]; ring
    rw [e]
    exact inverse_aeval_in_integral_closure w u b _ _ h_prod_bound.1 (aeval_nonzero_from_unit_coefficient w u hu h_prod_bound.2)
  have hcb : ∀ i, (c i : K) = (MvPolynomial.aeval u (S i))⁻¹ * b i := fun i => by
    simp only [b]; field_simp [cover_by_balls_2 i]
  refine ⟨h, n, b, P, h_coeff_bound.1, h_coeff_bound.2, aeval_nonzero_from_unit_coefficient w u hu h_coeff_bound.2,
    fun k => ⟨p_eq_maximal_ideal k, fun i => hPc k i, h_t_3 k⟩, ?_, ?_⟩
  ·
    intro x
    have h_is_algebraic_13 : IsAlgebraic G x :=
      (IsFractionRing.isAlgebraic_iff G F K).2 (Algebra.IsAlgebraic.isAlgebraic x)
    obtain ⟨y, hy0, hyx⟩ := h_is_algebraic_13.exists_integral_multiple
    obtain ⟨a', ha'⟩ := h_deformation ⟨_, hyx⟩
    have y_hyp : ((y : F) : K) ≠ 0 := fun h0 => hy0 (Subtype.ext (Subtype.ext h0))
    have ex : x = ((y : F) : K)⁻¹ * ∑ i, ((a' i : F) : K) * (c i : K) := by
      rw [← hcoe, ha']
      change x = _ * (y • x)
      rw [Algebra.smul_def]
      change x = ((y : F) : K)⁻¹ * (((y : F) : K) * x)
      field_simp
    change is_integral_element_unit_ball_integral_closure _ x
    rw [ex]
    have forall_z_property : ∀ z : G,
        is_integral_element_unit_ball_integral_closure (generated_subring_valuation_specialization_derivations w u (MvPolynomial.aeval u h) b) ((z : F) : K) := by
      intro z
      obtain ⟨sz, primrec_list_int_get, log_height_upper_bound_height_bounds_and_monotonicity, h_one_le_sz, hpz, hz_mem⟩ := integral_element_clears_denominator_unit_ball_integral_closure w u O hO hu ((z : F)).2 z.2
      exact ⟨_, aeval_in_integral_closure_unit_ball_integral_closure w u _ b hpz, _, aeval_in_integral_closure_unit_ball_integral_closure w u _ b log_height_upper_bound_height_bounds_and_monotonicity,
        aeval_nonzero_from_unit_coefficient w u hu h_one_le_sz, hz_mem⟩
    refine (forall_z_property y).inv_2.mul (is_integral_element_unit_ball_integral_closure.G_sum _ _ fun i _ => (forall_z_property (a' i)).mul ?_)
    exact ⟨b i, generator_b_in_integral_closure w u _ b i, _, aeval_in_integral_closure_unit_ball_integral_closure w u _ b (hS i), cover_by_balls_2 i,
      mul_comm _ _⟩
  ·
    intro j k
    rw [show D j (b k) = D (j, k).1 (b (j, k).2) from rfl, ha (j, k)]
    refine Subring.sum_mem _ fun i _ => ?_
    have transcendence_basis_implies_intermediate_field_generation : MvPolynomial.aeval u (s ((j, k), i)) ≠ 0 :=
      aeval_nonzero_from_unit_coefficient w u hu (hs1 ((j, k), i))
    have e1 : ((a (j, k) i : F) : K) =
        MvPolynomial.aeval u (p ((j, k), i)) * (MvPolynomial.aeval u (s ((j, k), i)))⁻¹ := by
      rw [← homogeneous_submodule_as_span ((j, k), i)]; field_simp
    rw [e1, hcb i]
    exact mul_mem (mul_mem (aeval_in_integral_closure_unit_ball_integral_closure w u _ b (hp _)) (h_inv_in_set _))
      (mul_mem (forall_k_prop i) (generator_b_in_integral_closure w u _ b i))

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_specialization_derivations
