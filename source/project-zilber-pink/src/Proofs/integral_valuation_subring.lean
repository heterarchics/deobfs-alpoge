import Proofs.valuation_subring_frobenius
import Proofs.valuation_integral_approximation
import Proofs.valuation_galois_descent

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.arithmetic_galois_representation_data.valuation_subring_integral_elements_2
open structure_equiv_lift almost_complex_lattice_automorphic.cell_lifting_data.T Matrix

theorem integral_elem_maps_into_valuation_subring {R Ω : Type} [CommRing R] [Field Ω] (δ : R →+* Ω) (U : ValuationSubring Ω) {S : Subring R} (h : S ≤ U.toSubring.comap δ)
    {g : R} (hg : IsIntegral S g) : δ g ∈ U := by
  let _ := (δ.comp S.subtype).toAlgebra
  exact integral_element_in_valuation_subring_valuation_galois_descent (hg.map_of_comp_eq (RingHom.id S) δ rfl) U fun a => h a.2

variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {σ : Type} {x : σ → T.R}
  (hz : ∀ i, IsIntegral (Subring.closure ((T.ring_hom_agreement_on_vanishing_elements V K : Set T.R) ∪ Set.range x)) (m.z i))
include hz

theorem pull (δ : T.R →+* T.Ω) (U : ValuationSubring T.Ω) (h1 : ∀ c : algebraic_closure_Q_in_C, c.1 ∈ V → δ (algebraMap algebraic_closure_Q_in_C T.R c) ∈ U)
    (h2 : ∀ j, δ (x j) ∈ U) {g : T.R} (hg : IsIntegral (m.A V ⊤) g) : δ g ∈ U := by
  refine integral_elem_maps_into_valuation_subring δ U (Subring.closure_le.mpr ?_) hg
  rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
  · exact h1 c hc.1
  refine integral_elem_maps_into_valuation_subring δ U (Subring.closure_le.mpr ?_) (hz i)
  rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
  exacts [h1 c hc.1, h2 i]

theorem alg_indep_valuation_equiv [Algebra algebraic_closure_Q_in_C T.Ω] [IsScalarTower algebraic_closure_Q_in_C T.R T.Ω] (hx : AlgebraicIndependent algebraic_closure_Q_in_C fun j => T.ι (x j))
    (xA : ∀ j, x j ∈ m.A V ⊤) (p_prime_in_ring : (m.closure_transfer_across_spans V ⊤).IsPrime) (w : ValuationSubring T.Ω) :
    quadratic_form_bound_span (V.comap (algebraMap algebraic_closure_Q_in_C ℂ)) (fun j => T.ι (x j)) w ↔ m.height_bound_system V w := by
  set O := V.comap (algebraMap algebraic_closure_Q_in_C ℂ)
  let o : O →+* m.A V ⊤ := ((algebraMap algebraic_closure_Q_in_C T.R).comp O.subtype).codRestrict _ fun c => span_le_A (mem_span_iff_algebra_map.mpr ⟨c, c.2, rfl⟩)
  let θ := MvPolynomial.eval₂Hom o fun j => ⟨x j, xA j⟩
  have h_eval_c : ∀ c, θ (.C c) = o c := MvPolynomial.eval₂Hom_C _ _
  have theta_equiv : ∀ q, T.ι (θ q).1 = MvPolynomial.aeval (fun j => T.ι (x j)) (q.map O.subtype) :=
    RingHom.congr_fun (f := (T.ι.comp (m.A V ⊤).subtype).comp θ)
      (g := (MvPolynomial.aeval fun j => T.ι (x j)).toRingHom.comp (MvPolynomial.map O.subtype))
      (MvPolynomial.ringHom_ext (fun c => by
        show T.ι (θ (.C c)).1 = MvPolynomial.aeval _ (MvPolynomial.map O.subtype (.C c))
        rw [h_eval_c, MvPolynomial.map_C, MvPolynomial.aeval_C]
        exact (IsScalarTower.algebraMap_apply algebraic_closure_Q_in_C T.R T.Ω c.1).symm) fun j => by simp [θ])
  let _ := θ.toAlgebra
  let _ := ((T.ι.comp (m.A V ⊤).subtype).comp θ).toAlgebra
  have : IsScalarTower (MvPolynomial σ O) (m.A V ⊤) T.Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (MvPolynomial σ O) (m.A V ⊤) := ⟨fun a =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom _ (m.A V ⊤) T.Ω) ((IsFractionRing.injective T.R T.Ω).comp Subtype.val_injective)).mp
      (integral_criterion_via_valuation_subrings_valuation_galois_descent fun U hU => pull hz T.ι U (fun c hc => (congrArg (T.ι ·.1) (h_eval_c ⟨c, hc⟩)).subst (hU (.C ⟨c, hc⟩)))
        (fun j => (congrArg (T.ι ·.1) (MvPolynomial.eval₂Hom_X' o _ j)).subst (hU (.X j))) isIntegral_algebraMap)⟩
  have gen : ∀ Q : Ideal (m.A V ⊤), m.closure_transfer_across_spans V ⊤ ≤ Q ↔ RingHom.ker (MvPolynomial.map (IsLocalRing.residue O)) ≤ Q.comap θ := fun Q => by
    rw [MvPolynomial.ker_map, Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.trans ⟨fun h c hc => (h_eval_c c).symm.subst (h ⟨c, (valuation_comap_lt_one_iff_valuation_galois_descent V _ _).mp ((residue_zero_iff_valuation_lt_one_etale_ring_hom c).mp hc), rfl⟩), ?_⟩
    rintro h a ⟨b, hb, e⟩
    exact ((h_eval_c ⟨b, (V.valuation_le_one_iff _).mp hb.le⟩).trans (Subtype.ext e.symm : _ = a)).subst (motive := (· ∈ Q))
      (h ((residue_zero_iff_valuation_lt_one_etale_ring_hom (⟨b, (V.valuation_le_one_iff _).mp hb.le⟩ : O)).mpr ((valuation_comap_lt_one_iff_valuation_galois_descent V _ _).mpr hb)))
  refine ⟨fun h => ?_, fun h => ⟨fun c hc => ?_, fun q hq => ?_⟩⟩
  · have mem : ∀ a : m.A V ⊤, T.ι a.1 ∈ w := fun a => pull hz T.ι w
      (fun c hc => by simpa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using h.int_to_complex_vec ((monomial_is_integral_valuation_galois_descent 0).1.smul (c := c) hc))
      (fun j => by simpa using h.int_to_complex_vec (q := .X j) (monomial_is_integral_valuation_galois_descent _).1) isIntegral_algebraMap
    set Q := (IsLocalRing.maximalIdeal w).comap ((T.ι.comp (m.A V ⊤).subtype).codRestrict w.toSubring mem : _ →+* w)
    have k : ∀ a, a ∈ Q ↔ w.valuation (T.ι a.1) < 1 := fun a => w.valuation_lt_one_iff ⟨_, mem a⟩
    have le : m.closure_transfer_across_spans V ⊤ ≤ Q := Ideal.span_le.mpr fun a ⟨b, hb, e⟩ => (k a).mpr (by
      rw [e, ← IsScalarTower.algebraMap_apply]; exact h.1 b ((valuation_comap_lt_one_iff_valuation_galois_descent V _ _).mpr hb))
    refine fun a => ⟨mem a, (k a).symm.trans (SetLike.ext_iff.mp (le.eq_or_lt.resolve_right fun lt =>
      (Ideal.IsIntegral.under_lt_under (R := MvPolynomial σ O) lt).not_ge fun q hq => (gen _).mp le_rfl (by_contra fun n => ?_)) a).symm⟩
    exact ((k _).mp hq).ne ((congrArg w.valuation (theta_equiv q)).trans (h.2 _ (unit_coeff_iff_nonzero_reduction.mpr n)))
  · rw [IsScalarTower.algebraMap_apply algebraic_closure_Q_in_C T.R T.Ω]
    exact (h (o ⟨c, (O.valuation_le_one_iff _).mp hc.le⟩)).2.mpr (Ideal.subset_span ⟨c, (valuation_comap_lt_one_iff_valuation_galois_descent V _ _).mp hc, rfl⟩)
  · obtain ⟨q, rfl⟩ := coeffs_in_ring_iff_in_range.mp hq.1
    have := RingHom.ker_isPrime (MvPolynomial.map (σ := σ) (IsLocalRing.residue O))
    obtain ⟨Q, -, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := m.A V ⊤)
      (RingHom.ker (MvPolynomial.map (σ := σ) (IsLocalRing.residue O))) fun r hr => by
        have := theta_equiv r
        rw [show θ r = 0 from hr, Subring.coe_zero, map_zero, eq_comm, map_eq_zero_iff _ hx,
          map_eq_zero_iff _ (MvPolynomial.map_injective _ Subtype.val_injective)] at this
        exact this ▸ zero_mem _
    rw [← theta_equiv]
    exact le_antisymm ((w.valuation_le_one_iff _).mpr (h _).1) (not_lt.mp fun l =>
      unit_coeff_iff_nonzero_reduction.mp hq (e.le ((gen Q).mpr e.ge ((h _).2.mp l))))

omit hz in
theorem exp_nilpotent_mem_group (diag_weight_shift : derivations_valuations_frobenius.axiom_set_for_main_theorem) : jacobian_criterion_2 := by
  intro T m V K π s p hp _ hG hC A _ _ hE w w' hw hw' f hf h0
  obtain ⟨ev, ⟨γ, hγ⟩, -⟩ := diag_weight_shift T
  obtain ⟨hx, hz, -⟩ := hG.partial_in_weierstrass
  have xA : ∀ j, (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) j ∈ m.A V ⊤ := fun j => sum_mem fun i _ => mul_mem (intCast_mem _ _) (one_point_measure_def i)
  have neg_twice_imag_part : ∀ j, (⟨_, xA j⟩ : m.A V ⊤) ∈ (involutive_structure m V f).radical := fun j => by
    convert sum_mem fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (π j i : m.A V ⊤) (integral_approx_ideal_radical_membership hG hC hE hf i) using 1
    exact Subtype.ext (by simp [mulVec, dotProduct])
  have x_divides_polynomial_minus_constant_term : ∀ j, T.cyclic_vector_property_cartan_subalgebra_spectral 1 ((π.map (Int.cast : ℤ → T.R) *ᵥ m.z) j) := fun j t y => by
    have := fun i => m.integer_matrix_one i t y
    simp only [mulVec, dotProduct, map_sum, map_mul, map_apply, map_intCast, Finset.mul_sum] at this ⊢
    exact Finset.sum_congr rfl fun i _ => by rw [this, mul_left_comm]
  generalize π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at *
  let _ : Algebra algebraic_closure_Q_in_C T.Ω := (T.ι.comp (algebraMap algebraic_closure_Q_in_C T.R)).toAlgebra
  have : IsScalarTower algebraic_closure_Q_in_C T.R T.Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosed algebraic_closure_Q_in_C := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hX : AlgebraicIndependent algebraic_closure_Q_in_C fun j => T.ι (x j) :=
    hx.map' (f := IsScalarTower.toAlgHom algebraic_closure_Q_in_C T.R T.Ω) (IsFractionRing.injective _ _)
  have log2_color_count := alg_indep_valuation_equiv hz hX xA hG.p_prime_in_ring
  let δ : _ → T.R →+* T.Ω := fun i => (Polynomial.eval₂RingHom T.ι (T.ι (x i))⁻¹).comp γ
  have x_value : ∀ i j, δ i (x j) = T.ι (x j) / T.ι (x i) := fun i j => by simp [δ, gamma_eq_monomial ev hγ (x_divides_polynomial_minus_constant_term j), div_eq_mul_inv]
  have h_chosen_element : ∀ i c, δ i (algebraMap algebraic_closure_Q_in_C T.R c) = algebraMap algebraic_closure_Q_in_C T.Ω c := fun i c =>
    (congrArg (Polynomial.eval₂RingHom _ _) (γ.commutes c)).trans (Polynomial.eval₂_C ..)
  have group_convolution_lift : ∀ i U, m.height_bound_system V U → ∀ g, IsIntegral (m.A V ⊤) g → U.valuation (T.ι g) < 1 → U.valuation (δ i g) < 1 :=
    fun i U hU g hg l => by
      have u : U.valuation (T.ι (x i)) = 1 := by simpa using ((log2_color_count U).mpr hU).2 (.X i) (monomial_is_integral_valuation_galois_descent _)
      refine (congrArg U.valuation (Polynomial.eval₂_eq_sum_range ..)).trans_lt (U.valuation.map_sum_lt one_ne_zero fun j _ => ?_)
      rw [map_mul, map_pow, map_inv₀, u, inv_one, one_pow, mul_one]
      exact integral_coeff_valuation_lt_one ev hγ hU hg l j
  choose N b bi hb using neg_twice_imag_part
  have H : ∀ U, m.height_bound_system V U → ∀ i, (U.valuation (T.ι f) < 1 → U.valuation (δ i (b i)) < 1) ∧
      (¬ U.valuation (T.ι f) < 1 → U.valuation (δ i (b i) - 1) < 1) := fun U hU i =>
    ⟨fun k => group_convolution_lift i U hU _ (bi i) ((hb i U hU).1 k), fun k => by
      have := group_convolution_lift i U hU (b i - x i ^ N i) ((bi i).sub ((isIntegral_algebraMap (x := (⟨x i, xA i⟩ : m.A V ⊤))).pow _)) ((hb i U hU).2 k)
      rwa [map_sub, map_pow, x_value, div_self (hX.ne_zero i), one_pow] at this⟩
  by_contra n
  have := valuation_ei_uniqueness (V := V.comap (algebraMap algebraic_closure_Q_in_C ℂ)) hX (p := p) (Nat.cast_ne_zero.mpr hp.ne_zero) ((valuation_comap_lt_one_iff_valuation_galois_descent V _ _).mpr (by simpa using hG.div_p_in_V.1))
    (fun c hc => valuation_power_smaller _ hc) (fun i => δ i (b i)) (fun i => integral_criterion_via_valuation_subrings_valuation_galois_descent fun U hU => pull hz (δ i) U
      (fun c hc => h_chosen_element i c ▸ hU ⟨_, Subring.subset_closure (.inl ⟨c, hc, rfl⟩)⟩)
      (fun j => x_value i j ▸ hU ⟨_, Subring.subset_closure (.inr ⟨j, rfl⟩)⟩) (bi i)) 0 (fun U hU => by
        have H := H U ((log2_color_count U).mp hU)
        by_cases k : U.valuation (T.ι f) < 1
        · exact ⟨U.valuation.map_sub_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le' ((H 0).1 k) two_ne_zero) ((H 0).1 k),
            fun j => U.valuation.map_sub_lt ((H 0).1 k) ((H j).1 k)⟩
        · refine ⟨?_, fun j => by simpa using U.valuation.map_sub_lt ((H 0).2 k) ((H j).2 k)⟩
          convert U.valuation.map_add_lt (x := (δ 0 (b 0) - 1) ^ 2)
            (by rw [map_pow]; exact pow_lt_one₀ zero_le' ((H 0).2 k) two_ne_zero) ((H 0).2 k) using 2
          ring) ((log2_color_count w).mpr hw) ((log2_color_count w').mpr hw') ((H w hw 0).1 h0)
  simpa using w'.valuation.map_sub_lt this ((H w' hw' 0).2 n)

end almost_complex_lattice_automorphic.arithmetic_galois_representation_data.valuation_subring_integral_elements_2
