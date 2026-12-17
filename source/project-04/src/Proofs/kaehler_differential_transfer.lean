import Proofs.schanuel_nullstellensatz
import Proofs.hilbert_irreducibility_criterion

namespace bounded_height_framework.algebraic_independence_derivations
open NumberField Module MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties

def height_bound_property_algebraic_independence_derivations_3_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : projective_scheme_data k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := ratio_map V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t → (∀ o, bounded_dependence_with_constant g t (w o)) →
      satisfies_global_condition k V.function_field_adjoin n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.is_cone_point x →
        x b = 0 ∨ (bounded_algebraic_dependence (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxiliary_polynomial_existence_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : projective_scheme_data k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := ratio_map V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t → (∀ o, bounded_dependence_with_constant g t (w o)) →
      satisfies_global_condition k V.function_field_adjoin n → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        algebraic_independence_bounding.main_estimates_and_descent (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.is_cone_point x → aeval x Ψ = 0

namespace spec_map_vanishing

theorem lift_equiv_from_images (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] :
    ∃ e : Ω[K⁄k] ≃ₗ[K] Ω[K⁄ℚ], ∀ z, e (KaehlerDifferential.D k K z) = KaehlerDifferential.D ℚ K z := by
  have : Algebra.FormallyUnramified ℚ k := .of_isSeparable _ _
  have inj : Function.Injective (KaehlerDifferential.map ℚ k K K) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨c, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℚ k K a).1 ha
    rw [Subsingleton.elim c 0, map_zero]
  refine ⟨(LinearEquiv.ofBijective _ ⟨inj, KaehlerDifferential.map_surjective ℚ k K⟩).symm, fun z => ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  exact (KaehlerDifferential.map_D ℚ k K K z).symm

theorem tensor_product_injective_embedding (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n m : ℕ) :
    ∃ Φ : tensor_exterior_power k K n m →ₗ[K] tensor_exterior_power ℚ K n m, Function.Injective Φ ∧ ∀ z : Fin m → Fin n → K,
      Φ (PiTensorProduct.tprod K fun a => kaehler_differential_wedge k n (z a)) = PiTensorProduct.tprod K fun a => kaehler_differential_wedge ℚ n (z a) := by
  obtain ⟨e, he⟩ := lift_equiv_from_images k K
  refine ⟨PiTensorProduct.map fun _ => exteriorPower.map n e.toLinearMap, ?_, fun z => ?_⟩
  · refine Function.LeftInverse.injective
      (g := PiTensorProduct.map fun _ => exteriorPower.map n e.symm.toLinearMap) fun a => ?_
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simp only [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id, PiTensorProduct.map_id,
      LinearMap.id_apply]
  · rw [PiTensorProduct.map_tprod]
    refine congrArg _ (funext fun a => ?_)
    rw [kaehler_differential_wedge, kaehler_differential_wedge, exteriorPower.map_apply_ιMulti]
    exact congrArg _ (funext fun i => he _)

theorem valuation_subring_transfer_kaehler_differential_transfer (k : Type) {K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    {n : ℕ} {O : ValuationSubring K} (h : n_residue_valuation_subring ℚ n O) : n_residue_valuation_subring k n O := by
  obtain ⟨hQ, hO, z, hz, hunit⟩ := h
  let S : Subalgebra ℚ k := { O.toSubring.comap (algebraMap k K) with
    algebraMap_mem' := fun q => by
      have := hQ q
      rwa [IsScalarTower.algebraMap_apply ℚ k K] at this }
  have hk : ∀ a : k, algebraMap k K a ∈ O := fun a => by
    rcases O.mem_or_inv_mem (algebraMap k K a) with h | h
    · exact h
    · rw [← map_inv₀] at h
      have := S.inv_mem_of_algebraic (x := ⟨a⁻¹, h⟩) (Algebra.IsAlgebraic.isAlgebraic _)
      have ha : a ∈ S := by simpa using this
      exact ha
  have hmem : ∀ P : MvPolynomial (Fin (n - 1)) k, aeval z P ∈ O := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)
  refine ⟨hk, hO, z, hz, fun P hP => ?_⟩
  obtain ⟨Q, h_log_height_nonneg_2, R, hR⟩ := MvPolynomial.exists_dvd_map_of_isAlgebraic (R := ℚ) hP
  have h1 := hunit Q h_log_height_nonneg_2
  rw [← MvPolynomial.aeval_map_algebraMap k, hR, map_mul, map_mul] at h1
  refine le_antisymm ((O.valuation_le_one_iff _).2 (hmem P)) (h1.ge.trans ?_)
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hmem R))

theorem global_condition_transfer_to_rationals {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] {n : ℕ}
    (h : satisfies_global_condition k K n) : satisfies_global_condition ℚ K n := by
  obtain ⟨⟨s, hs⟩, m, ω, ⟨h0, g, hg, hω⟩, hreg⟩ := h
  obtain ⟨Φ, inj, hΦ⟩ := tensor_product_injective_embedding k K n m
  refine ⟨⟨s, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hs⟩, m, fun i => Φ (ω i),
    ⟨fun h => h0 (inj (h.trans (map_zero Φ).symm)), g, hg.restrictScalars (algebraMap ℚ k).injective,
      fun i => (congrArg Φ (hω i)).trans (map_smul Φ _ _)⟩, fun i O hO => ?_⟩
  obtain ⟨t, c, z, hc, hz, hs⟩ := hreg i O (valuation_subring_transfer_kaehler_differential_transfer k hO)
  refine ⟨t, c, z, hc, hz, ?_⟩
  simp only [hs, map_sum, map_smul, hΦ]

theorem mv_poly_clear_denominator {k : Type} [Field k] (θ : k) {M : ℕ} (b : Fin (M + 1))
    (f : MvPolynomial (Option (Fin (M + 1))) ℤ) : ∃ (Q : MvPolynomial (Fin (M + 1)) k) (e : ℕ),
      ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (M + 1) → L), x b ≠ 0 → aeval x Q =
        x b ^ e * aeval (fun o : Option (Fin (M + 1)) => o.elim (algebraMap k L θ) fun i => x i / x b) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C (a : k), 0, fun L _ _ x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨P, e, hP⟩ := hp
    obtain ⟨Q, e', hQ⟩ := hq
    refine ⟨X b ^ e' * P + X b ^ e * Q, e + e', fun L _ _ x hx => ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, hP L x hx, hQ L x hx]
    ring
  | mul_X p o hp =>
    obtain ⟨P, e, hP⟩ := hp
    cases o with
    | none =>
      refine ⟨P * C θ, e, fun L _ _ x hx => ?_⟩
      simp only [map_mul, aeval_X, aeval_C, hP L x hx, Option.elim_none, mul_assoc]
    | some i =>
      refine ⟨P * X i, e + 1, fun L _ _ x hx => ?_⟩
      simp only [map_mul, aeval_X, hP L x hx, Option.elim_some]
      field_simp
      ring

theorem nonvanishing_outside_ideal {k : Type} [Field k] (V : projective_scheme_data k) {j : Fin (V.M + 1)} (hj : X j ∉ V.ideal) :
    V.coeff_in_W_of_sum_mem j ≠ 0 := fun h0 => hj ((height_bound_valuation_framework.ideal_membership_height_bounds.mem_ideal_iff_aeval_zero_vanishing_ideal_projective V (X j)).2 (by rw [aeval_X]; exact h0))

theorem ring_hom_composition_preserves_property {τ K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (w : τ → K) :
    val_in_adjoin w fun o => φ (w o) := fun f hf =>
  (comp_aeval_apply w φ.toIntAlgHom f).symm.trans (by rw [hf, map_zero])

theorem evaluation_ratio_identity {k : Type} [Field k] (V : projective_scheme_data k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal)
    {F : Type} [Field F] [Algebra k F] {x : Fin (V.M + 1) → F} (hx : V.is_cone_point x) (hxb : x b ≠ 0) :
    val_in_adjoin (ratio_map V θ hb) fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b := by
  intro f hf
  obtain ⟨Q, e, hQ⟩ := mv_poly_clear_denominator θ b f
  let φ := V.function_field_adjoin.val.toRingHom
  have h1 := ring_hom_composition_preserves_property φ _ f hf
  have h2 : (fun o => φ (ratio_map V θ hb o)) = fun o : Option (Fin (V.M + 1)) =>
      o.elim (algebraMap k V.homogeneous_fraction_ring θ) fun i => V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem b := funext fun o => by cases o <;> rfl
  rw [h2] at h1
  have h3 : Q ∈ V.ideal := by
    rw [height_bound_valuation_framework.ideal_membership_height_bounds.mem_ideal_iff_aeval_zero_vanishing_ideal_projective, hQ _ _ (nonvanishing_outside_ideal V hb)]
    exact mul_eq_zero_of_right _ h1
  have h4 := hx.2 Q h3
  rw [hQ F x hxb] at h4
  exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ hxb)

theorem adjoin_range_eq_top_from_variety {k : Type} [Field k] [NumberField k] (V : projective_scheme_data k) {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin ℚ (Set.range (ratio_map V θ hb)) = ⊤ := by
  set L := IntermediateField.adjoin ℚ (Set.range (ratio_map V θ hb))
  have mem : ∀ o, ratio_map V θ hb o ∈ L := fun o => IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩
  have hk : ∀ a : k, algebraMap k V.function_field_adjoin a ∈ L := fun a => by
    have le : IntermediateField.adjoin ℚ {θ} ≤ L.comap (algebraMap k V.function_field_adjoin).toRatAlgHom :=
      IntermediateField.adjoin_simple_le_iff.2 (mem none)
    exact le (hθ.ge IntermediateField.mem_top)
  let L' : IntermediateField k V.function_field_adjoin := L.toSubfield.toIntermediateField hk
  have hS : V.function_field_adjoin ≤ L'.map V.function_field_adjoin.val := by
    change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem j} ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, hj, rfl⟩
    refine ⟨ratio_map V θ hb (some i) / ratio_map V θ hb (some j), L.div_mem (mem _) (mem _), ?_⟩
    have corollary_Q := nonvanishing_outside_ideal V hb
    have hj0 := nonvanishing_outside_ideal V hj
    simp only [map_div₀]
    change (V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem b) / (V.coeff_in_W_of_sum_mem j / V.coeff_in_W_of_sum_mem b) = V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem j
    field_simp
  rw [eq_top_iff]
  rintro y -
  obtain ⟨z, hz, hzy⟩ := hS y.2
  rwa [show z = y from Subtype.ext hzy] at hz

theorem height_bound_or_special_case {G : ℕ → ℕ} (h : height_bound_simple G) {K ι : Type} [Field K] [CharZero K] {g M n : ℕ}
    (c : Fin (M + 1) ≃ ι) (w : ι → K) (T : Fin n → ι) (hM : M ≤ g) (one : w (c 0) = 1)
    (top : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (ind : AlgebraicIndependent ℚ fun l => w (T l))
    (size : ∀ o, bounded_dependence_with_constant g (fun l => w (T l)) (w o)) (schanuel_condition_holds_transcendence_schanuel : satisfies_global_condition ℚ K n)
    (F : Type) [Field F] [NumberField F] (y : ι → F) (hy : val_in_adjoin w y) :
    (bounded_algebraic_dependence (G g) fun l => y (T l)) ∨
      Height.logHeight (y ∘ c) ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have hw : (w ∘ c) ∘ (c.symm ∘ T) = fun l => w (T l) := funext fun l => by simp
  have hy' : (y ∘ c) ∘ (c.symm ∘ T) = fun l => y (T l) := funext fun l => by simp
  obtain ⟨s, hs⟩ := schanuel_condition_holds_transcendence_schanuel.1
  have basis : IsTranscendenceBasis ℚ ((w ∘ c) ∘ (c.symm ∘ T)) := by
    rw [hw]
    exact ind.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have top' : IntermediateField.adjoin ℚ (Set.range (w ∘ c)) = ⊤ := by rwa [c.surjective.range_comp]
  have y_plus_log_u_size : ∀ i, bounded_dependence_with_constant g ((w ∘ c) ∘ (c.symm ∘ T)) ((w ∘ c) i) := fun i => by
    rw [hw]
    exact size _
  have sp : val_in_adjoin (w ∘ c) (y ∘ c) := fun f hf => by
    rw [← aeval_rename] at hf ⊢
    exact hy _ hf
  obtain ⟨D, hD⟩ := (computable_polynomial_axioms_and_schanuel.proves main_theorem_eval_ring_homomorphism property_v_derivations_basis_kahler_differential_scheme_theory_3 _ _ _ basis).1
  rw [← hy']
  exact h g M ⟨_, _, w ∘ c, c.symm ∘ T, D, one, top', basis, hD⟩ hM y_plus_log_u_size schanuel_condition_holds_transcendence_schanuel F (y ∘ c) sp

end spec_map_vanishing

theorem shift_preserves_growth_property {G : ℕ → ℕ} (h : height_bound_simple G) : height_bound_property_algebraic_independence_derivations_3_3 fun g => G (g + 1) := by
  classical
  intro g k _ _ θ V b hb n T w t hθ hg ht hw hgen F _ _ _ x hx
  by_cases hxb : x b = 0
  · exact .inl hxb
  let c : Fin (V.M + 1 + 1) ≃ Option (Fin (V.M + 1)) := (finSuccEquiv _).trans (Equiv.swap none (some b))
  have hc : c 0 = some b := by simp [c]
  have one : w (c 0) = 1 := by
    rw [hc]
    exact Subtype.ext (div_self (spec_map_vanishing.nonvanishing_outside_ideal V hb))
  have size : ∀ o, bounded_dependence_with_constant (g + 1) t (w o) := fun o => by
    obtain ⟨H, H₀, H₁, H₂⟩ := hw o
    exact ⟨H, H₀, coefficient_norm_height.size_bound_class.mono H₁ (Nat.le_succ g), H₂⟩
  refine .inr ((spec_map_vanishing.height_bound_or_special_case h c w (fun l => some (T l)) (Nat.succ_le_succ hg) one
    (spec_map_vanishing.adjoin_range_eq_top_from_variety V hθ hb) ht size (spec_map_vanishing.global_condition_transfer_to_rationals hgen) F _
    (spec_map_vanishing.evaluation_ratio_identity V θ hb hx hxb)).imp id fun hC => le_trans ?_ (hC.trans_eq ?_))
  · refine le_trans (le_of_eq ?_) (Height.logHeight_comp_le (fun i => c.symm (some i)) _)
    rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
    refine congrArg _ (funext fun i => ?_)
    simp [div_eq_inv_mul]
  · rw [Nat.succ_add]

theorem monotone_growth_implies_property {G : ℕ → ℕ} (hG : Monotone G) (h : height_bound_property_algebraic_independence_derivations_3_3 G) : auxiliary_polynomial_existence_property G := by
  intro g k _ _ θ V b hb n T w t hθ hg ht hw hgen hn d D
  obtain ⟨H, Ψ, e, hH, hhom, hsize, aeval_height_bound_height_valuation_bounds, house_zero_eq_zero_house_function_and_theta_polynomials⟩ :=
    coefficient_norm_height.schmidt_subspace_theorem_coefficient_norm_height V.M n (G g) d (G (g + d) * (Nat.log 2 D + 2)) b T hn
  have hT : Function.Injective T := fun i j hij => ht.injective (congrArg (fun a => w (some a)) hij)
  have hm_root : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  refine ⟨Ψ, e + 1, hhom, hsize.mono (Nat.add_le_add_right (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right (by omega) (by omega))) _), ?_, fun F _ _ _ hd hD x hx => ?_⟩
  · have hcb := spec_map_vanishing.nonvanishing_outside_ideal V hb
    rw [height_bound_valuation_framework.ideal_membership_height_bounds.mem_ideal_iff_aeval_zero_vanishing_ideal_projective]
    exact height_bound_valuation_framework.ideal_membership_height_bounds.nonvanishing_under_algebraic_independence_ideal_membership_height_bounds V.function_field_adjoin.val.toRingHom hcb ht (fun _ => rfl) hH
      ((aeval_height_bound_height_valuation_bounds V.homogeneous_fraction_ring V.coeff_in_W_of_sum_mem).2 hcb)
  · by_cases hxb : x b = 0
    · exact (aeval_height_bound_height_valuation_bounds F x).1 hxb
    rw [(aeval_height_bound_height_valuation_bounds F x).2 hxb]
    refine mul_eq_zero_of_right _ (house_zero_eq_zero_house_function_and_theta_polynomials F hd _ ?_)
    refine ((h g k θ V b hb n T hθ hg ht hw hgen F x hx).resolve_left hxb).imp id fun hC => ?_
    obtain ⟨h0, h1⟩ := height_bound_valuation_framework.ideal_membership_height_bounds.discriminant_log_bound_ideal_membership_height_bounds hD
    refine (height_bound_valuation_framework.ideal_membership_height_bounds.height_bound_via_place_estimates x _ b).trans (hC.trans ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (hG (Nat.add_le_add_left hd g))) h1 h0 (Nat.cast_nonneg _)

theorem ackermann_19_shifted_has_growth_property : height_bound_property_algebraic_independence_derivations_3_3 fun g => ack 19 (g + 6) := shift_preserves_growth_property schanuel_condition_holds_transcendence_schanuel

theorem ackermann_19_shifted_has_strong_property : auxiliary_polynomial_existence_property fun g => ack 19 (g + 6) :=
  monotone_growth_implies_property (fun _ _ h => ack_mono_right 19 (Nat.add_le_add_right h 6)) ackermann_19_shifted_has_growth_property

end bounded_height_framework.algebraic_independence_derivations
