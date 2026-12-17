import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace point_config_coefficient_descent

open MvPolynomial

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra L K] [Algebra F L] [Algebra F K]
  [IsScalarTower F L K]

def sub_2 (X : auxiliary_polynomial_system_height_bound_transcendence L K) (F : Type) [Field F] [Algebra F K] : IntermediateField F K :=
  IntermediateField.adjoin F (Set.range X.x)

def make_instance (X : auxiliary_polynomial_system_height_bound_transcendence L K) : auxiliary_polynomial_system_height_bound_transcendence F (sub_2 X F) where
  M := X.M
  x i := ⟨X.x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  x_zero := Subtype.ext X.x_zero
  x_ne b h := X.x_ne b (congrArg Subtype.val h)
  adjoin_eq_top_4 := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem adjoin_range_mem_iff (X : auxiliary_polynomial_system_height_bound_transcendence L K) (a : K) : a ∈ galois_descent_specialization_result X F ↔ a ∈ sub_2 X F := by
  rw [galois_descent_specialization_result, sub_2, ← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield,
    IsScalarTower.algebraMap_eq F L K]
  rfl

theorem aeval_coe_eq {ι : Type} (E : IntermediateField F K) (z : ι → E) (P : MvPolynomial ι F) :
    ((aeval z P : E) : K) = aeval (fun i => (z i : K)) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show (E.val.comp (aeval z)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

theorem algebra_map_aeval_commute {ι : Type} (y : ι → F) (P : MvPolynomial ι F) :
    algebraMap F L (aeval y P) = aeval (algebraMap F L ∘ y) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show ((Algebra.ofId F L).comp (aeval y)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

def valuation_eventually_max {ι : Type} (φ : L →ₗ[F] F) : MvPolynomial ι L →+ MvPolynomial ι F where
  toFun P := AddMonoidAlgebra.map φ.toAddMonoidHom P
  map_zero' := by ext m; exact map_zero φ
  map_add' P Q := by ext m; exact map_add φ _ _

theorem linear_map_polynomial_coeff {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (d : ι →₀ ℕ) :
    (valuation_eventually_max φ P).coeff d = φ (P.coeff d) := rfl

theorem map_coeff_linear_to_monomial {ι : Type} (φ : L →ₗ[F] F) (d : ι →₀ ℕ) (c : L) :
    valuation_eventually_max φ (monomial d c) = monomial d (φ c) := by
  classical
  ext m
  rw [linear_map_polynomial_coeff, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem map_coeff_mul_algebraMap {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (h : MvPolynomial ι F) :
    valuation_eventually_max φ (P * map (algebraMap F L) h) = valuation_eventually_max φ P * h := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction h using MvPolynomial.induction_on' with
    | monomial e c' =>
      rw [map_monomial, monomial_mul_monomial, map_coeff_linear_to_monomial, map_coeff_linear_to_monomial, monomial_mul_monomial,
        mul_comm c,
        ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, mul_add]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]

theorem aeval_linear_form_mul {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (y : ι → F) :
    aeval y (valuation_eventually_max φ P) = φ (aeval (algebraMap F L ∘ y) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [map_coeff_linear_to_monomial, aeval_monomial, aeval_monomial]
    have h : (d.prod fun i k => (algebraMap F L ∘ y) i ^ k) =
        algebraMap F L (d.prod fun i k => y i ^ k) := by
      rw [map_finsuppProd]; simp
    rw [h]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_comm c, ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem lifted_monomial_homogeneous {ι : Type} (φ : L →ₗ[F] F) {P : MvPolynomial ι L} {e : ℕ}
    (h : P.IsHomogeneous e) : (valuation_eventually_max φ P).IsHomogeneous e :=
  fun {d} hd => h fun h0 => hd (by rw [linear_map_polynomial_coeff, h0, map_zero])

theorem exists_nonzero_linear_map_point_config_coefficient_descent {v : L} (frame_derivative_formula : v ≠ 0) : ∃ φ : L →ₗ[F] F, φ v ≠ 0 := by
  by_contra h
  push Not at h
  exact frame_derivative_formula ((Module.forall_dual_apply_eq_zero_iff F v).1 h)

theorem degree_bound_via_base_field (X : auxiliary_polynomial_system_height_bound_transcendence L K) {n n' : ℕ} (hn : has_transcendence_basis L K n) (hn' : has_transcendence_basis F (sub_2 X F) n') :
    n ≤ n' := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨s', hs'⟩ := hn'
  have : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range X.x)) K := by
    constructor
    intro z
    have hz : z ∈ IntermediateField.adjoin L (Set.range X.x) := X.adjoin_eq_top_4 ▸ trivial
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    by_cases h0 : t = 0
    · rw [h0, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨t, ht⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => h0 ?_, ?_⟩
      · have h1 := congrArg (Polynomial.coeff · 1) h
        simp at h1
        exact congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change t * (r / t) - r = 0
        rw [mul_div_cancel₀ _ h0, sub_self]
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range X.x)
  have h1 : Cardinal.mk t = n := by
    rw [ht.cardinalMk_eq_trdeg, ← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hind : AlgebraicIndependent F
      (fun u : t => (⟨u, IntermediateField.subset_adjoin F _ (height_one_spectrum_of_maximal u.2)⟩ : sub_2 X F)) := by
    apply AlgebraicIndependent.of_comp (sub_2 X F).val
    exact ht.1.restrictScalars (algebraMap F L).injective
  have h2 := hind.cardinalMk_le_trdeg
  rw [← hs'.cardinalMk_eq_trdeg, Cardinal.mk_fin, h1] at h2
  exact_mod_cast h2

theorem generic_point_descends (X : auxiliary_polynomial_system_height_bound_transcendence L K) (y : Fin (X.M + 1) → F)
    (hy : is_special_point_height_valuation_transfer X (algebraMap F L ∘ y)) : is_special_point_height_valuation_transfer (make_instance X (F := F)) y := by
  refine ⟨fun h => hy.1 ?_, fun G e hG h0 => ?_⟩
  · funext i
    change algebraMap F L (y i) = 0
    rw [show y i = 0 from congrFun h i, map_zero]
  · apply (algebraMap F L).injective
    rw [map_zero]
    refine (algebra_map_aeval_commute (L := L) (ι := Fin (X.M + 1)) y G).trans ?_
    apply hy.2 _ e (hG.map _)
    have h1 := congrArg Subtype.val h0
    rw [aeval_coe_eq (L := L)] at h1
    exact h1

theorem map_coeff_mul_linear_factor {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (k : ι) (c : F) :
    valuation_eventually_max φ (P * (X k - C (algebraMap F L c))) = valuation_eventually_max φ P * (X k - C c) := by
  rw [show (X k - C (algebraMap F L c) : MvPolynomial ι L) = map (algebraMap F L) (X k - C c) by
    simp, map_coeff_mul_algebraMap]

theorem degree_descent_inductive (X : auxiliary_polynomial_system_height_bound_transcendence L K) (y : Fin (X.M + 1) → F) {n n' : ℕ} (hle : n ≤ n')
    (hD : ∀ b (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval (fun a => X.x a / X.x b) G = 0 →
          aeval (fun a => X.x a / X.x b) (map (algebraMap F L) G') = 0)
    (hs : generic_point_condition_height_valuation_transfer X n (algebraMap F L ∘ y)) : generic_point_condition_height_valuation_transfer (make_instance X (F := F)) n' y := by
  obtain ⟨b, σ, hb, h⟩ := hs
  refine ⟨b, fun j => if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b, fun h0 => hb ?_,
    fun (i : Fin (X.M + 1)) => ?_⟩
  · change algebraMap F L (y b) = 0
    rw [h0, map_zero]
  obtain ⟨s, r, hs0, hrel⟩ := h i
  simp only [Function.comp_apply, ← map_div₀] at hs0 hrel
  have h_derivation_7 : aeval (algebraMap F L ∘ fun a => y a / y b) s ≠ 0 := by
    exact hs0
  obtain ⟨φ, hφ⟩ := exists_nonzero_linear_map_point_config_coefficient_descent (F := F) h_derivation_7
  refine ⟨valuation_eventually_max φ s, fun j => if hj : (j : ℕ) < n then valuation_eventually_max φ (r ⟨j, hj⟩) else 0, ?_, ?_⟩
  · exact (aeval_linear_form_mul (ι := Fin (X.M + 1)) φ s (fun a => y a / y b)).trans_ne hφ
  · have key := hD b φ _ _ (fun d => linear_map_polynomial_coeff φ _ d) hrel
    have hP : valuation_eventually_max φ (s * (MvPolynomial.X i - C (algebraMap F L (y i / y b))) -
        ∑ x, r x * (MvPolynomial.X (σ x) - C (algebraMap F L (y (σ x) / y b)))) =
        valuation_eventually_max φ s * (MvPolynomial.X i - C (y i / y b)) - ∑ j : Fin n',
          (if hj : (j : ℕ) < n then valuation_eventually_max φ (r ⟨j, hj⟩) else 0) *
            (MvPolynomial.X (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) -
              C (y (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) / y b)) := by
      rw [map_sub, map_sum, map_coeff_mul_linear_factor]
      simp only [map_coeff_mul_linear_factor]
      congr 1
      refine Fintype.sum_of_injective (Fin.castLE hle) (Fin.castLE_injective hle) _ _ ?_ ?_
      · intro j hj
        have hj' : ¬ (j : ℕ) < n := fun h' => hj ⟨⟨j, h'⟩, Fin.ext rfl⟩
        simp [hj']
      · intro j
        simp
    rw [hP] at key
    apply Subtype.val_injective
    rw [aeval_coe_eq (L := L), ZeroMemClass.coe_zero]
    exact key

theorem ratio_descent_homogeneous (X : auxiliary_polynomial_system_height_bound_transcendence L K) (y : Fin (X.M + 1) → F)
    (hy : is_special_point_height_valuation_transfer X (algebraMap F L ∘ y))
    (hD : ∀ (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval X.x G = 0 → aeval X.x (map (algebraMap F L) G') = 0)
    (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ) (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (h_elimination_bound : aeval (algebraMap F L ∘ y) H ≠ 0) (hmem : aeval X.x G / aeval X.x H ∈ sub_2 X F) :
    ∃ G' H' : MvPolynomial (Fin (X.M + 1)) F, G'.IsHomogeneous e ∧ H'.IsHomogeneous e ∧
      aeval y H' ≠ 0 ∧
      aeval X.x G / aeval X.x H =
        aeval X.x (map (algebraMap F L) G') / aeval X.x (map (algebraMap F L) H') ∧
      aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H =
        algebraMap F L (aeval y G' / aeval y H') := by
  have h_remaining_21 : aeval X.x H ≠ 0 := fun h => h_elimination_bound (hy.2 H e hH h)
  set a := aeval X.x G / aeval X.x H with ha
  obtain ⟨g, h, hh, hgh⟩ : ∃ g h : MvPolynomial (Fin (X.M + 1)) F,
      aeval X.x (map (algebraMap F L) h) ≠ 0 ∧
        a * aeval X.x (map (algebraMap F L) h) = aeval X.x (map (algebraMap F L) g) := by
    obtain ⟨r, hr, t, ht, monic_root_height_bound⟩ := IntermediateField.mem_adjoin_iff_div.1 hmem
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨g, rfl⟩ := hr
    obtain ⟨h, rfl⟩ := ht
    by_cases h0 : aeval X.x h = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [monic_root_height_bound]
      simp [h0]
    · refine ⟨g, h, by rwa [aeval_map_algebraMap], ?_⟩
      rw [aeval_map_algebraMap, aeval_map_algebraMap, monic_root_height_bound]
      exact div_mul_cancel₀ _ h0
  obtain ⟨φ, hφ⟩ := exists_nonzero_linear_map_point_config_coefficient_descent (F := F) h_elimination_bound
  have aeval_integral_step_def : aeval y (valuation_eventually_max φ H) = φ (aeval (algebraMap F L ∘ y) H) := aeval_linear_form_mul φ H y
  have h_nonzero_21 : aeval (algebraMap F L ∘ y) (map (algebraMap F L) (valuation_eventually_max φ H)) ≠ 0 := by
    rw [← algebra_map_aeval_commute, aeval_integral_step_def]
    exact fun h0 => hφ ((algebraMap F L).injective (by rw [h0, map_zero]))
  have h_aeval_ne_zero_20 : aeval X.x (map (algebraMap F L) (valuation_eventually_max φ H)) ≠ 0 :=
    fun h0 => h_nonzero_21 (hy.2 _ e ((lifted_monomial_homogeneous φ hH).map _) h0)
  have hrel : aeval X.x (G * map (algebraMap F L) h - H * map (algebraMap F L) g) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hgh, ha]
    have hGH : aeval X.x G / aeval X.x H * aeval X.x H = aeval X.x G := div_mul_cancel₀ _ h_remaining_21
    linear_combination (-(aeval X.x (map (algebraMap F L) h))) * hGH
  have h_alg_extension_eq := hD φ _ (valuation_eventually_max φ (G * map (algebraMap F L) h - H * map (algebraMap F L) g))
    (fun d => linear_map_polynomial_coeff φ _ d) hrel
  simp only [map_sub, map_mul, map_coeff_mul_algebraMap] at h_alg_extension_eq
  have h_a_eq_theta_plus_one : a = aeval X.x (map (algebraMap F L) (valuation_eventually_max φ G)) /
      aeval X.x (map (algebraMap F L) (valuation_eventually_max φ H)) := by
    rw [eq_div_iff h_aeval_ne_zero_20]
    apply mul_right_cancel₀ hh
    linear_combination (aeval X.x (map (algebraMap F L) (valuation_eventually_max φ H))) * hgh - h_alg_extension_eq
  refine ⟨valuation_eventually_max φ G, valuation_eventually_max φ H, lifted_monomial_homogeneous φ hG, lifted_monomial_homogeneous φ hH, aeval_integral_step_def ▸ hφ, h_a_eq_theta_plus_one, ?_⟩
  have scaled_denominator_result : aeval X.x G = a * aeval X.x H := by rw [ha, div_mul_cancel₀ _ h_remaining_21]
  have aeval_eq_2 : aeval X.x (map (algebraMap F L) (valuation_eventually_max φ G)) =
      a * aeval X.x (map (algebraMap F L) (valuation_eventually_max φ H)) := by rw [h_a_eq_theta_plus_one, div_mul_cancel₀ _ h_aeval_ne_zero_20]
  have frame_derivative_formula := hy.2 (G * map (algebraMap F L) (valuation_eventually_max φ H) - H * map (algebraMap F L) (valuation_eventually_max φ G)) (e + e)
    ((hG.mul ((lifted_monomial_homogeneous φ hH).map _)).sub (hH.mul ((lifted_monomial_homogeneous φ hG).map _))) (by
      rw [map_sub, map_mul, map_mul, scaled_denominator_result, aeval_eq_2]
      ring)
  rw [map_sub, map_mul, map_mul] at frame_derivative_formula
  rw [map_div₀, algebra_map_aeval_commute, algebra_map_aeval_commute, div_eq_div_iff h_elimination_bound h_nonzero_21]
  linear_combination frame_derivative_formula

end point_config_coefficient_descent

theorem point_config_coefficient_descent : constants_condition := by
  intro trdeg simple def_condition definition L K _ _ _ _ X hX
  classical
  choose A hA using definition L K
  refine ⟨A _ X.x ∪ Finset.univ.biUnion (fun b => A _ (fun i => X.x i / X.x b)), ?_⟩
  intro F _ _ hF y hy
  let _ : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharZero F := RingHom.charZero (algebraMap F L)
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨n', hn'⟩ := trdeg F (point_config_coefficient_descent.sub_2 X F) ⟨point_config_coefficient_descent.make_instance X⟩
  have hle := point_config_coefficient_descent.degree_bound_via_base_field X hn hn'
  have hs := point_config_coefficient_descent.degree_descent_inductive X y hle
    (fun b => hA _ (fun i => X.x i / X.x b) F (fun a ha => hF a
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, ha⟩))))
    (simple L K X n _ hn hX hy)
  obtain ⟨A', φ', complex_sign_to_zmod2, center_eq_comap_3⟩ := def_condition F (point_config_coefficient_descent.sub_2 X F)
    (point_config_coefficient_descent.make_instance X) n' y hn' (point_config_coefficient_descent.generic_point_descends X y hy) hs
  let f : point_config_coefficient_descent.sub_2 X F →+* K := algebraMap (point_config_coefficient_descent.sub_2 X F) K
  let e := A'.equivMapOfInjective f f.injective
  have key : ∀ (a' : point_config_coefficient_descent.sub_2 X F) (h : a' ∈ A') (c : K) (hc : c = f a')
      (h2 : c ∈ A'.map f), (φ'.comp e.symm.toRingHom) ⟨c, h2⟩ = φ' ⟨a', h⟩ := by
    intro a' h c hc h2
    subst hc
    have h3 : e.symm ⟨f a', h2⟩ = ⟨a', h⟩ := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    change φ' (e.symm ⟨f a', h2⟩) = _
    rw [h3]
  refine ⟨A'.map f, φ'.comp e.symm.toRingHom, ?_, ?_⟩
  · intro a ha
    rw [point_config_coefficient_descent.adjoin_range_mem_iff] at ha
    rcases complex_sign_to_zmod2 ⟨a, ha⟩ with h | ⟨h, h0⟩
    · exact Or.inl (Subring.mem_map.2 ⟨_, h, rfl⟩)
    · have hinv : a⁻¹ = f (⟨a, ha⟩⁻¹) := by
        rw [map_inv₀]
        rfl
      refine Or.inr ⟨hinv ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
      rw [key _ h _ hinv]
      exact h0
  · intro G H e' hG hH h_elimination_bound hmem
    rw [point_config_coefficient_descent.adjoin_range_mem_iff] at hmem
    obtain ⟨G', H', hG', h_apply_27, aeval_integral_step_def, hx, hyv⟩ := point_config_coefficient_descent.ratio_descent_homogeneous X y hy
      (hA _ X.x F (fun a ha => hF a (Finset.mem_union_left _ ha))) G H e' hG hH h_elimination_bound hmem
    obtain ⟨h, frame_derivative_formula⟩ := center_eq_comap_3 G' H' e' hG' h_apply_27 aeval_integral_step_def
    have hf : MvPolynomial.aeval X.x G / MvPolynomial.aeval X.x H =
        f (MvPolynomial.aeval (point_config_coefficient_descent.make_instance X).x G' /
          MvPolynomial.aeval (point_config_coefficient_descent.make_instance X).x H') := by
      have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) F,
          f (MvPolynomial.aeval (point_config_coefficient_descent.make_instance X).x P) =
            MvPolynomial.aeval X.x (MvPolynomial.map (algebraMap F L) P) :=
        fun P => point_config_coefficient_descent.aeval_coe_eq (L := L) _ _ P
      rw [map_div₀, hcoe, hcoe, hx]
    refine ⟨hf ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
    rw [key _ h _ hf, frame_derivative_formula]
    exact hyv.symm

end bounded_height_framework.height_valuation_transfer
