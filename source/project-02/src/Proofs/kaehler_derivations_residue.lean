import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace residue_derivations

open bounded_height_framework.V.extended_scheme_height_properties

theorem transcendence_basis_spans_kaehler {L κ ι : Type} [Field L] [Field κ] [Algebra L κ] [CharZero κ]
    {x : ι → κ} (hx : IsTranscendenceBasis L x) :
    Submodule.span κ (Set.range fun i => KaehlerDifferential.D L κ (x i)) = ⊤ := by
  set F := IntermediateField.adjoin L (Set.range x)
  have : Algebra.IsAlgebraic F κ := hx.isAlgebraic_field
  have : Algebra.IsSeparable F κ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified F κ := Algebra.FormallyUnramified.of_isSeparable F κ
  set S := Submodule.span κ (Set.range fun i => KaehlerDifferential.D L κ (x i))
  have hF : ∀ f : κ, f ∈ F → KaehlerDifferential.D L κ f ∈ S := by
    intro f hf
    induction hf using IntermediateField.adjoin_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩
    | algebraMap r => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | inv a _ ha => rw [Derivation.leibniz_inv]; exact S.smul_mem _ ha
    | mul a b _ _ ha hb =>
      rw [Derivation.leibniz]; exact add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)
  rw [eq_top_iff]
  rintro ω -
  have hk : ω ∈ LinearMap.ker (KaehlerDifferential.map L F κ κ) := by
    rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  rw [← KaehlerDifferential.range_mapBaseChange] at hk
  obtain ⟨t, rfl⟩ := hk
  induction t using TensorProduct.inductionOn with
  | tmul b m =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    apply S.smul_mem
    have hm : m ∈ Submodule.span F (Set.range (KaehlerDifferential.D L F)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, rfl⟩ := hy
      rw [KaehlerDifferential.map_D]; exact hF _ f.2
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c y _ h =>
      rw [map_smul, ← algebraMap_smul κ c]; exact S.smul_mem _ h
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end residue_derivations

namespace residue_derivations

open bounded_height_framework.V.extended_scheme_height_properties

theorem leading_coefficient_characterization {L κ : Type} [Field L] [Field κ] [Algebra L κ] {n : ℕ}
    (D' : Fin n → Derivation L κ κ) (s : Fin n → κ)
    (hD : ∀ a b, D' a (s b) = if a = b then 1 else 0)
    (g : Fin n → κ) (b : Fin n) :
    (D' b).liftKaehlerDifferential (∑ a, g a • KaehlerDifferential.D L κ (s a)) = g b := by
  simp [map_sum, Derivation.liftKaehlerDifferential_comp_D, hD]

theorem dual_derivations_existence_residue_derivations {L κ : Type} [Field L] [Field κ] [Algebra L κ] [CharZero κ] {n : ℕ}
    (D' : Fin n → Derivation L κ κ) (s : Fin n → κ)
    (hD : ∀ a b, D' a (s b) = if a = b then 1 else 0)
    (not_indep_x : ∀ y : Fin (n + 1) → κ, ¬ AlgebraicIndependent L y) :
    has_transcendence_basis L κ n ∧ lattice_pairing_integer_def D' s := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' L κ
  have h_deformation := transcendence_basis_spans_kaehler hx
  have hli : LinearIndependent κ fun a => KaehlerDifferential.D L κ (s a) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have := leading_coefficient_characterization D' s hD g b
    rw [hg, map_zero] at this
    exact this.symm
  have hfin : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let e : Fin (n + 1) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
    exact not_indep_x _ (hx.1.comp _ e.injective)
  have := Fintype.ofFinite ι
  have hcard : Fintype.card ι ≤ n := by
    by_contra h
    push Not at h
    have hinj : Function.Injective ((Fintype.equivFin ι).symm ∘ Fin.castLE h) :=
      (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h)
    exact not_indep_x _ (hx.1.comp _ hinj)
  have hfr : Module.finrank κ Ω[κ⁄L] ≤ Fintype.card ι := by
    have := finrank_range_le_card (R := κ) (b := fun i => KaehlerDifferential.D L κ (x i))
    rwa [Set.finrank, h_deformation, finrank_top] at this
  have : Module.Finite κ Ω[κ⁄L] := by
    rw [Module.finite_def, ← h_deformation]
    exact Submodule.fg_span (Set.finite_range _)
  have hn := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hn
  have h_b_prime := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin]; omega)
  refine ⟨⟨x ∘ (Fintype.equivFinOfCardEq (by omega : Fintype.card ι = n)).symm,
    hx.comp_equiv _⟩, hD, fun w => ?_⟩
  have hw : KaehlerDifferential.D L κ w ∈
      Submodule.span κ (Set.range fun a => KaehlerDifferential.D L κ (s a)) := by
    rw [h_b_prime]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun κ |>.mp hw
  have hcb : ∀ b, c b = D' b w := by
    intro b
    have := leading_coefficient_characterization D' s hD c b
    rw [hc, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this.symm
  rw [← hc]
  simp only [hcb]

end residue_derivations

namespace residue_derivations

open IsLocalRing

section short_element_data

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)

def lift (x : IsLocalRing.ResidueField O) : O := Function.surjInv residue_surjective x

theorem lift_residue_left_inverse (x : IsLocalRing.ResidueField O) : residue O (lift O x) = x :=
  Function.surjInv_eq residue_surjective x

theorem residue_eq_zero_iff_valuation_lt_one_residue_derivations (w : O) : residue O w = 0 ↔ O.valuation (w : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem derivation_preserves_maximal_ideal (norm_quotient_bound : Derivation L K K) (hO : ∀ w ∈ O, norm_quotient_bound w ∈ O) {π : K}
    (hπ : is_uniformizer_height_valuation_transfer O π) (h0 : norm_quotient_bound π = 0) (w : K) (frame_derivative_formula : O.valuation w < 1) :
    O.valuation (norm_quotient_bound w) < 1 := by
  have h_level_bound_2 : O.valuation π < 1 := (hπ.2 π).2 le_rfl
  have pi_ne_zero_2 : O.valuation π ≠ 0 := by simpa using hπ.1
  have hu : w / π ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ ((hπ.2 w).1 frame_derivative_formula) zero_le
  have hw' : w = π * (w / π) := by field_simp [hπ.1]
  rw [hw', Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul, map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 (hO _ hu))) h_level_bound_2

variable (norm_quotient_bound : Derivation L K K) (hO : ∀ w ∈ O, norm_quotient_bound w ∈ O)
  (hm : ∀ w ∈ O, O.valuation w < 1 → O.valuation (norm_quotient_bound w) < 1)

include hm in
theorem derivation_residue_well_defined {w w' : O} (h : residue O w = residue O w') :
    residue O ⟨norm_quotient_bound w, hO _ w.2⟩ = residue O ⟨norm_quotient_bound w', hO _ w'.2⟩ := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_valuation_lt_one_residue_derivations] at h ⊢
  have := hm _ (w - w').2 h
  simpa [map_sub] using this

def induced_residue_derivation_map (x : IsLocalRing.ResidueField O) : IsLocalRing.ResidueField O :=
  residue O ⟨norm_quotient_bound (lift O x), hO _ (lift O x).2⟩

include hm in
theorem induced_residue_derivation_apply (w : O) : induced_residue_derivation_map O norm_quotient_bound hO (residue O w) = residue O ⟨norm_quotient_bound w, hO _ w.2⟩ :=
  derivation_residue_well_defined O norm_quotient_bound hO hm (lift_residue_left_inverse O _)

variable [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

def induced_residue_derivation : Derivation L (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O) where
  toFun := induced_residue_derivation_map O norm_quotient_bound hO
  map_add' x y := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, rfl⟩ := residue_surjective y
    rw [← map_add, induced_residue_derivation_apply O norm_quotient_bound hO hm, induced_residue_derivation_apply O norm_quotient_bound hO hm,
      induced_residue_derivation_apply O norm_quotient_bound hO hm, ← map_add]
    congr 1; ext; simp
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    rw [Algebra.smul_def, halg, ← map_mul, induced_residue_derivation_apply O norm_quotient_bound hO hm,
      induced_residue_derivation_apply O norm_quotient_bound hO hm, RingHom.id_apply, Algebra.smul_def, halg, ← map_mul]
    congr 1; ext
    simp [Derivation.leibniz, Derivation.map_algebraMap]
  map_one_eq_zero' := by
    change induced_residue_derivation_map O norm_quotient_bound hO 1 = 0
    rw [← map_one (residue O), induced_residue_derivation_apply O norm_quotient_bound hO hm]
    have h1 : (⟨norm_quotient_bound ((1 : O) : K), hO _ (1 : O).2⟩ : O) = 0 := Subtype.ext (by simp)
    rw [h1, map_zero]
  leibniz' x y := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, rfl⟩ := residue_surjective y
    change induced_residue_derivation_map O norm_quotient_bound hO _ = _ • induced_residue_derivation_map O norm_quotient_bound hO _ + _ • induced_residue_derivation_map O norm_quotient_bound hO _
    rw [← map_mul, induced_residue_derivation_apply O norm_quotient_bound hO hm, induced_residue_derivation_apply O norm_quotient_bound hO hm,
      induced_residue_derivation_apply O norm_quotient_bound hO hm, smul_eq_mul, smul_eq_mul, ← map_mul, ← map_mul, ← map_add]
    congr 1; ext
    simp [Derivation.leibniz]

theorem induced_residue_derivation_apply_elem (w : O) :
    induced_residue_derivation O norm_quotient_bound hO hm hL halg (residue O w) = residue O ⟨norm_quotient_bound w, hO _ w.2⟩ :=
  induced_residue_derivation_apply O norm_quotient_bound hO hm w

end short_element_data

end residue_derivations

namespace residue_derivations

open IsLocalRing bounded_height_framework.V.extended_scheme_height_properties

section Model

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
  [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

include halg in
theorem smooth_residue_field_nonempty (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.local_deriv_bound b))
    (rationals_in_subring : (O : Set K) = X.stalk_image_subring b q) : Nonempty (auxiliary_polynomial_system_height_bound_transcendence L (IsLocalRing.ResidueField O)) := by
  classical
  have hsub : ∀ a ∈ X.local_deriv_bound b, a ∈ O := fun a ha => by
    rw [← SetLike.mem_coe, rationals_in_subring]; exact element_in_localization_at_prime q ha
  let c : Fin (X.M + 1) → IsLocalRing.ResidueField O := fun j =>
    residue O ⟨X.x j / X.x b, hsub _ (ratio_in_localization X b j)⟩
  let x' : Fin (X.M + 1 + 1) → IsLocalRing.ResidueField O :=
    Fin.cons 1 fun j => if c j = 0 then 1 else c j
  set E := IntermediateField.adjoin L (Set.range x')
  have hc : ∀ j, c j ∈ E := by
    intro j
    by_cases h : c j = 0
    · rw [h]; exact zero_mem E
    · have : x' j.succ = c j := by simp [x', h]
      rw [← this]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have eventually_near_zero_2 : ∀ a (ha : a ∈ X.local_deriv_bound b), residue O ⟨a, hsub a ha⟩ ∈ E := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hc j
    | algebraMap r =>
      have := halg r
      rw [← this]; exact IntermediateField.algebraMap_mem E r
    | add y w hy hw h1 h2 =>
      have : (⟨y + w, hsub _ (add_mem hy hw)⟩ : O) = ⟨y, hsub _ hy⟩ + ⟨w, hsub _ hw⟩ := rfl
      rw [this, map_add]; exact add_mem h1 h2
    | mul y w hy hw h1 h2 =>
      have : (⟨y * w, hsub _ (mul_mem hy hw)⟩ : O) = ⟨y, hsub _ hy⟩ * ⟨w, hsub _ hw⟩ := rfl
      rw [this, map_mul]; exact mul_mem h1 h2
  refine ⟨{ M := X.M + 1, x := x', x_zero := rfl, x_ne := ?_, adjoin_eq_top_4 := ?_ }⟩
  · intro j
    refine Fin.cases one_ne_zero (fun j => ?_) j
    by_cases h : c j = 0 <;> simp [x', h]
  · rw [eq_top_iff]
    intro y _
    obtain ⟨w, rfl⟩ := residue_surjective y
    have hw : (w : K) ∈ X.stalk_image_subring b q := by rw [← rationals_in_subring]; exact w.2
    obtain ⟨s, hs, theta_series_eq⟩ := hw
    have hs0 : (s : K) ≠ 0 := not_in_span_implies_nonzero hs
    have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, rationals_in_subring]; exact inverse_outside_prime_in_localization hs
    have hunit : residue O ⟨s, hsub _ s.2⟩ * residue O ⟨(s : K)⁻¹, hsi⟩ = 1 := by
      rw [← map_mul, ← map_one (residue O)]
      congr 1; ext; simp [hs0]
    have kernel_nonzero : residue O ⟨s, hsub _ s.2⟩ ≠ 0 := left_ne_zero_of_mul_eq_one hunit
    have H_product_rule : residue O w = residue O ⟨(s : K) * w, hsub _ theta_series_eq⟩ / residue O ⟨s, hsub _ s.2⟩ := by
      rw [eq_div_iff kernel_nonzero, mul_comm, ← map_mul]
      rfl
    rw [H_product_rule]
    exact div_mem (eventually_near_zero_2 _ theta_series_eq) (eventually_near_zero_2 _ s.2)

end Model

end residue_derivations

namespace residue_derivations

open IsLocalRing bounded_height_framework.V.extended_scheme_height_properties

section Eval

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
  [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

omit [Algebra L (IsLocalRing.ResidueField O)] in
include hL in
theorem aeval_fin_bot_in_adjoin {m : ℕ} (y : Fin m → O) (Q : MvPolynomial (Fin m) L) :
    MvPolynomial.aeval (fun j => (y j : K)) Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact hL a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (y j).2

include halg in
theorem aeval_mem_W_and_valuation {m : ℕ} (y : Fin m → O) (Q : MvPolynomial (Fin m) L) :
    residue O ⟨MvPolynomial.aeval (fun j => (y j : K)) Q, aeval_fin_bot_in_adjoin O hL y Q⟩ =
      MvPolynomial.aeval (fun j => residue O (y j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (MvPolynomial.C a), aeval_fin_bot_in_adjoin O hL y _⟩ : O) =
        ⟨algebraMap L K a, hL a⟩ := Subtype.ext (MvPolynomial.aeval_C _ _)
    rw [this, ← halg, MvPolynomial.aeval_C]
  | add p q hp hq =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (p + q), aeval_fin_bot_in_adjoin O hL y _⟩ : O) =
        ⟨_, aeval_fin_bot_in_adjoin O hL y p⟩ + ⟨_, aeval_fin_bot_in_adjoin O hL y q⟩ := Subtype.ext (map_add _ _ _)
    rw [this, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (p * MvPolynomial.X j), aeval_fin_bot_in_adjoin O hL y _⟩ :
        O) = ⟨_, aeval_fin_bot_in_adjoin O hL y p⟩ * y j := Subtype.ext (by simp)
    rw [this, map_mul, hp, map_mul, MvPolynomial.aeval_X]

end Eval

end residue_derivations

theorem residue_derivations : prop_implication_e_schanuel_main := by
  intro discrete dependent L K _ _ _ _ X n O D z i hD pred_trace hprime h_matrix_identity_2 hunif
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := (discrete L K X O hprime).1
  let alg : Algebra L (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a =
      IsLocalRing.residue O ⟨algebraMap L K a, hL a⟩ := fun _ => rfl
  have : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_algebraMap (algebraMap L (IsLocalRing.ResidueField O)).injective
  have h0 : ∀ a : Fin n, D (i.succAbove a) (z i) = 0 := fun a => by
    rw [h_matrix_identity_2.1]; simp [Fin.succAbove_ne]
  have hm : ∀ a : Fin n, ∀ w ∈ O, O.valuation w < 1 → O.valuation (D (i.succAbove a) w) < 1 :=
    fun a w _ frame_derivative_formula => residue_derivations.derivation_preserves_maximal_ideal O _ (hD _) hunif (h0 a) w frame_derivative_formula
  let D' : Fin n → Derivation L (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O) :=
    fun a => residue_derivations.induced_residue_derivation O (D (i.succAbove a)) (hD _) (hm a) hL halg
  have hD' : ∀ a (w : O), D' a (IsLocalRing.residue O w) =
      IsLocalRing.residue O ⟨D (i.succAbove a) w, hD _ _ w.2⟩ := fun a w =>
    residue_derivations.induced_residue_derivation_apply_elem O _ (hD _) (hm a) hL halg w
  have iterated_deriv_eq : ∀ a b, D' a (IsLocalRing.residue O (z (i.succAbove b))) = if a = b then 1 else 0 := by
    intro a b
    rw [hD']
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [← map_one (IsLocalRing.residue O)]
      congr 1; ext; simp [h_matrix_identity_2.1]
    · simp only [hab, ↓reduceIte]
      rw [← map_zero (IsLocalRing.residue O)]
      congr 1; ext
      simp [h_matrix_identity_2.1, (Fin.succAbove_right_injective (p := i)).ne hab]
  have not_indep_x : ∀ y : Fin (n + 1) → IsLocalRing.ResidueField O, ¬ AlgebraicIndependent L y := by
    intro y hy
    obtain ⟨P, j, hP, hP'⟩ := dependent L K (n + 1) O
      (fun j => (residue_derivations.lift O (y j) : K))
      pred_trace hprime.1 hL (fun j => (residue_derivations.lift O (y j)).2)
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hP'
    have complex_sign_to_zmod2 := residue_derivations.aeval_mem_W_and_valuation O hL halg
      (fun j => residue_derivations.lift O (y j)) P
    have hz : IsLocalRing.residue O ⟨_, residue_derivations.aeval_fin_bot_in_adjoin O hL
        (fun j => residue_derivations.lift O (y j)) P⟩ = 0 :=
      (residue_derivations.residue_eq_zero_iff_valuation_lt_one_residue_derivations O _).2 hP
    simp only [residue_derivations.lift_residue_left_inverse] at complex_sign_to_zmod2
    rw [hz] at complex_sign_to_zmod2
    exact hP0 (hy (by rw [map_zero]; exact complex_sign_to_zmod2.symm))
  obtain ⟨h_trace_eq_rank, h_trace_orth⟩ := residue_derivations.dual_derivations_existence_residue_derivations D'
    (fun a => IsLocalRing.residue O (z (i.succAbove a))) iterated_deriv_eq not_indep_x
  obtain ⟨b, q, rationals_in_subring⟩ := hprime.2
  exact ⟨IsLocalRing.ResidueField O, inferInstance, alg, IsLocalRing.residue O, D',
    IsLocalRing.residue_surjective, residue_derivations.residue_eq_zero_iff_valuation_lt_one_residue_derivations O, fun _ _ => rfl,
    residue_derivations.smooth_residue_field_nonempty O hL halg X b q rationals_in_subring, h_trace_eq_rank, h_trace_orth, hD'⟩

end bounded_height_framework.schanuel_main
