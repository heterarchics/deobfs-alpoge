import Proofs.schanuel_main_implications

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.height_valuation_transfer

namespace bounded_height_framework.schanuel_main

variable {K : Type} [Field K] [Algebra ℂ K] {t : K}

def transcendental_extension_data (ht : Transcendental ℂ t) (hK : IntermediateField.adjoin ℂ {t} = ⊤) : auxiliary_polynomial_system_height_bound_transcendence ℂ K where
  M := 1
  x := ![1, t]
  x_zero := rfl
  x_ne b := by
    have h : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
    fin_cases b <;> simp [h]
  adjoin_eq_top_4 := top_unique (hK.symm.le.trans (IntermediateField.adjoin.mono ℂ _ _ (Set.singleton_subset_iff.2 ⟨1, rfl⟩)))

theorem aeval_eq_univariate_aeval {A : Type} [CommRing A] [Algebra ℂ A] (G : MvPolynomial (Fin 2) ℂ) (a : A) :
    aeval ![1, a] G = Polynomial.aeval a (aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) G) := by
  rw [comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> simp

theorem ratio_preservation_schanuel_main (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (y : Fin (X.M + 1) → ℂ) (l b : Fin (X.M + 1)) (hb : y b ≠ 0) :
    maps_to_approximation_maps X (X.x l / X.x b) y (y l / y b) :=
  ⟨.X l, .X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simpa using hb, by simp, by simp⟩

theorem derivation_condition_transcendental (ht : Transcendental ℂ t) (hK : IntermediateField.adjoin ℂ {t} = ⊤)
    {D : Fin 1 → Derivation ℂ K K} (hD : lattice_pairing_integer_def D ![t]) :
    good_parametrization_structure (transcendental_extension_data ht hK) (0 : Fin 2) D ![t] Set.univ Set.univ fun w => (![1, w 0] : Fin 2 → ℂ) := by
  let A : (Fin 1 → ℂ) →L[ℂ] Fin 2 → ℂ := ContinuousLinearMap.pi ![0, ContinuousLinearMap.proj 0]
  have hψ : (fun w : Fin 1 → ℂ => (![1, w 0] : Fin 2 → ℂ)) = fun w => ![1, 0] + A w := by
    funext w i
    fin_cases i <;> simp [A]
  have hconst : ∀ (y : Fin 2 → ℂ) (c : ℂ), maps_to_approximation_maps (transcendental_extension_data ht hK) (algebraMap ℂ K c) y c := fun y c =>
    ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩
  refine ⟨hD, ⟨isOpen_univ, isOpen_univ⟩, ?_, fun w _ => ⟨⟨fun h => one_ne_zero (congrFun h (0 : Fin 2)),
    fun G _ _ hG => ?_⟩, rfl, trivial⟩, fun y _ _ hy => ⟨fun _ => y (1 : Fin 2), trivial, ?_⟩, fun C _ hC => ?_,
    fun w _ i => ?_, fun w _ i l => ?_⟩
  · exact hψ ▸ (contDiff_const.add A.contDiff).contDiffOn
  · have h := transcendental_iff.1 ht _ ((aeval_eq_univariate_aeval G t).symm.trans hG)
    exact (aeval_eq_univariate_aeval G (w 0)).trans (by rw [h, map_zero])
  · exact funext fun i : Fin 2 => by fin_cases i; exacts [hy.symm, rfl]
  · have hc : Continuous fun w : Fin 1 → ℂ => (![1, w 0] : Fin 2 → ℂ) := hψ ▸ continuous_const.add A.continuous
    refine (hC.image (f := fun (y : Fin 2 → ℂ) (_ : Fin 1) => y 1) (by fun_prop)).of_isClosed_subset
      (isClosed_univ.inter (hC.isClosed.preimage hc)) fun w hw => ⟨_, hw.2, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    rfl
  · obtain rfl := Subsingleton.elim i 0
    have h := ratio_preservation_schanuel_main (transcendental_extension_data ht hK) (![1, w 0] : Fin 2 → ℂ) (1 : Fin 2) (0 : Fin 2) one_ne_zero
    exact (congrArg₂ (fun r v => maps_to_approximation_maps (transcendental_extension_data ht hK) r (![1, w 0] : Fin 2 → ℂ) v) (div_one t) (div_one (w 0))).mp h
  · obtain rfl := Subsingleton.elim i 0
    have hf : fderiv ℂ (fun w : Fin 1 → ℂ => (![1, w 0] : Fin 2 → ℂ)) w = A := hψ ▸ (A.hasFDerivAt.const_add _).fderiv
    have key : ∀ l : Fin 2, D 0 ((![1, t] : Fin 2 → K) l / 1) = algebraMap ℂ K (A (Pi.single 0 1) l) := fun l => by
      have h := hD.1 0 0
      fin_cases l
      · simp [A]
      · simpa [A] using h
    exact (congrArg₂ (fun r (B : (Fin 1 → ℂ) →L[ℂ] Fin 2 → ℂ) => maps_to_approximation_maps (transcendental_extension_data ht hK) r
      (![1, w 0] : Fin 2 → ℂ) (B (Pi.single 0 1) l)) (key l) hf).mpr (hconst _ _)

end bounded_height_framework.schanuel_main
