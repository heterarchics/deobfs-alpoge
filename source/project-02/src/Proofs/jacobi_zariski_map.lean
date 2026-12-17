import Proofs.minkowski_lattice_construction

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField MvPolynomial

section Linear
variable {R : Type} [CommRing R] {σ : Type} [DecidableEq σ]

private theorem linear_coeff_of_product (f g : MvPolynomial σ R) (j : σ) :
    (f * g).coeff (Finsupp.single j 1) =
      f.coeff 0 * g.coeff (Finsupp.single j 1) + f.coeff (Finsupp.single j 1) * g.coeff 0 := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp

private theorem degree_one_is_single {μ : σ →₀ ℕ} (h : μ.degree = 1) :
    ∃ j, μ = Finsupp.single j 1 := by
  by_cases h0 : μ = 0
  · subst h0
    simp at h
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  refine ⟨j, ?_⟩
  have hle : Finsupp.single j 1 ≤ μ := by
    rw [Finsupp.single_le_iff]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  have e : μ = Finsupp.single j 1 + (μ - Finsupp.single j 1) := (add_tsub_cancel_of_le hle).symm
  have hd := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single, h] at hd
  have h2 : (μ - Finsupp.single j 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h2
  rw [e, h2, add_zero]

end Linear

section Gradient
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private theorem coeff_zero_eq_aeval (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (polynomial_evaluation_shift s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private def braid_vector (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F :=
  fun j => (polynomial_evaluation_shift s P).coeff (Finsupp.single j 1)

private theorem taylor_series_of_zero (s : Fin r → 𝓞 F) : braid_vector s 0 = 0 := by
  funext j
  simp [braid_vector, polynomial_evaluation_shift]

private theorem jacobi_map_add (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    braid_vector s (P + Q) = braid_vector s P + braid_vector s Q := by
  funext j
  simp [braid_vector, polynomial_evaluation_shift]

private theorem jacobi_map_sub (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    braid_vector s (P - Q) = braid_vector s P - braid_vector s Q := by
  funext j
  simp [braid_vector, polynomial_evaluation_shift]

private theorem jacobi_map_levitzki (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    braid_vector s (P * Q) = aeval s P • braid_vector s Q + aeval s Q • braid_vector s P := by
  funext j
  have hP := coeff_zero_eq_aeval s P
  have hQ := coeff_zero_eq_aeval s Q
  simp only [polynomial_evaluation_shift] at hP hQ
  simp only [braid_vector, polynomial_evaluation_shift, map_mul, linear_coeff_of_product, hP, hQ, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem jacobi_map_variable (s : Fin r → 𝓞 F) (i : Fin r) : braid_vector s (X i) = Pi.single i 1 := by
  funext j
  simp [braid_vector, polynomial_evaluation_shift, coeff_X', coeff_C, Pi.single_apply, Finsupp.single_left_inj, eq_comm]

private def jacobi_submodule (s : Fin r → 𝓞 F) : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) (braid_vector s '' (obstruction_set s : Set (MvPolynomial (Fin r) ℤ)))

private theorem jacobi_quotient_well_defined (s : Fin r → 𝓞 F) {P Q : MvPolynomial (Fin r) ℤ} (h : aeval s P = aeval s Q) :
    (Submodule.Quotient.mk (braid_vector s P) : (Fin r → 𝓞 F) ⧸ jacobi_submodule s) = Submodule.Quotient.mk (braid_vector s Q) := by
  rw [Submodule.Quotient.eq, ← jacobi_map_sub]
  refine Submodule.subset_span ⟨P - Q, ?_, rfl⟩
  change P - Q ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp [h]

private def jacobi_derivation_algebraic_number_theory_minkowski (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) :
    Derivation ℤ (𝓞 F) ((Fin r → 𝓞 F) ⧸ jacobi_submodule s) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun a => Submodule.Quotient.mk (braid_vector s (Function.surjInv hs a))
      map_zero' := by
        rw [jacobi_quotient_well_defined s ((Function.surjInv_eq hs 0).trans (map_zero (aeval s)).symm), taylor_series_of_zero]
        rfl
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add, ← jacobi_map_add]
        refine jacobi_quotient_well_defined s ?_
        rw [map_add]
        exact (Function.surjInv_eq hs _).trans
          (congrArg₂ (· + ·) (Function.surjInv_eq hs a) (Function.surjInv_eq hs b)).symm })
    fun a b => by
      simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      have ha : aeval s (Function.surjInv hs a) = a := Function.surjInv_eq hs a
      have hb : aeval s (Function.surjInv hs b) = b := Function.surjInv_eq hs b
      rw [jacobi_quotient_well_defined s (Q := Function.surjInv hs a * Function.surjInv hs b)
        (by rw [map_mul, ha, hb]; exact Function.surjInv_eq hs _), jacobi_map_levitzki, ha, hb]

private theorem jacobi_derivation_on_variables (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (i : Fin r) :
    jacobi_derivation_algebraic_number_theory_minkowski s hs (s i) = Submodule.Quotient.mk (Pi.single i 1) := by
  rw [← jacobi_map_variable]
  exact jacobi_quotient_well_defined s ((Function.surjInv_eq hs (s i)).trans (aeval_X s i).symm)

private theorem jacobi_submodule_generator_decomposition (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) {v : Fin r → 𝓞 F}
    (frame_derivative_formula : v ∈ jacobi_submodule s) : ∃ P ∈ obstruction_set s, braid_vector s P = v := by
  induction frame_derivative_formula using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨P, hP, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, taylor_series_of_zero s⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, Ideal.add_mem _ hP hQ, jacobi_map_add s P Q⟩
  | smul c x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ'⟩ := hs c
    have hQ : aeval s Q = c := hQ'
    refine ⟨Q * P, Ideal.mul_mem_left _ _ hP, ?_⟩
    have hP0 : aeval s P = 0 := RingHom.mem_ker.1 hP
    rw [jacobi_map_levitzki, hQ, hP0, zero_smul, add_zero]

private theorem jacobi_generator_coefficient_condition (s : Fin r → 𝓞 F) {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ obstruction_set s)
    (δ : 𝓞 F) (i : Fin r) (h : braid_vector s P = δ • Pi.single i 1) :
    polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
  intro μ hμ
  rcases Nat.lt_or_ge μ.degree 1 with h0 | h1
  · obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
    rw [coeff_zero_eq_aeval, RingHom.mem_ker.1 hP]
    simp
  · obtain ⟨j, rfl⟩ := degree_one_is_single (show μ.degree = 1 by omega)
    have hj := congrFun h j
    simp only [braid_vector, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj, coeff_C_mul, coeff_X']
    simp [Pi.single_apply, Finsupp.single_left_inj, eq_comm]

end Gradient

theorem main_result_51 : secondary_implication_chain_algebraic_number_theory_minkowski_3 := by
  intro hK left_kernel_of_one_minus_eps F _ _ m δ x hδ r s hs
  have h_sum_eq_10 : ∀ i, ∃ P, polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
    intro i
    have h_forall_b_y : Submodule.Quotient.mk (δ • Pi.single i 1) = (0 : (Fin r → 𝓞 F) ⧸ jacobi_submodule s) := by
      rw [Submodule.Quotient.mk_smul, ← jacobi_derivation_on_variables s hs i,
        ← Derivation.liftKaehlerDifferential_comp_D, ← LinearMap.map_smul, hK F δ (s i) hδ, map_zero]
    obtain ⟨P, hP, hg⟩ := jacobi_submodule_generator_decomposition s hs ((Submodule.Quotient.mk_eq_zero _).1 h_forall_b_y)
    exact ⟨P, jacobi_generator_coefficient_condition s hP δ i hg⟩
  obtain ⟨P, hP⟩ := left_kernel_of_one_minus_eps F r m s δ hs h_sum_eq_10 (C x)
  refine ⟨P, fun μ hμ => ?_⟩
  have h := hP μ hμ
  rw [← map_mul] at h
  exact h

end bounded_height_framework.algebraic_number_theory_minkowski
