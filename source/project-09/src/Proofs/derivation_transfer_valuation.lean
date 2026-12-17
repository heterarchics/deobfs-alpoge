import Proofs.schanuel_height_framework
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.Integral

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial Module bounded_height_framework.V.extended_scheme_height_properties

namespace prop_implication_i

theorem integral_element_in_valuation_subring_derivation_transfer_valuation {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : IsIntegral ℚ x) : x ∈ O := by
  obtain ⟨⟨m, hm⟩, h_deriv_on_ratfunc⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hx
  have h1 : IsIntegral O ((m : K) * x) := by
    have := h_deriv_on_ratfunc.tower_top (A := O)
    simpa [Submonoid.smul_def, zsmul_eq_mul] using this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hm
  have hx' : x = ((m : K) * x) * (((m : ℚ)⁻¹ : ℚ) : K) := by
    push_cast
    field_simp
  rw [hx', ← hz]
  exact mul_mem z.2 (hO _)

theorem transfer_of_property_to_extension (hT : property_v_rational_descent) (hD : property_v_derivations_basis_kahler_differential_scheme_theory_2)
    (hF : property_v_evaluation_determinant) (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (n : ℕ) (hK : has_transcendence_basis k K n) (hG : 0 < n → property_v_valuation_subring_cover k K n) :
    schanuel_condition K := by
  intro n' δ hn'
  obtain ⟨δ₀⟩ := hD K n (hT k K n hK)
  have hnn : n' = n := Fin.equiv_iff_eq.mp ⟨δ.indexEquiv δ₀⟩
  subst hnn
  obtain ⟨-, m, ω, ⟨h_orthogonal_nilpotent, g, hg, h_remainder_10⟩, hreg⟩ := hG hn'
  obtain ⟨ev, hinj, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hF k K n' m δ
  have h0 : ev (ω 0) ≠ 0 := fun h => h_orthogonal_nilpotent (hinj (h.trans (map_zero ev).symm))
  refine ⟨m, fun i => ev (ω i), ?_, ?_⟩
  · have h_ratio_in_oval : (fun i : Fin n' => ev (ω i.succ) / ev (ω 0)) = g := by
      funext i
      rw [h_remainder_10, map_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]
    rw [h_ratio_in_oval]
    exact hg.restrictScalars (algebraMap ℚ k).injective
  · intro i O hO
    have hk : ∀ a : k, algebraMap k K a ∈ O := fun a =>
      integral_element_in_valuation_subring_derivation_transfer_valuation O hO (by
        simpa using (Algebra.IsIntegral.isIntegral (R := ℚ) a).map (IsScalarTower.toAlgHom ℚ k K))
    obtain ⟨t, c, z, hc, hz, h_key_witness⟩ := hreg i O hk
    simp only [h_key_witness, map_sum, map_smul, homogeneous_form_eval_diophantine_approximation_main_2]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hmem : (∏ e, (Matrix.of fun i j => δ j (z a e i)).det) ∈
        Submodule.span O {w | ∃ z : Fin m → Fin n' → O, w = ∏ e, matrix_determinant_algebraic_height_bounds_5 δ fun a => z e a} :=
      Submodule.subset_span ⟨fun e b => ⟨z a e b, hz a e b⟩, rfl⟩
    have := Submodule.smul_mem _ (⟨c a, hc a⟩ : O) hmem
    simpa [Algebra.smul_def] using this


variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

def derivation_conjugate_by_ring_equiv_derivation_transfer_valuation (e : K ≃+* L) (D : Derivation ℚ L L) : Derivation ℚ K K where
  toFun x := e.symm (D (e x))
  map_add' x y := by simp
  map_smul' q x := by simp [map_rat_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul]

theorem derivation_conjugate_evaluation (e : K ≃+* L) (D : Derivation ℚ L L) (x : K) :
    derivation_conjugate_by_ring_equiv_derivation_transfer_valuation e D x = e.symm (D (e x)) := rfl

theorem derivation_conjugate_inverse (e : K ≃+* L) (D : Derivation ℚ K K) :
    derivation_conjugate_by_ring_equiv_derivation_transfer_valuation e (derivation_conjugate_by_ring_equiv_derivation_transfer_valuation e.symm D) = D := by
  ext x
  simp [derivation_conjugate_evaluation]

theorem derivation_conjugate_linear_combination (e : K ≃+* L) {n : ℕ} (c : Fin n → L) (D : Fin n → Derivation ℚ L L) :
    derivation_conjugate_by_ring_equiv_derivation_transfer_valuation e (∑ i, c i • D i) = ∑ i, e.symm (c i) • derivation_conjugate_by_ring_equiv_derivation_transfer_valuation e (D i) := by
  ext x
  simp [derivation_conjugate_evaluation, map_sum, smul_eq_mul]

def transfer_basis_of_derivations (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) :
    Basis (Fin n) K (Derivation ℚ K K) :=
  Basis.mk (v := fun j => derivation_conjugate_by_ring_equiv_derivation_transfer_valuation e (δ j))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hL : ∑ j, e (g j) • δ j = 0 := by
        ext y
        have := congrArg (fun D : Derivation ℚ K K => e (D (e.symm y))) hg
        simpa [derivation_conjugate_evaluation, Derivation.coe_sum_linearMap, map_sum, smul_eq_mul] using this
      have := Fintype.linearIndependent_iff.mp δ.linearIndependent _ hL i
      simpa using this)
    (by
      rintro D -
      have h := δ.sum_repr (derivation_conjugate_by_ring_equiv_derivation_transfer_valuation e.symm D)
      rw [← derivation_conjugate_inverse e D, ← h, derivation_conjugate_linear_combination]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

theorem transfer_basis_derivations_apply (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) (j : Fin n)
    (x : K) : transfer_basis_of_derivations e δ j x = e.symm (δ j (e x)) := by
  simp [transfer_basis_of_derivations, derivation_conjugate_evaluation]

theorem transfer_basis_repr_commutes (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L))
    (z : Fin n → K) : e (matrix_determinant_algebraic_height_bounds_5 (transfer_basis_of_derivations e δ) z) = matrix_determinant_algebraic_height_bounds_5 δ fun a => e (z a) := by
  have h : (Matrix.of fun i j => transfer_basis_of_derivations e δ j (z i)) =
      (e.symm : L →+* K).mapMatrix (Matrix.of fun i j => δ j (e (z i))) := by
    ext i j
    simp [transfer_basis_derivations_apply]
  simp only [matrix_determinant_algebraic_height_bounds_5]
  rw [h, ← RingHom.map_det]
  simp

theorem transfer_property_K_to_L (e : K ≃+* L) (hK : schanuel_condition K) : schanuel_condition L := by
  intro n δ hn
  obtain ⟨m, f, hind, h_deformation⟩ := hK n (transfer_basis_of_derivations e δ) hn
  refine ⟨m, fun i => e (f i), ?_, ?_⟩
  · convert hind.map' (f := (e : K →+* L).toRatAlgHom) e.injective using 1
    funext i
    simp [map_div₀]
  · intro i O hO
    have h_comap_bound : ∀ q : ℚ, (q : K) ∈ O.comap (e : K →+* L) := fun q => by
      simpa [ValuationSubring.mem_comap] using hO q
    refine Submodule.span_induction
      (p := fun x _ => e x ∈ Submodule.span O
        {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrix_determinant_algebraic_height_bounds_5 δ fun a => z e a}) ?_ ?_ ?_ ?_
      (h_deformation i _ h_comap_bound)
    · rintro _ ⟨z, rfl⟩
      refine Submodule.subset_span ⟨fun b a => ⟨e (z b a), ValuationSubring.mem_comap.mp (z b a).2⟩, ?_⟩
      simp [map_prod, transfer_basis_repr_commutes]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have h := Submodule.smul_mem _ (⟨e a, ValuationSubring.mem_comap.mp a.2⟩ : O) hx
      simpa [Algebra.smul_def] using h

end prop_implication_i

theorem main_namespace_instance_computable_polynomial_axioms_and_schanuel : prop_implication_i := by
  intro hT hD hF
  refine ⟨?_, ?_⟩
  · intro k K _ _ _ _ _ n hK hG
    exact prop_implication_i.transfer_of_property_to_extension hT hD hF k K n hK hG
  · intro K L _ _ _ _ e hK
    exact prop_implication_i.transfer_property_K_to_L e hK

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
