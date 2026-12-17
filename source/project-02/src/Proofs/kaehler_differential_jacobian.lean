import Proofs.valuation_wronskian_implications

noncomputable section

open Polynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.schneider_transcendence_height.kahler_diff_algebraic_independence

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem kaehler_diff_aeval_minus_derivative (A : Subalgebra k K) (N : Submodule K Ω[K⁄k])
    (hA : ∀ a ∈ A, KaehlerDifferential.D k K a ∈ N) (x : K) (f : A[X]) :
    KaehlerDifferential.D k K (aeval x f) - aeval x (derivative f) • KaehlerDifferential.D k K x ∈ N := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    convert N.add_mem hf hg using 1
    simp only [map_add, add_smul]
    abel
  | monomial n c =>
    have key : KaehlerDifferential.D k K (aeval x (monomial n c)) -
        aeval x (derivative (monomial n c)) • KaehlerDifferential.D k K x =
          x ^ n • KaehlerDifferential.D k K (algebraMap A K c) := by
      rw [derivative_monomial, aeval_monomial, aeval_monomial, Derivation.leibniz,
        Derivation.leibniz_pow]
      simp only [map_mul, map_natCast]
      module
    rw [key]
    exact N.smul_mem _ (hA _ c.2)

theorem kaehler_diff_adjoin_in_submodule {S : Set K} (N : Submodule K Ω[K⁄k])
    (hS : ∀ s ∈ S, KaehlerDifferential.D k K s ∈ N) :
    ∀ a ∈ Algebra.adjoin k S, KaehlerDifferential.D k K a ∈ N := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [Derivation.leibniz]
    exact N.add_mem (N.smul_mem _ hy) (N.smul_mem _ hx)

theorem kaehler_diff_algebraic_element_in_N [CharZero k] (A : Subalgebra k K) (N : Submodule K Ω[K⁄k])
    (hA : ∀ a ∈ A, KaehlerDifferential.D k K a ∈ N) {x : K} (hx : IsAlgebraic A x) :
    KaehlerDifferential.D k K x ∈ N := by
  have : CharZero K := (algebraMap k K).charZero_iff (algebraMap k K).injective |>.mp inferInstance
  have : CharZero A := (algebraMap A K).charZero_iff Subtype.val_injective |>.mpr inferInstance
  classical
  have hex : ∃ n, ∃ f : A[X], f ≠ 0 ∧ aeval x f = 0 ∧ f.natDegree = n := by
    obtain ⟨f, hf, hfx⟩ := hx
    exact ⟨_, f, hf, hfx, rfl⟩
  obtain ⟨f, rational_in_zmultiples_implies_zero, hfx, bilinear_form_neg_left⟩ := Nat.find_spec hex
  have total_coeff_degree : f.natDegree ≠ 0 := by
    intro h
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h
    rw [aeval_C] at hfx
    exact rational_in_zmultiples_implies_zero (by rw [(FaithfulSMul.algebraMap_eq_zero_iff A K).mp hfx, C_0])
  have hd : aeval x (derivative f) ≠ 0 := by
    intro h
    have h1 := Nat.find_min' hex ⟨derivative f, derivative_ne_zero.mpr total_coeff_degree, h, rfl⟩
    have h2 := natDegree_derivative_lt total_coeff_degree
    omega
  have hmem := kaehler_diff_aeval_minus_derivative A N hA x f
  rw [hfx, map_zero, zero_sub, neg_mem_iff] at hmem
  exact (N.smul_mem_iff hd).mp hmem

theorem linear_indep_diff_implies_alg_indep [CharZero k] :
    ∀ (n : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ τ : ι → K,
      LinearIndependent K (fun i => KaehlerDifferential.D k K (τ i)) → AlgebraicIndependent k τ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ hcard τ h_linear_map_2
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact algebraicIndependent_empty_type
  classical
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image i]
  refine ⟨ih _ (hcard ▸ Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp))
    {j // j ≠ i} rfl _ (h_linear_map_2.comp _ Subtype.val_injective), fun halg => ?_⟩
  refine (linearIndependent_iff_notMem_span.mp h_linear_map_2 i) (kaehler_diff_algebraic_element_in_N _ _ ?_ halg)
  refine kaehler_diff_adjoin_in_submodule _ ?_
  rintro _ ⟨j, hj, rfl⟩
  exact Submodule.subset_span ⟨j, by simpa using hj, rfl⟩

theorem jacobian_nonzero_implies_alg_indep [CharZero k] {p : ℕ} (τ : Fin p → K)
    (h : kaehler_differential_wedge k p τ ≠ 0) : AlgebraicIndependent k τ := by
  refine linear_indep_diff_implies_alg_indep _ (Fin p) rfl τ ?_
  by_contra h_linear_map_2
  exact h (AlternatingMap.map_linearDependent (exteriorPower.ιMulti K p) _ h_linear_map_2)

def det_lifted_derivations {p : ℕ} (D : Fin p → Derivation k K K) : ⋀[K]^p (Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating : (Fin p → K) [⋀^Fin p]→ₗ[K] K).compLinearMap
      (LinearMap.pi fun a => (D a).liftKaehlerDifferential))

theorem det_lifted_derivations_eval {p : ℕ} (D : Fin p → Derivation k K K) (z : Fin p → K) :
    det_lifted_derivations D (kaehler_differential_wedge k p z) = (Matrix.of fun a i => D a (z i)).det := by
  rw [det_lifted_derivations, kaehler_differential_wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply, ← Matrix.det_transpose]
  congr 1
  ext i a
  simp [Derivation.liftKaehlerDifferential_comp_D]

def neg_eval_linear_map {p : ℕ} (m : ℕ) (D : Fin p → Derivation k K K) : tensor_exterior_power k K p m →ₗ[K] K :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap fun _ => det_lifted_derivations D)

theorem derivation_wedge_tprod_eval {p : ℕ} (m : ℕ) (D : Fin p → Derivation k K K)
    (w : Fin m → ⋀[K]^p (Ω[K⁄k])) :
    neg_eval_linear_map m D (PiTensorProduct.tprod K w) = ∏ e, det_lifted_derivations D (w e) := by
  simp [neg_eval_linear_map]

end kahler_diff_algebraic_independence

theorem wronskian_linear_map_proof : weight_bounded_pointwise_existence := by
  intro k K _ _ _ _ p
  refine ⟨fun τ h => kahler_diff_algebraic_independence.jacobian_nonzero_implies_alg_indep τ h,
    fun m D => ⟨kahler_diff_algebraic_independence.neg_eval_linear_map m D, fun z => ?_⟩⟩
  simp [kahler_diff_algebraic_independence.derivation_wedge_tprod_eval, kahler_diff_algebraic_independence.det_lifted_derivations_eval]

end bounded_height_framework.schneider_transcendence_height
