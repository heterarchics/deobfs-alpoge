module
public import Proofs.pderiv_aeval_chain_rule
public import Proofs.alg_hom_evaluation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField MvPolynomial

def pderiv_constant_coeff {ι F : Type} [Field F] {T : Finset ι} (w : ι → MvPowerSeries T F) (t : T) (j : ι) :
    F :=
  MvPowerSeries.constantCoeff (MvPowerSeries.pderiv t (w j))

private theorem constant_coeff_aeval_commutes_derivation_height_main {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_constant_coeff_commutes_schmidt_bunnell_jacobian {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  rw [constant_coeff_aeval_commutes_derivation_height_main]
  simp only [hw0]

theorem pderiv_cc_of_linear_series {ι F : Type} [Field F] [DecidableEq ι] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) (s t : T) :
    pderiv_constant_coeff w s t = if s = t then 1 else 0 := by
  rw [pderiv_constant_coeff, h_w_mem_t t, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X]
  by_cases h : s = t
  · subst h
    simp
  · simp [h]

theorem derivative_vanishing_sum {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (s : T) (i : ι) (hi : i ∉ T) :
    ∑ j, pderiv_constant_coeff w s j * aeval x (pderiv j (poly_ring i)) = 0 := by
  have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (hw i hi)
  simp only [schmidt_bunnell_jacobian.pderiv_aeval_chain_rule_subst_aeval_chain_rule, map_zero, map_sum, map_mul, aeval_constant_coeff_commutes_schmidt_bunnell_jacobian x w hw0]
    at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem derivative_cc_product_identity {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (schmidt_subspace_conditions N : MvPolynomial ι ℤ) (t : T) (j : ι)
    (h : aeval w schmidt_subspace_conditions * MvPowerSeries.pderiv t (w j) = aeval w N) :
    aeval x schmidt_subspace_conditions * pderiv_constant_coeff w t j = aeval x N := by
  have h' := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, aeval_constant_coeff_commutes_schmidt_bunnell_jacobian x w hw0, aeval_constant_coeff_commutes_schmidt_bunnell_jacobian x w hw0] at h'

theorem number_field_jacobian_condition {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_cross_block : z o = 1) {ι : Type} {T : Finset ι}
    (x : ι → F) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (hxc : ∀ l, x (witt_index_inr_inr_inr_inl l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l))) (rho_negative : ∀ i, aeval Z.ξ (ρ i) = 0) (s : T) :
    bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ z (fun l => pderiv_constant_coeff w s (witt_index_inr_inr_inr_inl l)) := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, aeval (fun l => w (witt_index_inr_inr_inr_inl l)) (ρ i) = 0 := fun i => by
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← alg_hom_commutes_with_aeval_schmidt_bunnell_jacobian Z e (fun l => w (witt_index_inr_inr_inr_inl l)) h_e_on_witt_generators, rho_negative, map_zero, map_zero]
  have hcc : ∀ p : MvPolynomial (Fin (r + 1)) k,
      MvPowerSeries.constantCoeff (aeval (fun l => w (witt_index_inr_inr_inr_inl l)) p) = aeval z p := fun p => by
    rw [constant_coeff_aeval_commutes_derivation_height_main]
    simp only [hw0, hxc]
  refine ⟨fun h => by simpa [h_cross_block] using congrFun h o, fun i => ⟨?_, ?_⟩⟩
  · rw [← hcc, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]
  · have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (house_zero_eq_zero_house_function_and_theta_polynomials i)
    simp only [schmidt_bunnell_jacobian.pderiv_aeval_chain_rule_subst_aeval_chain_rule, map_zero, map_sum, map_mul, hcc] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
