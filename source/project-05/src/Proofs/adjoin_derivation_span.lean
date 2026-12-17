module
public import Proofs.jacobian_derivatives_predicate
public import Proofs.derivation_jacobian_nonsingular
public import Proofs.kernel_matrix_decomposition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {poly_ring : ι → MvPolynomial ι ℤ} {x : ι → F}
  {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}

private theorem adjoin_preimage_top {E L : Type} [Field E] [Field L] [Algebra E L]
    (S : Set L) :
    IntermediateField.adjoin E (((↑) : IntermediateField.adjoin E S → L) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_preimage_eq_of_subset]
  exact fun s hs => ⟨⟨s, IntermediateField.subset_adjoin E S hs⟩, rfl⟩

theorem derivation_span_theorem [CharZero F] (ω : gluing_data ρ) (o : Fin (r + 1))
    (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (param_bound_2 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, formally_rational_at_point x w (param_bound_2 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (phi_zero : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (phi_in_coset : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, param_bound_2 j t * MvPowerSeries.pderiv t f))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
    (hψ : ∀ f, (ψ f : fraction_ring_mv_power_series_alg_closure F d) = algebraMap _ (fraction_ring_mv_power_series_alg_closure F d) (Φ f))
    (Θ : Fin d → Derivation (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, param_bound_2 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      sum_product_convergence (hcU j) fun t =>
        (mem_convergent_power_series_subalgebra.mp f.2).bounded_pderiv hx hw0 h_w_mem_t hw t⟩)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, formally_rational_at_point x w (Q i))
    (h_pow_le_2 : ∀ i j, ∑ t, param_bound_2 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (q_pow_mu_nonneg : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, param_bound_2 j t * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl (P i) t = if i = j then 1 else 0)
    (D : Derivation (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)) :
    ∃ a : Fin d → intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl, ∀ m, D m = ∑ j, a j * Θ j m := by
  classical
  let A : Matrix (Fin c) T (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) := Matrix.of fun i t =>
    ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).bounded_pderiv hx hw0 h_w_mem_t hw t⟩
  let u : Fin d → T → intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl := fun j t => ψ ⟨param_bound_2 j t, hcU j t⟩
  let B : Matrix (Fin d) T (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) := Matrix.of fun i t =>
    ψ ⟨pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl (P i) t, single_term_satisfies_predicate ω o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl (P i) t⟩
  let y : T → intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl := fun t => D (ψ ⟨w t, valuation_on_variables (t : ι)⟩)
  have h_deriv_indep := derivation_on_variable_derivations_and_power_series_independence hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl param_bound_2 hcU Φ ψ Θ hΘ
  have hA : (Matrix.of fun i j => A i (C (.inl j))).det ≠ 0 :=
    jacobian_det_nonsingular hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl Φ ψ C Q hQ q_pow_mu_nonneg
  have hu : ∀ j, A.mulVec (u j) = 0 := by
    intro j
    funext i
    have h := derivation_sum_zero hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl param_bound_2 Φ phi_zero phi_in_coset ψ hψ Q hQ h_pow_le_2 (Θ j) i
    simp only [h_deriv_indep] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, u, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hB : ∀ i j, (B.mulVec (u j)) i = if i = j then 1 else 0 := by
    intro i j
    have e : (∑ t, (⟨pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl (P i) t,
        single_term_satisfies_predicate ω o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl (P i) t⟩ : convergent_power_series_subalgebra x w) *
        ⟨param_bound_2 j t, hcU j t⟩) = if i = j then 1 else 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
      rw [Finset.sum_congr rfl fun t _ => mul_comm _ _, hP i j]
      split_ifs <;> simp
    have e' := congrArg ψ e
    simp only [map_sum, map_mul] at e'
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, B, u]
    rw [e']
    split_ifs <;> simp
  have hy : A.mulVec y = 0 := by
    funext i
    have h := derivation_sum_zero hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl param_bound_2 Φ phi_zero phi_in_coset ψ hψ Q hQ h_pow_le_2 D i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, y, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have second_component_5 := kernel_decomposition_via_matrix C A hA u hu B hB hy
  refine ⟨B.mulVec y, ?_⟩
  set a := B.mulVec y
  let D' : Derivation (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) :=
    Derivation.mk'
      { toFun := fun m => ∑ j, a j * Θ j m
        map_add' := fun m m' => by
          simp only [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun e m => by
          rw [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [(Θ j).map_smul, mul_smul_comm] }
      fun p q => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hD' : ∀ m, D' m = ∑ j, a j * Θ j m := fun m => rfl
  have hypothesis_name : ∀ t : T,
      D (ψ ⟨w t, valuation_on_variables (t : ι)⟩) = D' (ψ ⟨w t, valuation_on_variables (t : ι)⟩) := by
    intro t
    rw [hD']
    have h := congrFun second_component_5 t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [h_deriv_indep]
    exact h
  have hreg : ∀ f, D (ψ f) = D' (ψ f) := by
    intro f
    have h1 : D (ψ f) = ∑ t : T, D (ψ ⟨w t, valuation_on_variables (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (mem_convergent_power_series_subalgebra.mp f.2).bounded_pderiv hx hw0 h_w_mem_t hw t⟩ :=
      derivation_power_series_formula hx hw0 h_w_mem_t hw ψ (D.restrictScalars F) f
    have h2 : D' (ψ f) = ∑ t : T, D' (ψ ⟨w t, valuation_on_variables (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (mem_convergent_power_series_subalgebra.mp f.2).bounded_pderiv hx hw0 h_w_mem_t hw t⟩ :=
      derivation_power_series_formula hx hw0 h_w_mem_t hw ψ (D'.restrictScalars F) f
    rw [h1, h2]
    simp only [hypothesis_name]
  have h_d_mul_d_inv : D = D' := by
    refine derivation_unique_on_generating_set (adjoin_preimage_top _) ?_
    rintro s ⟨l, hl⟩
    have hs : s = ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩ := Subtype.ext (by rw [hψ]; exact hl.symm)
    rw [hs]
    exact hreg _
  intro m
  rw [← hD', ← h_d_mul_d_inv]

end valuation_height_bounds_4.derivations_and_power_series_independence
