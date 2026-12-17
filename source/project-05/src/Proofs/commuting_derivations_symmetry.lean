module
public import Proofs.jacobian_determinant_ratio

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

private theorem e_aeval_commutes {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l))) (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval (fun l => w (witt_index_inr_inr_inr_inl l)) p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp_rw [h_e_on_witt_generators]
  exact (MvPolynomial.comp_aeval_apply (fun l => w (witt_index_inr_inr_inr_inl l))
    (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) p).symm

theorem e_D_commutes_pderiv {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (o : Fin (r + 1)) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_ev_and_height_bound : Z.o = o)
    (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l))) (ν : Fin Z.n ≃ T)
    (h_z_eq_eval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.submodule_x ω a (Z.D s)) = algebraMap _ _ (pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a (ν s)) := by
  subst h_ev_and_height_bound
  simp only [number_field_data_structure_derivations_and_power_series_independence.submodule_x, pderiv_eval_matrix_entry, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [e_aeval_commutes Z T w witt_index_inr_inr_inr_inl e h_e_on_witt_generators, h_z_eq_eval s _ _ (h_e_on_witt_generators l)]

theorem e_derivation_commutes {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (o : Fin (r + 1)) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_ev_and_height_bound : Z.o = o)
    (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l))) (V : Derivation ℚ Z.K Z.K)
    (base_exp_two_b_pow_b : T → MvPowerSeries T F)
    (hV : ∀ (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V y) = algebraMap _ _ (∑ t, base_exp_two_b_pow_b t * MvPowerSeries.pderiv t Y)) (a : Fin ω.g) :
    e (Z.submodule_x ω a V) = algebraMap _ _ (∑ t, base_exp_two_b_pow_b t * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t) := by
  subst h_ev_and_height_bound
  simp only [number_field_data_structure_derivations_and_power_series_independence.submodule_x, pderiv_eval_matrix_entry, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [e_aeval_commutes Z T w witt_index_inr_inr_inr_inl e h_e_on_witt_generators, hV _ _ (h_e_on_witt_generators l)]
  simp only [map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem e_commutes_derivations_and_power_series_independence_2 {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (o : Fin (r + 1)) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_ev_and_height_bound : Z.o = o)
    (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l))) (ν : Fin Z.n ≃ T)
    (h_z_eq_eval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I : Fin Z.n → Fin ω.g) :
    e (Z.cross_product_symmetry (fun a i => Z.submodule_x ω a (Z.D i)) I) = algebraMap _ _ (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I) := by
  simp only [number_field_data_structure_derivations_and_power_series_independence.cross_product_symmetry, jacobian_determinant_derivations_and_power_series_independence, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [e_D_commutes_pderiv ω o Z T w witt_index_inr_inr_inr_inl e h_ev_and_height_bound h_e_on_witt_generators ν h_z_eq_eval]

theorem e_commutes_derivations_and_power_series_independence_3 {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (o : Fin (r + 1)) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_ev_and_height_bound : Z.o = o)
    (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l))) (ν : Fin Z.n ≃ T)
    (h_z_eq_eval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (I₀ I : Fin Z.n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I₀) ≠ 0) :
    e (Z.ratio_def ω I₀ I) = algebraMap _ _ (jacobian_ratio ω o w witt_index_inr_inr_inr_inl ν I₀ I) := by
  have hinv : algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I₀)⁻¹ =
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
        (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I₀))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, MvPowerSeries.mul_inv_cancel _ h₀, map_one])
  rw [number_field_data_structure_derivations_and_power_series_independence.ratio_def, map_div₀, e_commutes_derivations_and_power_series_independence_2 ω o Z T w witt_index_inr_inr_inr_inl e h_ev_and_height_bound h_e_on_witt_generators ν h_z_eq_eval,
    e_commutes_derivations_and_power_series_independence_2 ω o Z T w witt_index_inr_inr_inr_inl e h_ev_and_height_bound h_e_on_witt_generators ν h_z_eq_eval, jacobian_ratio, map_mul, hinv, div_eq_mul_inv]

theorem commuting_derivations_symmetry {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l))) {d : ℕ} (n_dim : ι)
    (hcov : ∀ i, i = n_dim ∨ ∃ l, i = witt_index_inr_inr_inr_inl l) (x : ι → F)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (wt_eq_prod_formula : w n_dim = algebraMap F (MvPowerSeries T F) (x n_dim)) (V : Fin d → Derivation ℚ Z.K Z.K)
    (param_bound_2 : Fin d → T → MvPowerSeries T F)
    (hV : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V j y) = algebraMap _ _ (∑ t, param_bound_2 j t * MvPowerSeries.pderiv t Y))
    (hcomm : ∀ i j, ⁅V i, V j⁆ = 0) (i j : Fin d) (t : T) :
    ∑ t', param_bound_2 i t' * MvPowerSeries.pderiv t' (param_bound_2 j t) =
      ∑ t', param_bound_2 j t' * MvPowerSeries.pderiv t' (param_bound_2 i t) := by
  classical
  have hX : ∀ t' : T, MvPowerSeries.pderiv t' (w t) = if t' = t then 1 else 0 := by
    intro t'
    rw [h_w_mem_t t, map_add, Derivation.map_algebraMap, zero_add]
    by_cases h : t' = t
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [h, MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]
  rcases hcov t with h | ⟨l, hl⟩
  · have h1 := hX t
    rw [h, wt_eq_prod_formula, Derivation.map_algebraMap] at h1
    simp at h1
  · have hy : e (Z.ξ l) = algebraMap _ _ (w t) := by rw [h_e_on_witt_generators l, ← hl]
    have h_eval_eq_algebra_map : ∀ j', e (V j' (Z.ξ l)) = algebraMap _ _ (param_bound_2 j' t) := fun j' => by
      rw [hV j' _ _ hy]
      simp [hX]
    have hc : V i (V j (Z.ξ l)) = V j (V i (Z.ξ l)) := by
      have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D (Z.ξ l)) (hcomm i j)
      simp only [Derivation.commutator_apply, Derivation.zero_apply] at h
      exact sub_eq_zero.mp h
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← hV i _ _ (h_eval_eq_algebra_map j), ← hV j _ _ (h_eval_eq_algebra_map i), hc]

end valuation_height_bounds_4.derivations_and_power_series_independence
