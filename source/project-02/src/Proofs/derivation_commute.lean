module
public import Proofs.jacobian_determinant_ratio

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : number_field_data_structure_derivations_and_power_series_independence k r) {w_type : Type}
  {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ)

private theorem sum_derivations_apply_derivations_and_power_series_independence {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {m : Type*} (s : Finset m) (δ : m → Derivation R A A) (y : A) :
    (∑ i ∈ s, δ i) y = ∑ i ∈ s, δ i y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem number_field_data_structure_derivations_and_power_series_independence.linear_in_derivations {m : Type} [Fintype m] (a : Fin ω.g) (u : m → Z.K)
    (δ : m → Derivation ℚ Z.K Z.K) :
    Z.submodule_2 ω a (∑ i, u i • δ i) = ∑ i, u i * Z.submodule_2 ω a (δ i) := by
  simp only [number_field_data_structure_derivations_and_power_series_independence.submodule_2, sum_derivations_apply_derivations_and_power_series_independence, Derivation.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

variable {o : Fin (r + 1)} {ι F : Type} [Field F] [Algebra k F] {T : Type} [Fintype T]
  {w : ι → MvPowerSeries T F} {witt_index_inr_inr_inr_inl : Fin (r + 1) → ι}
  {e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)} {m : Type} [Fintype m]

theorem e_commutes_with_derivation_sum_derivations_and_power_series_independence_2 {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (δ i y) = algebraMap _ _ (∑ t, b i t * MvPowerSeries.pderiv t Y))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e ((∑ i, u i • δ i) y) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * MvPowerSeries.pderiv t Y) := by
  have key : ∀ i, e ((u i • δ i) y) =
      algebraMap _ _ (U i * ∑ t, b i t * MvPowerSeries.pderiv t Y) := by
    intro i
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, hu, hδ i y Y hy, map_mul]
  rw [sum_derivations_apply_derivations_and_power_series_independence, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem e_commutes_with_derivation_sum_derivations_and_power_series_independence_3 {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i a, e (Z.submodule_2 ω a (δ i)) = algebraMap _ _ (∑ t, b i t * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    (a : Fin ω.g) :
    e (Z.submodule_2 ω a (∑ i, u i • δ i)) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t) := by
  have key : ∀ i, e (u i * Z.submodule_2 ω a (δ i)) =
      algebraMap _ _ (U i * ∑ t, b i t * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t) := by
    intro i
    rw [map_mul, hu, hδ, map_mul]
  rw [number_field_data_structure_derivations_and_power_series_independence.linear_in_derivations, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable [DecidableEq T] {ν : Fin Z.n ≃ T}

theorem e_commutes_with_single_derivation_derivations_and_power_series_independence_2
    (h_z_eq_eval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (s : Fin Z.n) {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e (Z.D s y) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * MvPowerSeries.pderiv t Y) := by
  rw [h_z_eq_eval s y Y hy]
  simp [ite_mul]

theorem e_commutes_with_single_derivation_derivations_and_power_series_independence_3
    (group_convolution_form : ∀ a s, e (Z.submodule_2 ω a (Z.D s)) = algebraMap _ _ (pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a (ν s)))
    (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.submodule_2 ω a (Z.D s)) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t) := by
  rw [group_convolution_form a s]
  simp [ite_mul]

end valuation_height_bounds_3.derivations_and_power_series_independence
