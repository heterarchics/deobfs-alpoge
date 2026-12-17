module
public import Proofs.teichmuller_witt_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem geometric_series_difference_identity {R : Type*} [CommRing R] (y t : R) (n : ℕ) :
    y * ∑ i ∈ Finset.range n, t ^ (n - 1 - i) * (-(y - t)) ^ i = t ^ n - (-(y - t)) ^ n := by
  have h := geom_sum₂_mul (-(y - t)) t n
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (t ^ (n - 1 - i)) ((-(y - t)) ^ i))]
  linear_combination (-1 : R) * h

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

theorem teichmuller_subtraction_zeroth_coeff (y : WittVector p S) :
    (y - WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0 := by
  change WittVector.constantCoeff (y - WittVector.teichmuller p (y.coeff 0)) = 0
  rw [map_sub]
  change y.coeff 0 - (WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self]

theorem neg_witt_vector_zeroth_coeff {x : WittVector p S} (hx : x.coeff 0 = 0) : (-x).coeff 0 = 0 := by
  change WittVector.constantCoeff (-x) = 0
  rw [map_neg]
  change -(x.coeff 0) = 0
  rw [hx, neg_zero]

theorem verschiebung_surjective_on_zeroth_zero {v : WittVector p S} (boolean_component_weight : v.coeff 0 = 0) :
    ∃ w : WittVector p S, v = WittVector.verschiebung w := by
  refine ⟨WittVector.mk p (fun i => v.coeff (i + 1)), ?_⟩
  ext i
  cases i with
  | zero => rw [boolean_component_weight, WittVector.verschiebung_coeff_zero]
  | succ i => rw [WittVector.verschiebung_coeff_succ]; rfl

theorem power_of_zeroth_zero_witt_is_iterated_verschiebung [CharP S p] {v : WittVector p S} (boolean_component_weight : v.coeff 0 = 0)
    (k : ℕ) : ∃ z : WittVector p S, v ^ k = WittVector.verschiebung^[k] z := by
  obtain ⟨w, rfl⟩ := verschiebung_surjective_on_zeroth_zero boolean_component_weight
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨WittVector.frobenius^[1] z * WittVector.frobenius^[k] w, ?_⟩
    rw [pow_succ, hz, ← WittVector.iterate_verschiebung_mul z w k 1]
    rfl

theorem low_coefficients_of_power_vanish [CharP S p] {v : WittVector p S} (boolean_component_weight : v.coeff 0 = 0)
    {k j : ℕ} (hj : j < k) : (v ^ k).coeff j = 0 := by
  obtain ⟨z, hz⟩ := power_of_zeroth_zero_witt_is_iterated_verschiebung boolean_component_weight k
  rw [hz]
  exact WittVector.iterate_verschiebung_coeff_eq_zero z hj

theorem sub_witt_vector_coeff_agreement (a b : WittVector p S) (n : ℕ) (hb : ∀ i < n, b.coeff i = 0)
    {j : ℕ} (hj : j < n) : (a - b).coeff j = a.coeff j := by
  have hb' : WittVector.truncate n b = 0 := (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate n b).mpr hb)
  have h1 : WittVector.truncate n (a - b) = WittVector.truncate n a := by rw [map_sub, hb', sub_zero]
  have h2 := congrArg (fun z : TruncatedWittVector p n S => z.coeff ⟨j, hj⟩) h1
  simpa only [WittVector.coeff_truncate] using h2

end Witt

theorem teichmuller_power_coefficient_agreement_holds : teichmuller_power_coefficient_agreement := by
  intro p _ S _ _ n y j hj
  have boolean_component_weight : (-(y - WittVector.teichmuller p (y.coeff 0))).coeff 0 = 0 :=
    neg_witt_vector_zeroth_coeff (teichmuller_subtraction_zeroth_coeff y)
  rw [teichmuller_geometric_partial_sum, geometric_series_difference_identity]
  exact sub_witt_vector_coeff_agreement _ _ n (fun i hi => low_coefficients_of_power_vanish boolean_component_weight hi) hj

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
