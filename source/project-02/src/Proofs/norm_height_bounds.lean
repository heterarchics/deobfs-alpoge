module
public import Proofs.weight_norm_place_bound

@[expose] public section
namespace bounded_height_framework.distance_completeness.implication_single_b
open proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V.extended_scheme_height_properties

private theorem pow_norm_eq_list_norm (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, weight_norm_one hL]
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

theorem bounded_norm_of_height_conditions (hL : main_hypotheses_bundle_main_approximation_theorem) (hB : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) {k : Type} [Field k] [NumberField k]
    {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : affine_open_spanning U t) {g h : V.K} {e : ℕ}
    (hg : ∀ y ∈ U.1, formally_rational_at_point y g) (hgh : ∀ y ∈ U.1, formally_rational_at_point y (g ^ e * h)) (N M : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F), P.pt ∈ U.1 →
      formally_rational_at_point P.pt h → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.gen_element_of_index_schanuel_main_existence g) →
        w.norm (P.gen_element_of_index_schanuel_main_existence h) ≤ w.bound N' := by
  have h_in_adjoin : g ^ e * h ∈ Algebra.adjoin k (Set.range t) := (ht _).1 hgh
  obtain ⟨N₁, hN₁⟩ := hB k V (Fin s) t (g ^ e * h) h_in_adjoin N
  refine ⟨N₁ * M ^ e, fun F _ _ _ P w hP hh applied_result h_vec_mul_zero_2 => ?_⟩
  have hreg : ∀ j, formally_rational_at_point P.pt (t j) := fun j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hle := (hN₁ F P w hreg applied_result).2
  have integer_primitive : formally_rational_at_point P.pt g := hg _ hP
  rw [P.place_evaluation_multiplicative ((stalk_image_subring P.pt).pow_mem integer_primitive e) hh, place_evaluation_power P integer_primitive] at hle
  have hnorm := (hL F).1 w
  have hbound := (hL F).2.1 w
  rw [(hnorm _ _).1, pow_norm_eq_list_norm hL] at hle
  rw [(hbound N₁ (M ^ e)).2.1, bound_pow_mul hL]
  have hM : 0 ≤ w.bound M := zero_le_one.trans (hbound M 1).1
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ w.bound M ^ e * w.norm (P.gen_element_of_index_schanuel_main_existence g) ^ e := by
    rw [← mul_pow]
    exact one_le_pow₀ h_vec_mul_zero_2
  calc w.norm (P.gen_element_of_index_schanuel_main_existence h) ≤ w.bound M ^ e * w.norm (P.gen_element_of_index_schanuel_main_existence g) ^ e * w.norm (P.gen_element_of_index_schanuel_main_existence h) :=
        le_mul_of_one_le_left (hnorm _ 0).2.2.1 house_one_le_one_house_function_and_theta_polynomials
    _ = w.bound M ^ e * (w.norm (P.gen_element_of_index_schanuel_main_existence g) ^ e * w.norm (P.gen_element_of_index_schanuel_main_existence h)) := mul_assoc _ _ _
    _ ≤ w.bound M ^ e * w.bound N₁ := mul_le_mul_of_nonneg_left hle (pow_nonneg hM e)
    _ = w.bound N₁ * w.bound M ^ e := mul_comm _ _

end bounded_height_framework.distance_completeness.implication_single_b
