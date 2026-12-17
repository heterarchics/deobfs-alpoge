import Proofs.weighted_poly_irreducibility_2
import Proofs.frobenius_rename_vanishing

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial
open D (complex_p_adic_instances power_of_weighted_homogeneous)

namespace weighted_homogenization_map
variable {K : Type} [Field K]

def weighted_homogenization_map_2 (K : Type) [Field K] (N : ℕ) : MvPolynomial (Fin 2) K →ₐ[K] complex_p_adic_instances K :=
  MvPolynomial.aeval ![MvPolynomial.X (0, 0), MvPolynomial.X (2, 0) ^ (2 * N)]

theorem homogenize_image_expansion (N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    weighted_homogenization_map_2 K N (f.homogenize n) = ∑ j ∈ f.support, MvPolynomial.C (f.coeff j) * MvPolynomial.X (0, 0) ^ j *
      MvPolynomial.X (2, 0) ^ (2 * N * (n - j)) := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow, homogenize_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [homogenize_C_mul, homogenize_X_pow ((le_natDegree_of_mem_supp j hj).trans hf)]
  simp [weighted_homogenization_map_2, pow_mul, mul_assoc]

theorem hom_equals_weighted_homogenization (a N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    hom a N (2 * N * n) (C f) = weighted_homogenization_map_2 K N (f.homogenize n) := by
  rw [homogenize_image_expansion N hf, hom, sum_C_index (sum_zero_index _), sum_def]
  simp [Nat.mul_sub]

theorem weighted_homogeneous_degree (p a N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    (weighted_homogenization_map_2 K N (f.homogenize n)).IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (2 * N * n) := by
  rw [homogenize_image_expansion N hf]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ((le_natDegree_of_mem_supp j hj).trans hf)
  have h := ((MvPolynomial.isWeightedHomogeneous_C (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (f.coeff j)).mul
    (power_of_weighted_homogeneous (MvPolynomial.isWeightedHomogeneous_X K (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (0, 0)) j)).mul
    (power_of_weighted_homogeneous (MvPolynomial.isWeightedHomogeneous_X K (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (2, 0))
      (2 * N * (j + i - j)))
  convert h using 1
  simp [tag_of, weight_vector_irreducibility_height_bounds_3]
  ring

end weighted_homogenization_map

open weighted_homogenization_map in
theorem power_decomposition_holds : weighted_homogenization_map := by
  intro p K _ a N T δ n Δ hΔ hδ
  rw [hom_equals_weighted_homogenization a N le_rfl]
  refine ⟨weighted_homogeneous_degree p a N le_rfl, ?_⟩
  have hE : Δ ^ T ≠ 0 := pow_ne_zero _ hΔ
  have hle : T * Δ.natDegree ≤ T * δ := Nat.mul_le_mul_left _ hδ
  have hr : ((X : K[X]) ^ (T * δ + n) % Δ ^ T).natDegree ≤ T * δ :=
    (natDegree_le_natDegree (degree_mod_lt _ hE).le).trans (natDegree_pow Δ T ▸ hle)
  have hdm := EuclideanDomain.div_add_mod ((X : K[X]) ^ (T * δ + n)) (Δ ^ T)
  have hq : ((X : K[X]) ^ (T * δ + n) / Δ ^ T).natDegree ≤ T * δ + n - T * Δ.natDegree := by
    rcases eq_or_ne ((X : K[X]) ^ (T * δ + n) / Δ ^ T) 0 with h | h
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · have h1 := natDegree_mul hE h
      rw [eq_sub_of_add_eq hdm, natDegree_pow] at h1
      have h2 := natDegree_sub_le_of_le (natDegree_X_pow_le (R := K) (T * δ + n)) hr
      omega
  refine ⟨_, _, ?_, weighted_homogeneous_degree p a N hq, weighted_homogeneous_degree p a N hr⟩
  have house_pow_le_pow_house : (Δ ^ T).homogenize (T * Δ.natDegree) = Δ.homogenize Δ.natDegree ^ T := by
    simpa using homogenize_finsetProd (s := Finset.range T) (p := fun _ => Δ) (n := fun _ => Δ.natDegree)
      fun _ _ => le_rfl
  have h1 := homogenize_mul _ _ (natDegree_pow Δ T).le hq
  have h2 := homogenize_mul _ (1 : K[X]) hr (n := n) (by simp)
  rw [Nat.add_sub_of_le (hle.trans (Nat.le_add_right _ _)), house_pow_le_pow_house] at h1
  rw [mul_one, homogenize_one] at h2
  have h := congrArg (fun f : K[X] => weighted_homogenization_map_2 K N (f.homogenize (T * δ + n))) hdm
  simp only [homogenize_add, h1, h2, homogenize_X_pow le_rfl, Nat.sub_self, pow_zero, mul_one, map_add, map_mul,
    map_pow] at h
  rw [show weighted_homogenization_map_2 K N (MvPolynomial.X 0) = MvPolynomial.X (0, 0) by simp [weighted_homogenization_map_2],
    show weighted_homogenization_map_2 K N (MvPolynomial.X 1) = MvPolynomial.X (2, 0) ^ (2 * N) by simp [weighted_homogenization_map_2], ← pow_mul] at h
  rw [← h, mul_comm]

end bounded_height_framework.irreducibility_height_bounds
