import Proofs.radical_mahler_measure
import Proofs.pairwise_root_product_bound
import Proofs.shifted_polynomial_homogenization
import Proofs.galois_roots_discriminant_height
import Proofs.vandermonde_divisibility
import Proofs.root_separation_bound
import Proofs.nonarchimedean_absval_divisibility
import Proofs.main_result_2
import Proofs.polynomial_root_approximation
import Proofs.roots_degree_combined
import Proofs.discriminant_height_conj
import Proofs.homogenization_discriminant
import Proofs.nonarchimedean_valuation_bounds_3
import Proofs.split_poly_discriminant
import Proofs.finite_place_valuation_lemma
import Proofs.place_multiplicity_product_formula
import Proofs.different_ideal_norm_bound
import Proofs.valuation_integral_element_2
import Proofs.unramified_valuation_criterion
import Proofs.dixon_vojta_bound
import Proofs.bivariate_poly_bounds
import Proofs.discriminant_ramified_bound
import Proofs.root_separation_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module Polynomial bounded_height_framework.V.algebraic_independence_bounding
open adelic_structure

namespace main_theorem_15

theorem lower_bound_dim_plus_one (d : ℕ) : (d : ℝ) + 1 ≤ box_set d := by
  unfold box_set
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ d ≤ 2 ^ (d + 2) ^ 3 := Nat.pow_le_pow_right (by norm_num)
    ((Nat.le_add_right d 2).trans (Nat.le_self_pow (by norm_num) _))
  exact_mod_cast h1.trans h2

theorem upper_bound_exponential (d : ℕ) : discr_bound_constant d ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
  unfold discr_bound_constant
  have h : ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) ≤ ∏ _i : Fin d, (2 : ℝ) ^ d := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) (by simp only [Fin.card_Ioi]; omega)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
  calc (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (d * d)) ^ 2 := by
        gcongr
    _ = (2 : ℝ) ^ (2 * d ^ 2) := by rw [← pow_mul]; congr 1; ring

theorem product_lower_bound_discriminant_bound_constants (d : ℕ) :
    discr_bound_constant d * ((d : ℝ) + 1) ^ (2 * d - 2) ≤ box_set d := by
  have hK := upper_bound_exponential d
  have h1 : (d : ℝ) + 1 ≤ 2 ^ d := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    exact_mod_cast this
  have hle : d * (2 * d - 2) ≤ 2 * d ^ 2 :=
    (Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans (le_of_eq (by ring))
  have h2 : ((d : ℝ) + 1) ^ (2 * d - 2) ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
    calc ((d : ℝ) + 1) ^ (2 * d - 2) ≤ ((2 : ℝ) ^ d) ^ (2 * d - 2) := by gcongr
      _ = (2 : ℝ) ^ (d * (2 * d - 2)) := by rw [pow_mul]
      _ ≤ (2 : ℝ) ^ (2 * d ^ 2) := pow_le_pow_right₀ (by norm_num) hle
  have h4 : 4 * d ^ 2 ≤ (d + 2) ^ 3 := by nlinarith [Nat.zero_le d, Nat.zero_le (d * d * d)]
  unfold box_set
  calc discr_bound_constant d * ((d : ℝ) + 1) ^ (2 * d - 2)
      ≤ (2 : ℝ) ^ (2 * d ^ 2) * (2 : ℝ) ^ (2 * d ^ 2) :=
        mul_le_mul hK h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (4 * d ^ 2) := by rw [← pow_add]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (d + 2) ^ 3 := pow_le_pow_right₀ (by norm_num) h4

end main_theorem_15

theorem main_theorem_15 : auxiliary_prop_6 := by
  intro d f hf hd
  have hs1 := polynomial_size_at_least_one f hf
  have hs0 : 0 ≤ size f := by linarith
  have hmm := mahler_measure_le_degree_times_size f d hd
  have unitary_inverse_product : (f.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ box_set d * size f :=
    hmm.trans (mul_le_mul_of_nonneg_right (main_theorem_15.lower_bound_dim_plus_one d) hs0)
  refine ⟨?_, fun z hz => (root_norm_le_mahler_measure_discriminant_height_main f hf z hz).trans unitary_inverse_product,
    fun α hα => ?_, fun x y => ?_⟩
  · obtain ⟨α, hα⟩ := exists_roots_in_complex f
    have key := discr_le_root_norm_bound resultant_vandermonde_product f hf α hα
    rw [← mahler_measure_root_product_formula f α hα, hd] at key
    have hm0 : 0 ≤ (f.map (algebraMap ℤ ℂ)).mahlerMeasure := mahlerMeasure_nonneg _
    have hK : 0 ≤ discr_bound_constant d := by unfold discr_bound_constant; positivity
    have hp : (0 : ℝ) ≤ size f ^ (2 * d - 2) := by positivity
    calc |(f.discr : ℝ)| ≤ discr_bound_constant d *
          (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (2 * d - 2) := key
      _ ≤ discr_bound_constant d * (((d : ℝ) + 1) * size f) ^ (2 * d - 2) := by gcongr
      _ = discr_bound_constant d * ((d : ℝ) + 1) ^ (2 * d - 2) * size f ^ (2 * d - 2) := by
          rw [mul_pow]; ring
      _ ≤ box_set d * size f ^ (2 * d - 2) :=
          mul_le_mul_of_nonneg_right (main_theorem_15.product_lower_bound_discriminant_bound_constants d) hp
  · rw [← mahler_measure_root_product_formula f α hα]
    exact unitary_inverse_product
  · refine (homogenize_eval_bound f d x y).trans ?_
    have hm : 0 ≤ max |(x : ℝ)| |(y : ℝ)| ^ d := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (main_theorem_15.lower_bound_dim_plus_one d) hs0) hm

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
