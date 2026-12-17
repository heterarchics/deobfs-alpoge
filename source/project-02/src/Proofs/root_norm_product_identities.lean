import Proofs.mobius_lift_polynomial_roots

noncomputable section

open NumberField Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
open adelic_structure

namespace mobius_lift_polynomial

theorem norm_cayley_transform_distance_identity {x y : ℂ} (hx : 1 - x ^ 2 ≠ 0) (hy : 1 - y ^ 2 ≠ 0) :
    ‖mobius_transform_mobius_lift_polynomial x - mobius_transform_mobius_lift_polynomial y‖ * (‖1 - x ^ 2‖ * ‖1 - y ^ 2‖) = 2 * (‖x - y‖ * ‖x + y‖) := by
  have h : (mobius_transform_mobius_lift_polynomial x - mobius_transform_mobius_lift_polynomial y) * ((1 - x ^ 2) * (1 - y ^ 2)) = 2 * ((x - y) * (x + y)) := by
    unfold mobius_transform_mobius_lift_polynomial
    field_simp
    ring
  simpa using congrArg norm h

theorem pairwise_norm_product_reindexing {d : ℕ} (w : Fin d → ℂ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖ := by
  simpa using (congrArg norm (resultant_vandermonde_product.vandermonde_product_simplification w)).symm

variable {n : ℕ} {t : ℂ} {z : Fin (n + 1) → ℂ}

theorem root_derivative_norm_identity (hn : 0 < n) (he : Even n) (ht : t ≠ 0)
    (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase i, ‖mobius_transform_mobius_lift_polynomial (z i) - mobius_transform_mobius_lift_polynomial (z j)‖) * ‖1 - z i ^ 2‖ ^ n * (4 * ‖t‖) * ‖z i‖ *
      ‖1 + z i‖ ^ 2 = ‖1 - z i ^ 2‖ * (2 ^ (n + 1) * ‖t‖ ^ 2) * ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := Finset.prod_congr (s₁ := Finset.univ.erase i) rfl fun j _ =>
    norm_cayley_transform_distance_identity (one_minus_root_squared_nonzero ht hz i) (one_minus_root_squared_nonzero ht hz j)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  have h1 := product_one_minus_roots_squared_eq_four_t_norm hz
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h1
  have h2 := derivative_at_root_even_degree hn he ht hz i
  have h3 := derivative_at_root_general hz i
  rw [← h1]
  linear_combination (‖1 - z i ^ 2‖ * ‖z i‖ * ‖1 + z i‖ ^ 2) * h +
    (‖1 - z i ^ 2‖ * 2 ^ n * (‖z i‖ * ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖)) * h2 +
    (‖1 - z i ^ 2‖ * 2 ^ n * (2 * ‖t‖)) * h3

theorem product_root_norm_formula (hn : 0 < n) (he : Even n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) :
    ‖t‖ * 4 ^ (2 * n + 1) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖mobius_transform_mobius_lift_polynomial (z i) - mobius_transform_mobius_lift_polynomial (z j)‖ ^ 2 =
      (2 ^ (n + 1)) ^ (n + 1) * ∏ i, ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => root_derivative_norm_identity hn he ht hz i
  simp only [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    product_of_root_norms_eq_t_norm hn hz, product_one_plus_roots_eq_two_t_norm hz, product_one_minus_roots_squared_eq_four_t_norm hz] at h
  have h0 : 4 * ‖t‖ ^ (2 * n + 3) ≠ 0 := by positivity
  rw [pairwise_norm_product_reindexing fun i => mobius_transform_mobius_lift_polynomial (z i)]
  apply mul_left_cancel₀ h0
  linear_combination h

end mobius_lift_polynomial

end bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
