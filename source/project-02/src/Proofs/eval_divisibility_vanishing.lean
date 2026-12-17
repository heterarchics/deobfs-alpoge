module
public import Proofs.polynomial_degree_bounds

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {σ : hyperbolic_graph_data} {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : σ.Γ → R[X][Y]}
  {N : σ.poly_degree_bound_structure → R[X][Y]} {c : σ.Γ} {X₀ Y₀ u v : S}

namespace hyperbolic_graph_data

private theorem eval_divisibility_vanishing {A B : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B) :
    aevalAeval X₀ Y₀ B = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul, h0, zero_mul]

private theorem eval_congruence_mod_divisor {A B B' : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B - B') :
    aevalAeval X₀ Y₀ B = aevalAeval X₀ Y₀ B' :=
  sub_eq_zero.mp (by rw [← map_sub]; exact eval_divisibility_vanishing h0 h)

theorem eval_sigma_transform (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (frame_derivative_formula : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2))) {d : ℕ} {q : R[X][Y]}
    (hq : poly_degree_le d q) :
    aevalAeval X₀ Y₀ (σ.transition_poly N c d q) = aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ d * aevalAeval u v q := by
  rw [transition_poly, aeval_triple_commutes_alg_hom, ← hu, ← frame_derivative_formula, hq.aeval_triple_scaled]

theorem main_existence_kappa (h0 : aevalAeval X₀ Y₀ (G σ.base_point_of_sigma) = 0)
    (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (frame_derivative_formula : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)))) (hp : IsUnit (aevalAeval X₀ Y₀ (σ.aux_poly G N c))) :
    ∃ κ : S, κ * (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.degree_param_map_ring_hom_group + 2) *
          aevalAeval X₀ Y₀ (σ.aux_poly G N c) ^ σ.degree_param_map_ring_hom_group) =
        aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.degree_param_map_ring_hom_group ^ 2 * (aevalAeval X₀ Y₀ (σ.cover_poly G N c) *
          aevalAeval X₀ Y₀ (derivative (G σ.base_point_of_sigma)) ^ (σ.degree_param_map_ring_hom_group - 1)) ∧
      ∀ (k : ℕ) (q q' : R[X][Y]), poly_degree_le (k * σ.degree_param_map_ring_hom_group ^ 2) q' → σ.auxiliary_structure_neighborhood_homogeneous_units G N c k q q' →
        aevalAeval X₀ Y₀ q = aevalAeval u v q' * κ ^ k := by
  have hD : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.degree_param_map_ring_hom_group + 2) *
      aevalAeval X₀ Y₀ (σ.aux_poly G N c) ^ σ.degree_param_map_ring_hom_group) := (hd.pow _).mul (hp.pow _)
  refine ⟨aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.degree_param_map_ring_hom_group ^ 2 * (aevalAeval X₀ Y₀ (σ.cover_poly G N c) *
      aevalAeval X₀ Y₀ (derivative (G σ.base_point_of_sigma)) ^ (σ.degree_param_map_ring_hom_group - 1)) * Ring.inverse
      (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.degree_param_map_ring_hom_group + 2) * aevalAeval X₀ Y₀ (σ.aux_poly G N c) ^ σ.degree_param_map_ring_hom_group),
    by rw [mul_assoc, Ring.inverse_mul_cancel _ hD, mul_one], fun k q q' hq' hT => ?_⟩
  have h := eval_congruence_mod_divisor h0 hT
  simp only [map_mul, map_pow] at h
  rw [eval_sigma_transform hu frame_derivative_formula hq'] at h
  refine (hD.pow k).mul_right_cancel ?_
  rw [h, mul_assoc (aevalAeval u v q'), ← mul_pow, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ hD,
    mul_one]
  ring

theorem Core.core_main_result_map_ring_hom_group {x : σ.constraint_type_map_ring_hom_group → R} (h : Core x) (h0 : aevalAeval X₀ Y₀ (eqn_poly_base x) = 0)
    (hu : u * aevalAeval X₀ Y₀ (num_poly_base x (σ.s c 0)) = aevalAeval X₀ Y₀ (num_poly_base x (σ.s c 1)))
    (frame_derivative_formula : v * aevalAeval X₀ Y₀ (num_poly_base x (σ.s c 0)) = aevalAeval X₀ Y₀ (num_poly_base x (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (num_poly_base x (σ.s c 0))))
    (hp : IsUnit (aevalAeval X₀ Y₀ (σ.aux_poly (eqn_poly x) (num_poly_base x) c))) :
    aevalAeval u v (eqn_poly x c) = 0 ∧ IsUnit (aevalAeval u v (derivative (eqn_poly x c))) ∧
      aevalAeval u v (index_zero_index_type_constructors_3 x c (σ.s c 0)) * aevalAeval u v (unit_poly_map_ring_hom_group x c) =
        aevalAeval u v (derivative (eqn_poly x c)) ^ (4 * σ.degree_param_map_ring_hom_group + 1) ∧
      ∃ κ : S, IsUnit κ ∧ ∀ s, aevalAeval X₀ Y₀ (num_poly_base x s) = aevalAeval u v (index_zero_index_type_constructors_3 x c s) * κ ^ σ.wt s := by
  have hq := (poly_c_degree_le x c).bounded_complexity_derivative
  have heq : aevalAeval u v (eqn_poly x c) = 0 := by
    have h1 := eval_divisibility_vanishing h0 (h.eqn c)
    rw [eval_sigma_transform hu frame_derivative_formula (poly_c_degree_le x c)] at h1
    exact (hd.pow _).mul_left_cancel (h1.trans (mul_zero _).symm)
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [aux_poly, eval_sigma_transform hu frame_derivative_formula hq] at hp
    exact isUnit_of_mul_isUnit_right hp
  · have h1 := eval_congruence_mod_divisor (X₀ := u) (Y₀ := v) heq (h.unit c)
    simpa only [map_mul, map_pow] using h1
  · obtain ⟨κ, -, hκ⟩ := main_existence_kappa (G := eqn_poly x) (N := num_poly_base x) h0 hu frame_derivative_formula hd hp
    have ht := fun s => hκ (σ.wt s) (num_poly_base x s) (index_zero_index_type_constructors_3 x c s) (poly_cs_degree_le x c s) (h.transition c s)
    refine ⟨κ, ?_, ht⟩
    have h1 := ht (σ.s c 0)
    rw [h1, σ.weight_eq_four c 0] at hd
    exact (isUnit_pow_iff (by norm_num)).mp (isUnit_of_mul_isUnit_right hd)

end hyperbolic_graph_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
