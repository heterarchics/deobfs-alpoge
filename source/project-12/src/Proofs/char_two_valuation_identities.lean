import Proofs.function_approximation_order

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open bounded_height_framework.derivation_valuation_complex

theorem char_two_polynomial_identity_Q4N {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p m e y k l h w b c G i j x n Q N a d : B}
    (hQ : Q = s * (1 + t) + p * r * t + h * t) (hs : s ^ 2 + t + p ^ 2 * s - (e * Q + k * t ^ 2 + l * 1) = y * G)
    (hr : r ^ 2 = Q + n) (h4 : e ^ 2 + m = y ^ 2 * i) (h5 : k ^ 2 + l ^ 2 + h ^ 4 + m * (k + l) = y ^ 2 * j)
    (hx : m * p ^ 2 + e ^ 3 = y ^ 2 * x) (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r)
    (h0 : h = w + c) (hN : N = (t + m * (a + p ^ 2 * d)) * (1 + m * a)) (g1 : y ^ 2 * p = 0) (unit_valuation_of_u3 : y ^ 2 * k = 0)
    (analytic_zeta_polynomial_dependence_result : y ^ 2 * l = 0) (integer_null_vector_existence_result : y ^ 2 * h = 0) (auxiliary_lie_divisor_coefficient_bound : y ^ 2 * y = 0) (main_hypotheses_implication_lie_lattice_entry_bounds : m * y = 0) (secondary_hypotheses_implication : m ^ 2 = 0) (esymm_small_valuation_identity_gaussian_sum_period_domain : m * n = 0)
    (g_ge_ten : n ^ 2 = 0) (ad_level_one_maps_to_level_two : (p ^ 2) ^ 2 * m = 0) :
    Q ^ 4 * N = y ^ 2 * (i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * G ^ 2 * t) +
      t ^ 7 * (1 + p ^ 4 * (s ^ 2 + p ^ 2 * r ^ 2 + h ^ 2) + k ^ 2 * t * N + e ^ 2 * (h ^ 2 + s ^ 2) + m * p ^ 2 * Q +
        m * k + m * a + m + m * p ^ 2 * b) +
      (t ^ 3 + p ^ 4 * t * s ^ 2 + l ^ 2 * N + e ^ 2 * (h ^ 2 * t ^ 3 + t * s ^ 2) + m * l * t ^ 3 +
        t ^ 2 * m * (a + p ^ 2 * d) + m * (1 + p ^ 2 * w) * t ^ 3) := by
  have pm_identity : Q ^ 2 = s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2 := by
    c2 two, (Q + s * (1 + t) + p * r * t + h * t) * hQ
  have four_arg_typed_product : Q ^ 4 = s ^ 4 * (1 + t) ^ 4 + p ^ 4 * Q ^ 2 * t ^ 4 + h ^ 4 * t ^ 4 := by
    c2 two, (Q ^ 2 + s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2) * pm_identity +
      p ^ 4 * t ^ 4 * ((r ^ 2 + Q + n) * hr + g_ge_ten)
  have main_theorem_chain_3_main_implication_chains : s ^ 4 = t ^ 2 + p ^ 4 * s ^ 2 + e ^ 2 * Q ^ 2 + k ^ 2 * t ^ 4 + l ^ 2 + y ^ 2 * G ^ 2 := by
    c2 two, (s ^ 2 + t + p ^ 2 * s + e * Q + k * t ^ 2 + l + y * G) * hs
  have hA : e ^ 2 * s ^ 2 = e ^ 2 * t + m * p ^ 2 * s + m * p ^ 2 * Q + y ^ 2 * x * s * (1 + t) + m * (k * t ^ 2 + l) := by
    c2 two, e ^ 2 * hs + (p ^ 2 * s + k * t ^ 2 + l + y * G) * h4 + i * (p * s * g1 + t ^ 2 * unit_valuation_of_u3 + analytic_zeta_polynomial_dependence_result + G * auxiliary_lie_divisor_coefficient_bound) +
      G * main_hypotheses_implication_lie_lattice_entry_bounds + Q * hx + y ^ 2 * x * hQ + x * t * (r * g1 + integer_null_vector_existence_result)
  have hB : e ^ 2 * Q ^ 2 = e ^ 2 * s ^ 2 * (1 + t) ^ 2 + m * p ^ 2 * Q * t ^ 2 + e ^ 2 * h ^ 2 * t ^ 2 := by
    c2 two, e ^ 2 * pm_identity + p ^ 2 * r ^ 2 * t ^ 2 * h4 + i * p * r ^ 2 * t ^ 2 * g1 + m * p ^ 2 * t ^ 2 * hr +
      p ^ 2 * t ^ 2 * esymm_small_valuation_identity_gaussian_sum_period_domain
  have hC : m * Q ^ 4 = m * (t ^ 2 * (1 + t) ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) := by
    c2 two, m * four_arg_typed_product + m * (1 + t) ^ 4 * main_theorem_chain_3_main_implication_chains + (Q ^ 2 * t ^ 4 + s ^ 2 * (1 + t) ^ 4) * ad_level_one_maps_to_level_two + m * Q ^ 2 * (1 + t) ^ 4 * h4 +
      m * t ^ 4 * h5 + (Q ^ 2 * (1 + t) ^ 4 + (k + l) * t ^ 4) * secondary_hypotheses_implication +
      y * (i * Q ^ 2 * (1 + t) ^ 4 + j * t ^ 4 + G ^ 2 * (1 + t) ^ 4) * main_hypotheses_implication_lie_lattice_entry_bounds
  have height_bound_implications : N = t + m * (a * (1 + t) + p ^ 2 * d) := by c2 two, hN + a * (a + p ^ 2 * d) * secondary_hypotheses_implication
  c2 two, (Q ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) * height_bound_implications + (a * (1 + t) + p ^ 2 * d) * hC + t * four_arg_typed_product + t * (1 + t) ^ 4 * main_theorem_chain_3_main_implication_chains +
    p ^ 4 * t ^ 5 * pm_identity + t * (1 + t) ^ 4 * hB + t ^ 3 * (1 + t) ^ 2 * hA + t ^ 5 * h5 + t ^ 4 * (1 + t) ^ 2 * h4 +
    m * (t ^ 3 + t ^ 6) * ha + m * p ^ 2 * t ^ 6 * (hd + h0) + m * p ^ 2 * t ^ 5 * hQ

namespace valuation_structure_valuation_derivation_core
variable {κ : Type} [Field κ] {G : valuation_structure_valuation_derivation_core κ} {t s : κ} (ht : t ∉ G.C) (e_image_finset : s ^ 2 = t)
include ht e_image_finset
theorem G_C_H_product_vanishing {c x : κ} {k : ℕ} (hc : c ∈ G.C) (hx : G.H t k x) (e : c = s * x) : c = 0 ∧ x = 0 := by
  obtain ⟨h1, h2⟩ := zero' ht (pow_mem hc 2) (hx.pow 2) (by rw [e, mul_pow, e_image_finset])
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
theorem G_C_linear_independence {a b c : κ} (ha : a ∈ G.C) (hb : b ∈ G.C) (hc : c ∈ G.C)
    (e : a * (t * (1 + t) ^ 2) + b * t ^ 4 + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2⟩ := zero' (k := 3) (x := a * (1 + t) ^ 2 + b * t ^ 3) ht hc (by hh) (by c2 G.two, e)
  obtain ⟨h3, h4⟩ := zero' (k := 2) (x := a * t + b * t ^ 2) ht ha (by hh) (by c2 G.two, h2)
  rw [h3, zero_mul, zero_add] at h4
  exact ⟨h3, (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 (t_ne_zero_lemma ht)), h1⟩
theorem finset_inr_embedding {i j x g y y' u u' : κ} (hi : i ∈ G.C) (hj : j ∈ G.C) (hx : x ∈ G.C) (hs : G.H t 1 s) (hg : G.H t 2 g)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (e1 : i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * g ^ 2 * t = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') :
    ∃ c ∈ G.C, x = 0 ∧ g ^ 2 = i * (t * (1 + t) ^ 2) + c * t ^ 4 + (c + j) ∧ u = (i + c * t) ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, ratio_bilinear_derivation_difference⟩ := height_2_decomposition ht hg hu hu' e2
  rw [ratio_bilinear_derivation_difference] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * (1 + t) ^ 2 + j * t + a + t * b + t ^ 4 * a + t ^ 3 * y := ⟨_, rfl⟩
  have degree_shifted_map : G.H t 6 z := by rw [hz]; hh
  have h1 := (Top_H_cancel (G := G) (t := t) (k := 7) (j := 0) (x := x * s * (1 + t) ^ 3 + t * z) (y := y' + t * b) (Top_t_pow_t 3)
    (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz)).toC
  have h2 := (G_C_H_product_vanishing (k := 7) (x := x * (1 + t) ^ 3 + s * z) ht e_image_finset h1 (by hh) (by linear_combination -z * e_image_finset)).2
  obtain ⟨rfl, -⟩ := G_C_H_product_vanishing (k := 6) (x := z + x * s * (1 + t + t ^ 2)) ht e_image_finset hx (by hh)
    (by c2 two, h2 + x * (1 + t + t ^ 2) * e_image_finset)
  obtain ⟨c, hc, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication⟩ := linear_2 ht ha hb hi hj hi (height_2_forces_zero (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨c, hc, rfl, by rw [ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication]; c2 two, two, by rw [bounded_rational_projection_from_linear_map]⟩
omit ht e_image_finset in
theorem valuation_t_squared_equals_one (d : G.D) (h : G.v d (1 + t) < 1) : G.v d (t ^ 2) = 1 := by
  rw [map_pow, show t = 1 + (1 + t) by c2 G.two, G.two, Valuation.map_one_add_of_lt _ h, one_pow]
end valuation_structure_valuation_derivation_core

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "T" => twentieth_root_of_J K t
theorem minimal_element_ring_homomorphism_existence (c : unit_ball_subring_valuation_derivation_core K t) : ∃ (B : Type) (_ : CommRing B) (φ : unit_ball_subring_valuation_derivation_core K t →+* B), φ c = 0 ∧ ∀ g, φ g = 0 → cross_pair_norm g ≤ cross_pair_norm c :=
  ⟨unit_ball_subring_valuation_derivation_core K t ⧸ Ideal.span {c}, inferInstance, Ideal.Quotient.mk _,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c), fun g h => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      exact valuation_mul_le_left _ _⟩
theorem square_order_strict_monotone {f g : unit_ball_subring_valuation_derivation_core K t} (h : cross_pair_norm (f ^ 2) < cross_pair_norm (g ^ 2)) : cross_pair_norm f < cross_pair_norm g := by
  rw [norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core] at h; exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg_valuation_derivation_core _) h
theorem norm_le_of_pow_norm_le {f g : unit_ball_subring_valuation_derivation_core K t} {n : ℕ} (hn : n ≠ 0) (h : cross_pair_norm (f ^ n) ≤ cross_pair_norm (g ^ n)) : cross_pair_norm f ≤ cross_pair_norm g := by
  rw [norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core] at h; exact le_of_pow_le_pow_left₀ hn (norm_nonneg_valuation_derivation_core _) h
theorem norm_mul_lt_sq_of_lt_le {f g c : unit_ball_subring_valuation_derivation_core K t} (a : cross_pair_norm f < cross_pair_norm c) (b : cross_pair_norm g ≤ cross_pair_norm c) : cross_pair_norm (f * g) < cross_pair_norm (c ^ 2) := by
  rw [norm_pow_valuation_derivation_core, pow_two]
  exact (valuation_mul_nonneg f g).trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a b (norm_nonneg_valuation_derivation_core _) ((norm_nonneg_valuation_derivation_core _).trans_lt a))
theorem element_in_image_of_embedding.up {c f g : unit_ball_subring_valuation_derivation_core K t} (h : element_in_image_of_embedding c) (h0 : c ≠ 0) (a : cross_pair_norm f < cross_pair_norm g) : cross_pair_norm (c * f) < cross_pair_norm (c * g) := by
  rw [h.valuation_mul_nonneg, h.valuation_mul_nonneg]; exact mul_lt_mul_of_pos_left a (norm_pos_of_ne_zero_valuation_derivation_core h0)
theorem descent_data_structure_valuation_derivation_core_2.exists_solution_quadratic_eq [IsAlgClosed K] (C : descent_data_structure_valuation_derivation_core_2 K t) {φ : unit_ball_subring_valuation_derivation_core K t} (h : element_in_image_of_embedding φ) : ∃ b, element_in_image_of_embedding b ∧ b ^ 2 = 1 + φ * b := by
  obtain ⟨y, cayley_transform_cayley_transform_exponential, hy, h1⟩ : ∃ y, element_in_image_of_embedding y ∧ y ^ 2 = φ ^ 2 + 4 ∧ cross_pair_norm (φ + y) ≤ cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K t) := by
    obtain ⟨y, cayley_transform_cayley_transform_exponential, hy⟩ := (show element_in_image_of_embedding (φ ^ 2 + 4) by cn).H_sq_root two_pos
    by_contra b
    have g23_has_valuation_one : cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K t) < cross_pair_norm (φ + y) := lt_of_not_ge fun z => b ⟨y, cayley_transform_cayley_transform_exponential, hy, z⟩
    have product_le_exponential : cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K t) < cross_pair_norm (φ + -y) := lt_of_not_ge fun z => b ⟨-y, cayley_transform_cayley_transform_exponential.val_le_neg, by rw [neg_sq, hy], z⟩
    have := mul_lt_mul'' g23_has_valuation_one product_le_exponential (norm_nonneg_valuation_derivation_core _) (norm_nonneg_valuation_derivation_core _)
    rw [← (element_in_image_of_embedding.unit_of_nat 2).valuation_mul_nonneg, ← (h.add cayley_transform_cayley_transform_exponential).valuation_mul_nonneg, ← norm_neg_eq_norm_valuation_derivation_core,
      show (φ + y) * (φ + -y) = -(2 * 2) by linear_combination -hy] at this
    exact this.false
  obtain ⟨b, hb, tuple_x, -⟩ := (element_in_image_of_embedding.unit_of_nat 2).factor_unit_valuation_le h1
  exact ⟨b, tuple_x (h.add cayley_transform_cayley_transform_exponential), mul_left_cancel₀ (pow_ne_zero 2 C.two_nonzero) (by
    linear_combination hy - (y - φ + 2 * b) * hb)⟩

end bounded_height_framework.valuation_derivation_core
