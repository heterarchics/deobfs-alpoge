import Proofs.integer_relation_bounds
import Proofs.growth_bound_predicates_2
import Proofs.conjecture_ratios_lattice
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions.H
open MvPolynomial Matrix
variable {A κ : Type} [Fintype κ] {Y : Set A} {a : A → ℂ} {b : A → κ → ℂ} {k e Δ Q : ℕ} {B : ℝ}
theorem conjecture_integer_relation_bound_integer_relation_bounds : almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.conjecture_integer_relation_bound_conjecture_hypothesis_coercions := by
  refine fun e => ⟨((e + 1) ^ (e + 1) + 3) * (2 * e + 10 + 2), fun A κ _ Y a b k Δ B iterate_f_bound hB h ⟨I, hI⟩ hi => ?_⟩
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := tower_one_lower_bound h.exists_witness_bounded_search_witness I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, D4_vec_mul_injective, complex_sum_bounded_by, derivation_six_is_zero, G, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have kappa_injective : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have zero_pos_def : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have w_of_EE_identity : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have w_of_WEx_identity : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at w_of_EE_identity w_of_WEx_identity ⊢
  obtain ⟨r1, r2⟩ := rational_num_bound W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) kappa_injective
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (w_of_WEx_identity _ d3) _) (w_of_WEx_identity _ (by omega)) (w_of_WEx_identity _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast w_of_WEx_identity (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  have u : ∀ i ≤ 2 * e + 10, W ^ i ≤ W ^ (2 * e + 10) := fun i => pow_le_pow_right₀ (by linarith)
  have u0 : 2 ≤ W := by linarith
  have u1 := u 1 (by omega)
  have double_submodule_via_product := (pow_le_pow_left₀ (by positivity) (w_of_WEx_identity _ d3) (e + 2)).trans (u _ (by omega))
  have triple_product_of_t_minus_one_is_zero := w_of_WEx_identity n (by omega)
  have u4 : 4 * W ^ (2 * e + 10) ≤ W ^ (2 * e + 10 + 2) := by
    rw [pow_add W (2 * e + 10) 2, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ W ^ 2 by nlinarith) (by positivity)
  rw [pow_one] at u1
  have h_snd_bound : W ^ (2 * e + 10) ≤ W ^ (2 * e + 10 + 2) := by linarith
  exact ⟨d, D4_vec_mul_injective, conjecture_hypothesis_coercions.P.mono complex_sum_bounded_by (r1.trans h_snd_bound), affine_set iterate_f_bound (dim_monotone_in_subspace derivation_six_is_zero (r2.trans h_snd_bound)) h1 h2 g1 D4_vec_mul_injective g2 (fun μ => conjecture_hypothesis_coercions.P.mono (eta2_over_eta3_cubed μ) r1) analytic_zeta_polynomial_dependence_result
    (by linarith) (by linarith)⟩
end almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions.H
