module

public import Proofs.tensor_table_approximation
public import Proofs.weierstrass_approximation_bounds
public import Proofs.weierstrass_curve_embedding
public import Proofs.entropy_decomposition_determinant_2
import Proofs.tensor_contraction_bounds_2
import Proofs.coloring_component_decomposition
import Proofs.local_factor_product_swap

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

def noncontracting_embedding (u J : ℕ) (D : (augmented_label → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (augmented_label → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    approximation_data_structure_inner_product_convergence (R j) (edge_indicator four_element_lookup fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem subset_sum_approximation (h : ¬ no_small_accuracy_approximation_entropy_decomposition_determinant) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (augmented_label → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧
      (J : ℝ) ≤ 2 ^ (δ * u) ∧
      noncontracting_embedding u J (L 0) ∧ matrix_split_data L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  filter_upwards [not_frequently.1 fun H => h (no_half_accuracy_approximation.implies_base_property ⟨δ, C₀ + 5, hδ.1, H⟩),
    eventually_ge_atTop 2] with u hu hu2
  push_neg at hu
  obtain ⟨J, left_kernel_of_one_minus_eps, hR⟩ := hu
  have h_support_ne_univ : (J : ℝ) ≤ 2 ^ u := left_kernel_of_one_minus_eps.trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2)
  obtain ⟨L, t, l_pos, hS⟩ := existence_of_approximating_decomposition hu2 h_support_ne_univ hR
  rcases Nat.eq_zero_or_pos J with rfl | j_squared_eq_neg_one
  · exact ⟨L, 1, one_pos,
      by exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg),
      ⟨fun _ => 0, by simpa using l_pos, fun _ => ⟨0, u.zero_le, factorizable_with_finite_types.integrable_zero_2.lift_zmod_equidistribution_approximation⟩⟩, hS⟩
  · exact ⟨L, J, j_squared_eq_neg_one, left_kernel_of_one_minus_eps, ⟨_, l_pos, fun j => ⟨(t j).p, (t j).hp,
      (approximation_data_structure_inner_product_convergence.smul _ _).trans (tensor_contraction_rational_surjectivity (t j)).lift_zmod_equidistribution_approximation⟩⟩, hS⟩

private theorem scaled_function_integer_factorizable_divisibility {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (augmented_label → Q) → ℚ) :
    integer_factorizable ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using integer_factorizable.scalar_mul_relation (c : ℤ) ((a : ℚ) • T)

theorem existence_of_decomposition_bound {u J : ℕ} (left_kernel_of_one_minus_eps : 0 < J) (L : Fin 3 → (augmented_label → Fin (2 ^ u)) → ℚ)
    (hL : noncontracting_embedding u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (augmented_label → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        tensor_product_bound_product L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
          bounded_approximation_entropy_decomposition_determinant (H ^ k) (R P) (edge_indicator four_element_lookup fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤
            (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R₀, hR₀, hp⟩ := hL
  choose p hpu h_prop_4 using hp
  choose H a ha0 hom_component_ne_zero h_mem_zero_locus using fun j => (h_prop_4 j).relation_existence_entropy_decomposition_determinant
  choose b corollary_Q hb using fun c => exists_positive_scalar_integral (L c)
  obtain ⟨q, hqa, hqb, zero_character_bounded_denominator⟩ : ∃ q : ℕ, (∀ j, a j ∣ q) ∧ (∀ c, b c ∣ q) ∧ 0 < q :=
    ⟨_, fun j => (dvd_prod_of_mem a (mem_univ j)).mul_right _,
      fun c => (dvd_prod_of_mem b (mem_univ c)).mul_left _,
      Nat.mul_pos (prod_pos fun j _ => ha0 j) (prod_pos fun c _ => corollary_Q c)⟩
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(index_var L R₀ c o z : ℝ)|
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, le_add_of_le_of_nonneg (by exact_mod_cast zero_character_bounded_denominator) hB0, fun k τ hτ =>
    ⟨fun P => ∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = (P : ℕ) then multilinear_component_sum L R₀ τ ν else 0,
    fun P i => ((J + 1) ^ k) ^ ![1, 1, 1, 0] i * 2 ^ (![min (P : ℕ) (u * τ 0),
      min (P : ℕ) (u * τ 0), u * τ 0 - P, u * τ 0 - P] i + u * (k - τ 0) * ![1, 1, 2, 0] i),
    ?_, fun P => ⟨fun i => by positivity,
      ⟨q ^ k, pow_pos zero_character_bounded_denominator k, by push_cast; gcongr; linarith, ?_⟩, ?_, sum_log_weighted_monotone left_kernel_of_one_minus_eps hτ P⟩⟩⟩
  · rw [component_sum_decomposition_weierstrass_curve_lattice_embedding hR₀ τ, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_eq_single ⟨∑ i, (ν i).elim 0 p, (sum_le_card_nsmul _ _ u
      fun i _ => by cases ν i <;> simp [hpu]).trans_lt (by simp [mul_comm])⟩ fun P hP =>
      ite_eq_right_iff.2 fun h => (hP (Fin.ext h.symm)).elim]
    simp
  · push_cast
    simpa only [component_scaling, smul_sum, smul_ite, smul_zero] using weighted_sum_bound_with_exponential_factors (k := k)
      (L := (q : ℚ) • L) (R := (q : ℚ) • R₀) (Fintype.card_fin _)
      (fun c => (scaled_function_integer_factorizable_divisibility (hqb c) (L c)).filtration_element_integral (hb c)) hpu
      (fun j => (scaled_function_integer_factorizable_divisibility (hqa j) (R₀ j)).trans (h_mem_zero_locus j)) τ P
  · refine (sum_le_sum fun z _ => ?_).trans (sum_comm.trans_le ((component_norm_bound τ).trans
      (pow_le_pow_left₀ hB0 (by linarith) k)))
    simp only [Finset.sum_apply, Rat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => by split_ifs <;> simp)

theorem push_forward_bound {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ]
    [DecidableEq Λ] (R : dense_embedding_data g → (augmented_label → Q) → ℚ) (sz : dense_embedding_data g → Fin 4 → ℕ) (log_height_upper_bound_height_bounds_and_monotonicity : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, bounded_approximation_entropy_decomposition_determinant H (R s) (edge_indicator four_element_lookup fun i => Fin (sz s i))) (π : joint_entropy_with_auxiliary g → Λ)
    (hm : weighted_family g → Λ) :
    bounded_approximation_entropy_decomposition_determinant (H ^ g ^ 2) (push hm (tensor_product_sum R))
      (edge_indicator (E := dense_embedding_data g × Fin 4 ⊕ weighted_family g)
        (Sum.elim (fun w b => π (expand_pair_to_triple w.1 (four_element_lookup w.2 b))) fun e b => cond b (hm e) (π (contract_triple_to_pair e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q zero_character_bounded_denominator h_remainder_bound hq using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => zero_character_bounded_denominator s, ?_, ?_⟩ <;> push_cast
  · exact (prod_le_prod₀ (fun s _ => by positivity) fun s _ => h_remainder_bound s).trans_eq (by simp)
  · have hz := push_preserves four_element_lookup (fun s => (q s : ℚ) • R s) sz log_height_upper_bound_height_bounds_and_monotonicity hq π hm
    simp only [v_function_scalar_multiplication] at hz
    exact hz

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
