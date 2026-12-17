module

public import Proofs.tensor_table_approximation_bounds
public import Proofs.bidegree_sum_approximation
public import Proofs.weierstrass_metric_embedding
public import Proofs.subrelation_dominates
import Proofs.tensor_contraction_bounds_2
import Proofs.color_sum_decomposition
import Proofs.v_function_decomposition

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

def noncontracting_embedding (u J : ℕ) (D : (augmented_label → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (augmented_label → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    approximation_data_structure_inner_product_convergence (R j) (edge_indicator four_element_lookup fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem existence_bounded_coupling (h : ¬ no_small_accuracy_approximation_entropy_decomposition_determinant) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (augmented_label → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧ (J : ℝ) ≤ 2 ^ (δ * u) ∧
      noncontracting_embedding u J (L 0) ∧ matrix_split_data L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  have aeval_height_bound_height_valuation_bounds : ∀ᶠ u : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * u) ∧ approximable_by_tables u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u)) := by
    by_contra hc
    refine h (no_half_accuracy_approximation.half_accuracy_implies_no_small_accuracy ⟨δ, C₀ + 5, hδ.1, (not_eventually.1 hc).mono fun u hu J left_kernel_of_one_minus_eps hI => ?_⟩)
    exact hu ⟨J, left_kernel_of_one_minus_eps, hI⟩
  filter_upwards [aeval_height_bound_height_valuation_bounds, eventually_ge_atTop 2]
  rintro u ⟨J, left_kernel_of_one_minus_eps, hI⟩ hu
  have hJ' : (J : ℝ) ≤ 2 ^ u := by
    rw [← Real.rpow_natCast]
    exact left_kernel_of_one_minus_eps.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2))
  obtain ⟨L, t, hL, hsplit⟩ := exists_approximation_decomposition_weierstrass_curve_lattice_embedding hu hJ' hI
  rcases J.eq_zero_or_pos with rfl | j_squared_eq_neg_one
  ·
    refine ⟨L, 1, one_pos, ?_, ⟨fun _ => 0, by simpa using hL, fun _ => ⟨0, u.zero_le, factorizable_with_finite_types.zero_2.project_2⟩⟩, hsplit⟩
    exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg)
  · exact ⟨L, J, j_squared_eq_neg_one, left_kernel_of_one_minus_eps, ⟨_, hL, fun j => ⟨_, (t j).hp, (approximation_data_structure_inner_product_convergence.smul _ _).trans (tensor_contraction_rational_bounded (t j)).project_2⟩⟩, hsplit⟩

private theorem scalar_multiple_integer_representable {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (augmented_label → Q) → ℚ) :
    integer_representable ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using integer_representable.integer_smul_approximation c ((a : ℚ) • T)

theorem bounded_decomposition_existence {u J : ℕ} (left_kernel_of_one_minus_eps : 0 < J) (L : Fin 3 → (augmented_label → Fin (2 ^ u)) → ℚ) (hL : noncontracting_embedding u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (augmented_label → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        conv_finset_prod_bound L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ bounded_approximation_entropy_decomposition_determinant (H ^ k) (R P) (edge_indicator four_element_lookup fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R, hR, hres⟩ := hL
  choose p hp hres using hres
  choose a ha hres using fun j => (hres j).approx_has_bounded_height.choose_spec.imp fun _ h => And.intro h.1 h.2.2
  choose b hb hint using fun c => exists_positive_scalar_integral (L c)
  set q := (∏ j, a j) * ∏ c, b c with hq
  have zero_character_bounded_denominator : 0 < q := Nat.mul_pos (prod_pos fun j _ => ha j) (prod_pos fun c _ => hb c)
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := Nat.one_le_cast.2 zero_character_bounded_denominator
  have hL' : ∀ c, Integral (((q : ℚ) • L) c) := fun c =>
    (scalar_multiple_integer_representable ((dvd_prod_of_mem b (mem_univ c)).mul_left _) _).to_function_integral (hint c)
  have hR' : ∀ j, factorizable_with_finite_types four_element_lookup (((q : ℚ) • R) j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e := fun j =>
    (scalar_multiple_integer_representable ((dvd_prod_of_mem a (mem_univ j)).mul_right _) _).trans (hres j)
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(color_indicator L R c o z : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, by linarith, fun k τ hτ => ⟨fun P => ∑ ν, if ∑ i, (ν i).elim 0 p = P.1 then multinomial_color_sum L R τ ν else 0,
    fun P e => _, ?_, fun P => ⟨fun _ => ?_, ⟨q ^ k, pow_pos zero_character_bounded_denominator k, ?_, ?_⟩, ?_, sum_log_weighted_monotone left_kernel_of_one_minus_eps hτ P⟩⟩⟩
  · rw [multilinear_expansion_sum_decomposition hR, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    have : ∑ i, (ν i).elim 0 p ≤ u * k := by
      refine (sum_le_card_nsmul _ _ u fun i _ => ?_).trans_eq (by simp [mul_comm])
      cases ν i <;> simp [hp]
    rw [Fintype.sum_eq_single (⟨_, Nat.lt_succ_of_le this⟩ : Fin (u * k + 1)), ite_eq_left rfl]
    exact fun P hP => ite_eq_right fun h => hP (Fin.ext h.symm)
  · positivity
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  · simpa [scalar_homogeneity_weierstrass_curve_lattice_embedding, smul_sum] using sum_by_degree_divisibility (k := k) (Fintype.card_fin _) hL' hp hR' τ P
  · refine le_trans ?_ ((sum_abs_bound_weierstrass_curve_lattice_embedding τ).trans (pow_le_pow_left₀ hB0 (by linarith) k))
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    simp only [Finset.sum_apply, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
    split_ifs <;> simp

theorem push_forward_size_bound {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ] [DecidableEq Λ]
    (R : transcendence_data_transcendence_height_bounds_2 g → (augmented_label → Q) → ℚ) (sz : transcendence_data_transcendence_height_bounds_2 g → Fin 4 → ℕ) (log_height_upper_bound_height_bounds_and_monotonicity : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, bounded_approximation_entropy_decomposition_determinant H (R s) (edge_indicator four_element_lookup fun i => Fin (sz s i))) (π : joint_entropy_with_auxiliary g → Λ) (hm : weighted_family g → Λ) :
    bounded_approximation_entropy_decomposition_determinant (H ^ g ^ 2) (push hm (tensor_product_sum R))
      (edge_indicator (E := transcendence_data_transcendence_height_bounds_2 g × Fin 4 ⊕ weighted_family g)
        (Sum.elim (fun w b => π (expand_pair_to_triple w.1 (four_element_lookup w.2 b))) fun e b => cond b (hm e) (π (contract_triple_to_pair e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hq h_remainder_bound hR using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => hq s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    exact (prod_le_prod₀ (fun s _ => (q s).cast_nonneg) fun s _ => h_remainder_bound s).trans_eq (by simp)
  · have := pushforward_preserves_structure four_element_lookup _ sz log_height_upper_bound_height_bounds_and_monotonicity hR π hm
    rw [v_function_scalar_multiplication] at this
    rw [Nat.cast_prod]
    exact this

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
