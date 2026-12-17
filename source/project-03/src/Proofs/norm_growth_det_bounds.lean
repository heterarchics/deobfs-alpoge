import Proofs.harmonic_transfer_structure
import Proofs.power_series_bounds
import Proofs.sym2_bilinear_summability
import Proofs.matrix_quadratic_forms_5
import Proofs.theta_series_summability

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.lift_implies_another_property

open MvPolynomial Matrix bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data matrix_quadratic_forms multivariable_power_series_bounds ring_automorphism_lifting.K
open scoped Nat

variable {g M : ℕ}

theorem single_theta_summable_decomposition (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) :
    rational_point_lattice_term s M τ 0 c = ex (embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point c).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point c).2) *
      ∑' l, (s.map fun j => prepend_relation (scaled_base_point c) l j).prod * term τ (scaled_base_point c) l := by
  rw [rational_point_lattice_term, shifted_lattice_sum, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have hu : (fun j => (((l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = prepend_relation (scaled_base_point c) l := by
    funext j
    simp [prepend_relation, scaled_base_point]
  have h1 : multiset_product_of_reals s (fun j => (l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) =
      (s.map fun j => prepend_relation (scaled_base_point c) l j).prod := by
    rw [multiset_product_of_reals, ← hu]
  have h2 : theta_function_kernel τ (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      (fun j => (l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) = ex (embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point c).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point c).2) * term τ (scaled_base_point c) l := by
    rw [theta_function_kernel, hu, term, ex, ex, ← Complex.exp_add]
    congr 1
    simp only [dotProduct, prepend_relation, scaled_base_point, embed_real_to_complex_complex_exponential_fundamentals, Pi.zero_apply, zero_add, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h1, h2]
  ring

theorem dot_product_exponent_is_finite_order (c : derivation_rank_kernel_structure g M) : IsOfFinOrder (ex (embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point c).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point c).2)) := by
  have h := finite_order_element c 0
  convert h using 3
  funext i
  simp [embed_real_to_complex_complex_exponential_fundamentals]

theorem bound_for_norm_growth_and_determinant_bounds (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (Multiset.card s + 2 * g) fun ξ =>
      (M : ℂ) ^ Multiset.card s * rational_point_lattice_term s M (scaled_symmetric_matrix M ξ) 0 c := by
  have key := summability_with_growth_bound (A := Multiset.card s) c (p := fun v => (s.map v).prod)
    (w := fun l => (s.map fun j => (M : ℂ) * prepend_relation (scaled_base_point c) l j).prod) (fun v n h => ?_) (fun v l h => ?_)
    fun Ω h => ?_
  · refine (key.bounded_mul_const (dot_product_exponent_is_finite_order c)).congr fun ξ _ => ?_
    rw [single_theta_summable_decomposition]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, mul_assoc, tsum_mul_left]
    ring
  · induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Int.natAbs_mul, Multiset.card_cons, pow_succ, mul_comm]
      exact Nat.mul_le_mul ih ((h a).trans (Nat.le_add_right n 2))
  · rw [Int.cast_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => by simp [h j])
  · refine ((summable_product_times_theta h.2 (scaled_base_point c) s.toList).of_norm.mul_left ((M : ℂ) ^ Multiset.card s)).congr
      fun l => ?_
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    ring

theorem norm_multiset_prod_bound {ι : Type} {s : Multiset ι} {f : ι → ℂ} {T : ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ T) :
    ‖(s.map f).prod‖ ≤ T ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    have ha := h a (Multiset.mem_cons_self a s)
    exact mul_le_mul ha (ih fun i hi => h i (Multiset.mem_cons_of_mem hi)) (norm_nonneg _)
      ((norm_nonneg _).trans ha)

theorem normalized_product_norm_growth_and_determinant_bounds (s : Multiset (Fin g)) :
    exp_growth_bound_matrix_quadratic_forms fun x : Fin g → ℝ => (((Multiset.card s : ℕ) : ℂ) ^ Multiset.card s)⁻¹ *
      (s.map fun j => ((x j : ℝ) : ℂ)).prod := by
  intro x
  set k := Multiset.card s
  set T := ∑ i, |x i|
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖(s.map fun j => ((x j : ℝ) : ℂ)).prod‖ ≤ T ^ k := norm_multiset_prod_bound fun j _ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg (x i)) (Finset.mem_univ j)
  have transition_matrix_existence : (0 : ℝ) < (k : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · positivity
  have h2 : T ^ k ≤ (k : ℝ) ^ k * Real.exp T := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simpa [h0] using Real.one_le_exp hT
    · have hk : (0 : ℝ) < k := by exact_mod_cast h0
      have h3 : T / k ≤ Real.exp (T / k) := by linarith [Real.add_one_le_exp (T / k)]
      calc T ^ k = (k : ℝ) ^ k * (T / k) ^ k := by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hk.ne')]
        _ ≤ (k : ℝ) ^ k * Real.exp (T / k) ^ k := by gcongr
        _ = (k : ℝ) ^ k * Real.exp T := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk.ne']
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ transition_matrix_existence]
  exact h1.trans h2

theorem norm_upper_bound_norm_growth_and_determinant_bounds {K : ℕ} (hK : 0 < K) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : imaginary_part_lower_bound_matrix_quadratic_forms (1 / (K : ℝ)) Ω) :
    ‖rational_point_lattice_term s M Ω 0 c‖ ≤ (Multiset.card s : ℝ) ^ Multiset.card s * 12 ^ (K * g) := by
  set k := Multiset.card s
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hA : good_bound_structure_ackermann_iterate_bounds_3 K Ω := fun x => by
    have h := mul_le_mul_of_nonneg_left (sym_implies x) hK'.le
    rw [← mul_assoc, mul_one_div_cancel hK'.ne', one_mul] at h
    have e : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
    rw [e]
    exact h
  have hm : ∀ l : Fin g → ℤ, (0 : ℝ) ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => (scaled_base_point c).1 i + l i := fun l => by
    refine le_trans ?_ (sym_implies fun i => (scaled_base_point c).1 i + l i)
    refine mul_nonneg (by positivity) ?_
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hb := hA.product_of_shifted_vectors_bound (normalized_product_norm_growth_and_determinant_bounds s) (scaled_base_point c) hm
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, Fintype.card_fin] at hb
  have hk : ((k : ℂ)) ^ k ≠ 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · exact pow_ne_zero _ (by exact_mod_cast h0.ne')
  have e : rational_point_lattice_term s M Ω 0 c = ex (embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point c).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point c).2) * (((k : ℂ)) ^ k *
      power_sum_x Ω (scaled_base_point c) fun x => (((k : ℕ) : ℂ) ^ k)⁻¹ * (s.map fun j => ((x j : ℝ) : ℂ)).prod) := by
    rw [single_theta_summable_decomposition, lattice_sum_formula]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => by simp [prepend_relation])
  have h0 : ‖ex (embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point c).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point c).2)‖ = 1 := by simp [complex_exp_norm_complex_exponential_fundamentals, real_to_complex_dot_product]
  rw [e, norm_mul, h0, one_mul, norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem matrix_determinant_norm_bound_padic_norm_bounds_and_embeddings {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ n ! * B ^ n := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hp : ∀ σ : Equiv.Perm (Fin n), ‖∏ i, A (σ i) i‖ ≤ B ^ n := fun σ => by
    rw [norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin n, B := by gcongr with i; exact h _ _
      _ = B ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have log_height_bound_2 : ∀ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ B ^ n := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · rw [one_smul]
      exact hp σ
    · rw [Units.neg_smul, one_smul, norm_neg]
      exact hp σ
  calc ∑ σ, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n :=
        Finset.sum_le_sum fun σ _ => log_height_bound_2 σ
    _ = n ! * B ^ n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

def adjugate_entry_of_transposed_matrix (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → even_indexed_pair_type g M) × Fin g) (l : Fin g) : ℂ :=
  (of fun i j => eval_even_pair τ (q.1 i) j)ᵀ.adjugate q.2 l

theorem as_polynomial (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → even_indexed_pair_type g M) × Fin g) :
    modified_matrix_determinant τ q = ∑ l, C (adjugate_entry_of_transposed_matrix τ q l) * X l := by
  set A : Matrix (Fin g) (Fin g) ℂ := of fun i j => eval_even_pair τ (q.1 i) j
  have hB : (of fun i l => C (eval_even_pair τ (q.1 i) l) : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ)) =
      ((C : ℂ →+* MvPolynomial (Fin g) ℂ).mapMatrix Aᵀ)ᵀ := rfl
  rw [modified_matrix_determinant, hB, updateRow_transpose, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec,
    ← RingHom.map_adjugate]
  rfl

theorem adjugate_entry_as_determinant (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → even_indexed_pair_type g M) × Fin g)
    (l : Fin g) : (M : ℂ) ^ (g - 1) * adjugate_entry_of_transposed_matrix τ q l =
      (((M : ℂ) • (of fun i j => eval_even_pair τ (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1)).det := by
  rw [← adjugate_apply, adjugate_smul, Fintype.card_fin]
  rfl

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.lift_implies_another_property
