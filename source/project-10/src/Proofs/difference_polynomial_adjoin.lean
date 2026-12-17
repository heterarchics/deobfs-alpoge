module
public import Proofs.primitive_element_height_bounds

@[expose] public section

namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open IntermediateField Polynomial Module

section conjecture_main_properties
variable {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A] [CharZero F] [CharZero A]

noncomputable def difference_polynomial_algebraic_height_bounds_5 {n : ℕ} (g : Fin n → A) (φ ψ : adjoin F (Set.range g) →ₐ[F] A) : A[X] :=
  ∑ k : Fin n, C (φ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ -
    ψ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩) * X ^ (k : ℕ)

noncomputable def power_sum_element {n : ℕ} (g : Fin n → A) (j : ℕ) : adjoin F (Set.range g) :=
  ⟨∑ k : Fin n, (j : A) ^ (k : ℕ) * g k, sum_mem fun k _ =>
    mul_mem (pow_mem (IntermediateField.natCast_mem _ j) _) (subset_adjoin F _ (Set.mem_range_self k))⟩

theorem difference_polynomial_degree_bound {n : ℕ} (g : Fin n → A) (φ ψ : adjoin F (Set.range g) →ₐ[F] A) :
    (difference_polynomial_algebraic_height_bounds_5 g φ ψ).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans k.2.le

theorem difference_polynomial_nonzero_algebraic_height_bounds_5 {n : ℕ} (g : Fin n → A) {φ ψ : adjoin F (Set.range g) →ₐ[F] A} (h : φ ≠ ψ) :
    difference_polynomial_algebraic_height_bounds_5 g φ ψ ≠ 0 := by
  intro hP
  apply h
  apply adjoin_algHom_ext
  rintro x ⟨k, rfl⟩
  have hc : (difference_polynomial_algebraic_height_bounds_5 g φ ψ).coeff k = φ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ -
      ψ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ := by
    simp only [difference_polynomial_algebraic_height_bounds_5, finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [hP, coeff_zero] at hc
  exact sub_eq_zero.mp hc.symm

theorem difference_polynomial_eval_algebraic_height_bounds_5 {n : ℕ} (g : Fin n → A) (φ ψ : adjoin F (Set.range g) →ₐ[F] A) (j : ℕ) :
    (difference_polynomial_algebraic_height_bounds_5 g φ ψ).eval (j : A) = φ (power_sum_element g j) - ψ (power_sum_element g j) := by
  have hs : power_sum_element (F := F) g j = ∑ k : Fin n, (j : adjoin F (Set.range g)) ^ (k : ℕ) *
      ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ := by
    apply Subtype.ext
    simp [power_sum_element]
  rw [hs, map_sum, map_sum, ← Finset.sum_sub_distrib, difference_polynomial_algebraic_height_bounds_5, eval_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, map_natCast]
  ring

theorem exists_j_generating_adjoin {n : ℕ} (g : Fin n → A) [FiniteDimensional F (adjoin F (Set.range g))] :
    ∃ j : ℕ, j ≤ finrank F (adjoin F (Set.range g)) ^ 2 * n ∧
      F⟮∑ k : Fin n, (j : A) ^ (k : ℕ) * g k⟯ = adjoin F (Set.range g) := by
  classical
  set E := adjoin F (Set.range g) with hE
  haveI : Fintype (E →ₐ[F] A) := Fintype.ofFinite _
  set m := finrank F E
  set rule_pair_list := (Finset.univ : Finset ((E →ₐ[F] A) × (E →ₐ[F] A))).filter fun p => p.1 ≠ p.2
  set Q := ∏ p ∈ rule_pair_list, difference_polynomial_algebraic_height_bounds_5 g p.1 p.2
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => difference_polynomial_nonzero_algebraic_height_bounds_5 g (Finset.mem_filter.mp hp).2
  have hcard : rule_pair_list.card ≤ m ^ 2 := by
    calc rule_pair_list.card ≤ (Finset.univ : Finset ((E →ₐ[F] A) × (E →ₐ[F] A))).card := Finset.card_filter_le _ _
      _ = Nat.card (E →ₐ[F] A) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_eq_nat_card, sq]
      _ ≤ m ^ 2 := Nat.pow_le_pow_left (card_algHom_le_finrank ..) 2
  have total_coeff_degree : Q.natDegree ≤ m ^ 2 * n := by
    calc Q.natDegree ≤ ∑ p ∈ rule_pair_list, (difference_polynomial_algebraic_height_bounds_5 g p.1 p.2).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _p ∈ rule_pair_list, n := Finset.sum_le_sum fun p _ => difference_polynomial_degree_bound g _ _
      _ = rule_pair_list.card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ 2 * n := Nat.mul_le_mul_right _ hcard
  obtain ⟨j, hj⟩ : ∃ j : Fin (m ^ 2 * n + 1), Q.eval ((j : ℕ) : A) ≠ 0 := by
    by_contra! h
    exact hQ (eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
      (f := fun j : Fin (m ^ 2 * n + 1) => ((j : ℕ) : A))
      (fun a b hab => Fin.ext (Nat.cast_injective hab)) h (by rw [Fintype.card_fin]; omega))
  refine ⟨j, Nat.lt_succ_iff.mp j.2, ?_⟩
  have hinj : Function.Injective fun φ : E →ₐ[F] A => φ (power_sum_element g j) := by
    intro φ ψ h
    by_contra kernel_nonzero
    have hp : (φ, ψ) ∈ rule_pair_list := Finset.mem_filter.mpr ⟨Finset.mem_univ _, kernel_nonzero⟩
    have h_measure_bound := Finset.prod_ne_zero_iff.mp (by rwa [eval_prod] at hj) (φ, ψ) hp
    rw [difference_polynomial_eval_algebraic_height_bounds_5] at h_measure_bound
    exact h_measure_bound (sub_eq_zero.mpr h)
  have htop := (Field.primitive_element_iff_algHom_eq_of_eval' F A (fun _ => IsAlgClosed.splits _)
    (power_sum_element g j)).mpr hinj
  have hl := congr_arg lift htop
  rw [lift_adjoin_simple, lift_top] at hl
  exact hl

end conjecture_main_properties

def bound_function_b_algebraic_height_bounds_5 (b : ℕ) : ℕ := 2 * b + (b ^ 3 + 1) * b

theorem bound_monotone_in_level {X a b s : ℕ} {y : integral_closure_of_poly_in_alg_closure s} (hX : 2 ≤ X) (hab : a ≤ b) (h : bounded_growth_embeddings X a y) :
    bounded_growth_embeddings X b y := by
  intro χ r hr hχ
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  exact (h χ r hr hχ).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) hr) hab)

theorem nat_le_pow_real {t : ℝ} (ht : 2 ≤ t) (c : ℕ) : (c : ℝ) ≤ t ^ c :=
  calc (c : ℝ) ≤ 2 ^ c := by exact_mod_cast (Nat.lt_two_pow_self).le
    _ ≤ t ^ c := pow_le_pow_left₀ (by norm_num) ht c

theorem valuation_of_power_sum {X b s n j : ℕ} (g : Fin n → integral_closure_of_poly_in_alg_closure s) (hX : 2 ≤ X) (hn : n ≤ b) (hj : j ≤ b ^ 3)
    (hg : ∀ k, bounded_growth_embeddings X b (g k)) :
    bounded_growth_embeddings X (bound_function_b_algebraic_height_bounds_5 b) (∑ k : Fin n, (j : integral_closure_of_poly_in_alg_closure s) ^ (k : ℕ) * g k) := by
  intro χ r hr hχ
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have ht : (2 : ℝ) ≤ X * r := by nlinarith
  set t : ℝ := X * r
  have log_height_bound : ∀ k : Fin n, ‖χ ((j : integral_closure_of_poly_in_alg_closure s) ^ (k : ℕ) * g k)‖ ≤ ((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b := by
    intro k
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul ?_ (hg k χ r hr hχ) (norm_nonneg _) (by positivity)
    have h1 : j ^ (k : ℕ) ≤ (b ^ 3 + 1) ^ b :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast h1
  have hc := nat_le_pow_real ht (b ^ 3 + 1)
  have hb := nat_le_pow_real ht b
  calc ‖χ (∑ k : Fin n, (j : integral_closure_of_poly_in_alg_closure s) ^ (k : ℕ) * g k)‖
      = ‖∑ k : Fin n, χ ((j : integral_closure_of_poly_in_alg_closure s) ^ (k : ℕ) * g k)‖ := by rw [map_sum]
    _ ≤ ∑ k : Fin n, ‖χ ((j : integral_closure_of_poly_in_alg_closure s) ^ (k : ℕ) * g k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, ((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b := Finset.sum_le_sum fun k _ => log_height_bound k
    _ = n * (((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ b * (((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ ≤ t ^ b * ((t ^ (b ^ 3 + 1)) ^ b * t ^ b) := by
      refine mul_le_mul hb (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hc b
    _ = t ^ bound_function_b_algebraic_height_bounds_5 b := by
      rw [bound_function_b_algebraic_height_bounds_5, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring

theorem dominates_bound_function (G : ℕ → ℕ) (hG : ∀ b, bound_function_b_algebraic_height_bounds_5 b ≤ G b) : primitive_element_property G := by
  intro X b s n g hX hn hg total_coeff_degree
  haveI : FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (adjoin (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Set.range fun k => (g k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨j, hj, hadj⟩ := exists_j_generating_adjoin (F := fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fun k => (g k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))
  have h_j_eq_comp : j ≤ b ^ 3 := hj.trans (by
    calc finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (adjoin (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Set.range fun k => (g k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))) ^ 2 * n
        ≤ b ^ 2 * b := Nat.mul_le_mul (Nat.pow_le_pow_left total_coeff_degree 2) hn
      _ = b ^ 3 := by ring)
  set Θ : integral_closure_of_poly_in_alg_closure s := ∑ k : Fin n, (j : integral_closure_of_poly_in_alg_closure s) ^ (k : ℕ) * g k with theta_def
  have hΘ : (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = ∑ k : Fin n, (j : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ^ (k : ℕ) * (g k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := by
    simp [theta_def]
  refine ⟨Θ, bound_monotone_in_level hX (hG b) (valuation_of_power_sum g hX hn h_j_eq_comp hg), ?_, fun k => ?_⟩
  · have hint : IsIntegral (mv_poly_over_int s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := Θ.2
    have h1 : minpoly (mv_poly_over_int s) Θ = minpoly (mv_poly_over_int s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) :=
      (minpoly.algebraMap_eq Subtype.val_injective Θ).symm
    have h2 := minpoly.isIntegrallyClosed_eq_field_fractions' (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) hint
    have h3 : (minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).natDegree =
        finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ :=
      (adjoin.finrank (Algebra.IsIntegral.isIntegral _)).symm
    rw [h1, ← natDegree_map_eq_of_injective (IsFractionRing.injective (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)), ← h2, h3,
      hΘ, hadj]
    exact total_coeff_degree
  · rw [hΘ, hadj]
    exact subset_adjoin _ _ ⟨k, rfl⟩

theorem minimal_growth_property_for_primitive_element_instance : minimal_growth_property primitive_element_property :=
  ⟨bound_function_b_algebraic_height_bounds_5, fun G _ hG => dominates_bound_function G hG⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
