module
public import Proofs.place_valuation_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain height_one_place_valuation

namespace weighted_log_sum_and_height_decomposition

section sum_formula_property
variable {L : Type} [Field L] [NumberField L]

def card_sum_le_nq_pow_100 (S : Finset Nat.Primes) (f : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' : (L ≃ₐ[ℚ] L) → ℝ) : ℝ :=
  ∑ q ∈ S, ∑ h, f q h * Real.log (q : ℕ) + ∑ h, f' h

theorem weighted_log_sum_additive (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    card_sum_le_nq_pow_100 S (f + g) (f' + g') = card_sum_le_nq_pow_100 S f f' + card_sum_le_nq_pow_100 S g g' := by
  simp only [card_sum_le_nq_pow_100, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem subtraction_linearity_weighted_log_sum_and_height_decomposition (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    card_sum_le_nq_pow_100 S (f - g) (f' - g') = card_sum_le_nq_pow_100 S f f' - card_sum_le_nq_pow_100 S g g' := by
  simp only [card_sum_le_nq_pow_100, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem summation_linearity (S : Finset Nat.Primes) {ι : Type} (t : Finset ι) (f : ι → Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' : ι → (L ≃ₐ[ℚ] L) → ℝ) : card_sum_le_nq_pow_100 S (∑ a ∈ t, f a) (∑ a ∈ t, f' a) = ∑ a ∈ t, card_sum_le_nq_pow_100 S (f a) (f' a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [card_sum_le_nq_pow_100]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, weighted_log_sum_additive, ih]

theorem monotonicity_weighted_log_sum_and_height_decomposition (S : Finset Nat.Primes) {f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ} {f' g' : (L ≃ₐ[ℚ] L) → ℝ}
    (hf : ∀ q ∈ S, ∀ h, f q h ≤ g q h) (hf' : ∀ h, f' h ≤ g' h) : card_sum_le_nq_pow_100 S f f' ≤ card_sum_le_nq_pow_100 S g g' :=
  add_le_add (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hf q hq h) (Real.log_natCast_nonneg _)) (Finset.sum_le_sum fun h _ => hf' h)

def finite_valuation_composition (w : Nat.Primes → pair_type_of_A_F L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q h => normalized_valuation_ratio_core_diophantine_approximation (w q) q (h y)

def finite_valuation_nonneg (w : Nat.Primes → pair_type_of_A_F L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q h => max (normalized_valuation_ratio_core_diophantine_approximation (w q) q (h y)) 0

def archimedean_log_neg (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => -Real.log ‖τ (h y)‖

def archimedean_log_nonneg (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => max (-Real.log ‖τ (h y)‖) 0

theorem product_formula_decomposition (w : Nat.Primes → pair_type_of_A_F L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) (S : Finset Nat.Primes)
    (hS : ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, φ (normalized_valuation_ratio_core_diophantine_approximation (w q) q (h y)) = 0) :
    averaged_log_height_function w τ φ y * Nat.card (L ≃ₐ[ℚ] L) =
      card_sum_le_nq_pow_100 S (fun q h => φ (normalized_valuation_ratio_core_diophantine_approximation (w q) q (h y))) (fun h => φ (-Real.log ‖τ (h y)‖)) := by
  have hG : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
    positivity
  unfold averaged_log_height_function card_sum_le_nq_pow_100
  rw [div_mul_cancel₀ _ hG]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => ?_]
  by_contra q_in_set
  exact hq (by simp [hS q q_in_set])

end sum_formula_property

section Local
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def height_bound_expression_weighted_log_sum_and_height_decomposition (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (full_step_window_sub : Fin d → Fin s → L) (A : Fin s → Fin d) (W : pair_type_of_A_F L) (q : ℕ)
    (P : Fin d → pair_type_of_A_F F) : ℝ :=
  ∑ a, (truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation W q) (σ (A a) x₀) - correction_factor W (σ (A a) x₀) (analytic_order (P (A a)) (q : F)).toNat) -
    (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + normalized_valuation_ratio_core_diophantine_approximation W q (d.factorial : L)) + 1 else 0) -
    normalized_valuation_ratio_core_diophantine_approximation W q (Matrix.of fun a => full_step_window_sub (A a)).det

theorem height_bound_inequality_weighted_log_sum_and_height_decomposition (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (full_step_window_sub : Fin d → Fin s → L) (A : Fin s → Fin d) {w : pair_type_of_A_F L}
    {q : ℕ} (hw : Over w q) (h : L ≃ₐ[ℚ] L) (P : Fin d → pair_type_of_A_F F) :
    ∑ a, (max (normalized_valuation_ratio_core_diophantine_approximation w q (h (σ (A a) x₀))) 0 + normalized_valuation_ratio_core_diophantine_approximation w q (h (1 - σ (A a) x₀))) -
        ∑ a, correction_factor (place_map_galois h w) (σ (A a) x₀) (analytic_order (P (A a)) (q : F)).toNat -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + normalized_valuation_ratio_core_diophantine_approximation w q (d.factorial : L)) + 1 else 0) -
        normalized_valuation_ratio_core_diophantine_approximation w q (h (Matrix.of fun a => full_step_window_sub (A a)).det) ≤
      height_bound_expression_weighted_log_sum_and_height_decomposition σ x₀ full_step_window_sub A (place_map_galois h w) q P := by
  have h_aeval_eq_submodule : ∀ y : L, max (normalized_valuation_ratio_core_diophantine_approximation w q (h y)) 0 + normalized_valuation_ratio_core_diophantine_approximation w q (h (1 - y)) ≤ truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation (place_map_galois h w) q) y := by
    intro y
    have := valuation_inequality_max_plus_complement (over_preserved_under_automorphism_valuations_and_archimedean_inequalities h hw) y
    rwa [scaled_valuation_map_commute, scaled_valuation_map_commute] at this
  have hsum : ∑ a, (max (normalized_valuation_ratio_core_diophantine_approximation w q (h (σ (A a) x₀))) 0 + normalized_valuation_ratio_core_diophantine_approximation w q (h (1 - σ (A a) x₀))) -
      ∑ a, correction_factor (place_map_galois h w) (σ (A a) x₀) (analytic_order (P (A a)) (q : F)).toNat ≤
      ∑ a, (truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation (place_map_galois h w) q) (σ (A a) x₀) -
        correction_factor (place_map_galois h w) (σ (A a) x₀) (analytic_order (P (A a)) (q : F)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by linarith [h_aeval_eq_submodule (σ (A a) x₀)]
  unfold height_bound_expression_weighted_log_sum_and_height_decomposition
  simp only [scaled_valuation_map_commute, map_natCast]
  linarith

def archimedean_height_expression_weighted_log_sum_and_height_decomposition (x : Fin d → L) (full_step_window_sub : Fin d → Fin s → L) (A : Fin s → Fin d) (φ : L →+* ℂ) : ℝ :=
  ∑ a, truncated_valuation_sum (fun y => -Real.log ‖φ y‖) (x (A a)) - s * (Real.log 2 - Real.log (d.factorial : ℝ)) +
    Real.log ‖φ (Matrix.of fun a => full_step_window_sub (A a)).det‖

theorem archimedean_height_inequality_weighted_log_sum_and_height_decomposition (x : Fin d → L) (full_step_window_sub : Fin d → Fin s → L) (A : Fin s → Fin d) (τ : L →+* ℂ) (h : L ≃ₐ[ℚ] L) :
    ∑ a, (max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖) -
        s * (2 * Real.log 2 - Real.log (d.factorial : ℝ)) - -Real.log ‖τ (h (Matrix.of fun a => full_step_window_sub (A a)).det)‖ ≤
      archimedean_height_expression_weighted_log_sum_and_height_decomposition x full_step_window_sub A (τ.comp (h : L →+* L)) := by
  have h_aeval_eq_submodule : ∀ a, max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖ - Real.log 2 ≤
      truncated_valuation_sum (fun y => -Real.log ‖(τ.comp (h : L →+* L)) y‖) (x (A a)) :=
    fun a => archimedean_inequality_log_norm (τ.comp (h : L →+* L)) (x (A a))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_aeval_eq_submodule a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold archimedean_height_expression_weighted_log_sum_and_height_decomposition
  have : ‖(τ.comp (h : L →+* L)) (Matrix.of fun a => full_step_window_sub (A a)).det‖ = ‖τ (h (Matrix.of fun a => full_step_window_sub (A a)).det)‖ := rfl
  rw [this]
  linarith

theorem valuation_transfer_formula_weighted_log_sum_and_height_decomposition (τ : F →ₐ[ℚ] L) {P : pair_type_of_A_F F} {W : pair_type_of_A_F L} (hP : ∀ y, P.valuation F y < 1 ↔ W.valuation L (τ y) < 1)
    {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (q : ℕ) :
    correction_factor W (τ x₀) (analytic_order P (q : F)).toNat =
      if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1 then 1 - 1 / (analytic_order P (q : F) : ℝ) else 1 := by
  have e1 := valuation_eq_one_preserved_by_embedding hP hx0
  have e2 : P.valuation F (x₀ - 1) = 1 ↔ W.valuation L (1 - τ x₀) = 1 := by
    rw [Valuation.map_sub_swap, ← map_one τ, ← map_sub]
    exact valuation_eq_one_preserved_by_embedding hP (sub_ne_zero.2 hx1.symm)
  have hcast : (((analytic_order P (q : F)).toNat : ℕ) : ℝ) = (analytic_order P (q : F) : ℝ) := by
    have h0 : ((analytic_order P (q : F)).toNat : ℤ) = analytic_order P (q : F) :=
      Int.toNat_of_nonneg (height_nonneg_iff_valuation_le_one (valuation_of_naturals_bounded P q))
    exact_mod_cast h0
  unfold correction_factor
  rw [hcast]
  by_cases hc : P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1
  · have hc' : W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1 := ⟨e1.1 hc.1, e2.1 hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1) :=
      fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩
    simp only [hc, hc', ↓reduceIte]

end Local

theorem weighted_log_sum_bound_weighted_log_sum_and_height_decomposition (S : Finset Nat.Primes) (G s : ℕ) (o : Nat.Primes → ℝ) (ho : ∀ q, 0 ≤ o q) :
    ∑ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * (G * (G + 1)) := by
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have log_height_bound_2 : ∀ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
    intro q _
    have nonvanishing_log_representation := Real.log_natCast_nonneg (q : ℕ)
    have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h_base_change_pos : 0 ≤ o q * Real.log (q : ℕ) := mul_nonneg (ho q) nonvanishing_log_representation
    split_ifs with hq
    · have hlq : Real.log (q : ℕ) ≤ G := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast q.2.pos : (0 : ℝ) < (q : ℕ))
        have : ((q : ℕ) : ℝ) ≤ G := by exact_mod_cast hq
        linarith
      have h1 : Real.log 2 * Real.log (q : ℕ) ≤ G := by nlinarith [Real.log_nonneg one_le_two]
      have h2 : (s : ℝ) * (Real.log 2 * Real.log (q : ℕ)) ≤ s * G := mul_le_mul_of_nonneg_left h1 hsn
      have h3 : (s * (Real.log 2 + o q) + 1) * Real.log (q : ℕ) =
          s * (Real.log 2 * Real.log (q : ℕ)) + s * (o q * Real.log (q : ℕ)) + Real.log (q : ℕ) := by ring
      rw [h3]
      linarith
    · nlinarith
  have h_factorization_9 : ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) ≤ G * (G + 1) := by
    rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ℕ) ≤ G), Finset.sum_const, nsmul_eq_mul]
    have hc : (S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card ≤ G + 1 := by
      have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ G)
        (t := Finset.range (G + 1)) (fun q : Nat.Primes => (q : ℕ))
        (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le hq.2)
        (fun a _ b _ hab => Subtype.ext hab)
      simpa using this
    have : ((S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card : ℝ) ≤ G + 1 := by exact_mod_cast hc
    nlinarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  calc _ ≤ ∑ q ∈ S, (s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0)) :=
        Finset.sum_le_sum log_height_bound_2
    _ = s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]

end weighted_log_sum_and_height_decomposition

open weighted_log_sum_and_height_decomposition in
theorem main_result_instance_algebraic_height_bounds_5 : galois_automorphism_fixed_point_main_implication := by
  intro h_mem_t_2 hFI hIP h_le_smul_symm h_local_bound_2 h_sigma h_transpose_commute h_subgroup_le h_coeff_bounded_2 L F _ _ _ _ _ d s σ x₀ ζ full_step_window_sub A hd hgen det_bound_divisibility
  classical
  have moller_column_decomposition : 0 < d := hd ▸ Module.finrank_pos
  have d_hyp : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ finrank_bounded_by_galois_group_order (σ ⟨0, moller_column_decomposition⟩)
  have all_evals_vanish_4 : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast moller_column_decomposition.trans_le d_hyp
  have hcard : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hx0 : x₀ ≠ 0 := fun h => (hgen.ne ⟨0, moller_column_decomposition⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hgen.ne ⟨0, moller_column_decomposition⟩).2 (by simp [h])
  have hfac : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have hsub : ∀ i, 1 - σ i x₀ ≠ 0 := fun i => sub_ne_zero.2 (hgen.ne i).2.symm
  choose w₀ hw₀ using fun q : Nat.Primes => exists_place_over_prime (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose P hP using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) (i : Fin d) =>
    exists_chart_structure ((h : L →ₐ[ℚ] L).comp (σ i)) (hw₀ q)
  have hPc : ∀ q h i y, (P q h i).valuation F y < 1 ↔ (place_map_galois h (w₀ q)).valuation L (σ i y) < 1 := by
    intro q h i y
    rw [hP, valuation_map_galois]
    rfl
  choose H aeval_vanishes_2 h_second_component_11 using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
    main_inequality_galois h_mem_t_2 hFI hIP h_le_smul_symm h_local_bound_2 σ x₀ ζ full_step_window_sub A hgen det_bound_divisibility d_hyp (over_preserved_under_automorphism_valuations_and_archimedean_inequalities h (hw₀ q)) (P q h) (hPc q h)
  choose uniform_valuation_bound_valuation_bound_construction _ h_w_lt_one using fun q : Nat.Primes => Finset.exists_max_image Finset.univ
    (fun h => height_bound_expression_weighted_log_sum_and_height_decomposition σ x₀ full_step_window_sub A (place_map_galois h (w₀ q)) q (P q h)) Finset.univ_nonempty
  choose existence_bounded_near_invariant_shifted h_shifted_bound h_shifted using fun h : L ≃ₐ[ℚ] L =>
    archimedean_inequality h_local_bound_2 ζ (fun i => σ i x₀) full_step_window_sub A hgen.ne det_bound_divisibility (τ₀.comp (h : L →+* L))
  obtain ⟨h_max_exists, -, max_image_exists⟩ := Finset.exists_max_image Finset.univ
    (fun h : L ≃ₐ[ℚ] L => archimedean_height_expression_weighted_log_sum_and_height_decomposition (fun i => σ i x₀) full_step_window_sub A (τ₀.comp (h : L →+* L))) Finset.univ_nonempty
  have hfin : ((⋃ J ∈ {J : Fin s → branch_data d | wit_jacobian_determinant ζ (fun i => σ i x₀) full_step_window_sub J ≠ 0},
      bad_primes_of_element (wit_jacobian_determinant ζ (fun i => σ i x₀) full_step_window_sub J)) ∪
      (⋃ b ∈ {b : branch_data d | b.lift_to_extended_index ζ (fun i => σ i x₀) ≠ 0}, bad_primes_of_element (b.lift_to_extended_index ζ (fun i => σ i x₀))) ∪
      (bad_primes_of_element (Matrix.of fun a => full_step_window_sub (A a)).det ∪ bad_primes_of_element ((d.factorial : ℕ) : L)) ∪
      ⋃ i, (bad_primes_of_element (σ i x₀) ∪ bad_primes_of_element (1 - σ i x₀))).Finite :=
    (((Set.Finite.biUnion (Set.toFinite _) fun J left_kernel_of_one_minus_eps => bad_primes_finite left_kernel_of_one_minus_eps).union
      (Set.Finite.biUnion (Set.toFinite _) fun b hb => bad_primes_finite hb)).union
      ((bad_primes_finite det_bound_divisibility).union (bad_primes_finite hfac))).union
      (Set.finite_iUnion fun i => (bad_primes_finite (hgen.ne i).1).union (bad_primes_finite (hsub i)))
  set S := hfin.toFinset with hS
  have h_intro_10 : ∀ q ∉ S, ∀ J, wit_jacobian_determinant ζ (fun i => σ i x₀) full_step_window_sub J ≠ 0 → q ∉ bad_primes_of_element (wit_jacobian_determinant ζ (fun i => σ i x₀) full_step_window_sub J) :=
    fun q hq J left_kernel_of_one_minus_eps hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := J) left_kernel_of_one_minus_eps hb)))))
  have h_exists_bound : ∀ q ∉ S, ∀ b : branch_data d, b.lift_to_extended_index ζ (fun i => σ i x₀) ≠ 0 → q ∉ bad_primes_of_element (b.lift_to_extended_index ζ (fun i => σ i x₀)) :=
    fun q hq b hb hb' => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := b) hb hb')))))
  have h_bad_prime : ∀ q ∉ S, q ∉ bad_primes_of_element (Matrix.of fun a => full_step_window_sub (A a)).det :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inl hb))))
  have h_not_bad_prime : ∀ q ∉ S, q ∉ bad_primes_of_element ((d.factorial : ℕ) : L) :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inr hb))))
  have filtered_set_2 : ∀ q ∉ S, ∀ i, q ∉ bad_primes_of_element (σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hb⟩)))
  have h_no_bad_primes : ∀ q ∉ S, ∀ i, q ∉ bad_primes_of_element (1 - σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hb⟩)))
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y : L, (∀ q ∉ S, q ∉ bad_primes_of_element y) → ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, normalized_valuation_ratio_core_diophantine_approximation (w₀ q) q (h y) = 0 := by
    intro y hy q hq h
    rw [← scaled_valuation_map_commute]
    exact local_weight_zero_outside_bad_primes (over_preserved_under_automorphism_valuations_and_archimedean_inequalities h (hw₀ q)) (hy q hq)
  refine ⟨fun q => place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q), fun q => H q (uniform_valuation_bound_valuation_bound_construction q), τ₀.comp (h_max_exists : L →+* L), existence_bounded_near_invariant_shifted h_max_exists,
    fun q => ⟨over_preserved_under_automorphism_valuations_and_archimedean_inequalities _ (hw₀ q), aeval_vanishes_2 q (uniform_valuation_bound_valuation_bound_construction q)⟩, (h_shifted_bound h_max_exists).1, (h_shifted_bound h_max_exists).2, ?_⟩
  dsimp only
  have hsupp : Function.support (fun q : Nat.Primes =>
      (-normalized_valuation_ratio_core_diophantine_approximation (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)) q (wit_jacobian_determinant ζ (fun i => σ i x₀) full_step_window_sub (H q (uniform_valuation_bound_valuation_bound_construction q))) -
        valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)) (H q (uniform_valuation_bound_valuation_bound_construction q))) * Real.log (q : ℕ)) ⊆ ↑S := by
    intro q hq
    by_contra q_in_set
    apply hq
    have left_kernel_of_one_minus_eps := (aeval_vanishes_2 q (uniform_valuation_bound_valuation_bound_construction q)).1
    have hO := over_preserved_under_automorphism_valuations_and_archimedean_inequalities (uniform_valuation_bound_valuation_bound_construction q) (hw₀ q)
    have h1 := local_weight_zero_outside_bad_primes hO (h_intro_10 q q_in_set _ left_kernel_of_one_minus_eps)
    have h2 : valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)) (H q (uniform_valuation_bound_valuation_bound_construction q)) = 0 := by
      unfold valuation_indicator_algebraic_height_bounds_5
      have cubic_diophantine_bound_for_helper_fn : ∀ a, (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)).valuation L ((H q (uniform_valuation_bound_valuation_bound_construction q) a).lift_to_extended_index ζ (fun i => σ i x₀)) = 1 :=
        fun a => by
          by_contra boolean_component_weight
          exact h_exists_bound q q_in_set _ (nonvanishing_implies_component_nonzero left_kernel_of_one_minus_eps a) ⟨_, hO, boolean_component_weight⟩
      simp only [cubic_diophantine_bound_for_helper_fn, implies_true, ↓reduceIte]
    simp [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have h_antidiag_card_bound : ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Nat.card_eq_fintype_card]
  have mixed_sub : card_sum_le_nq_pow_100 S (fun q h => height_bound_expression_weighted_log_sum_and_height_decomposition σ x₀ full_step_window_sub A (place_map_galois h (w₀ q)) q (P q h))
      (fun h => archimedean_height_expression_weighted_log_sum_and_height_decomposition (fun i => σ i x₀) full_step_window_sub A (τ₀.comp (h : L →+* L))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-normalized_valuation_ratio_core_diophantine_approximation (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)) q
        (wit_jacobian_determinant ζ (fun i => σ i x₀) full_step_window_sub (H q (uniform_valuation_bound_valuation_bound_construction q))) -
        valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)) (H q (uniform_valuation_bound_valuation_bound_construction q))) * Real.log (q : ℕ) +
        Real.log ‖(τ₀.comp (h_max_exists : L →+* L)) (wit_jacobian_determinant ζ (fun i => σ i x₀) full_step_window_sub (existence_bounded_near_invariant_shifted h_max_exists))‖) := by
    unfold card_sum_le_nq_pow_100
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun q _ => ?_) ?_
    · rw [← Finset.sum_mul]
      have h1 : ∑ h, height_bound_expression_weighted_log_sum_and_height_decomposition σ x₀ full_step_window_sub A (place_map_galois h (w₀ q)) q (P q h) ≤
          Nat.card (L ≃ₐ[ℚ] L) * height_bound_expression_weighted_log_sum_and_height_decomposition σ x₀ full_step_window_sub A (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)) q (P q (uniform_valuation_bound_valuation_bound_construction q)) := by
        calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, height_bound_expression_weighted_log_sum_and_height_decomposition σ x₀ full_step_window_sub A (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)) q (P q (uniform_valuation_bound_valuation_bound_construction q)) :=
              Finset.sum_le_sum fun h _ => h_w_lt_one q h (Finset.mem_univ _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have nonvanishing_log_representation := Real.log_natCast_nonneg (q : ℕ)
      calc _ ≤ (Nat.card (L ≃ₐ[ℚ] L) * height_bound_expression_weighted_log_sum_and_height_decomposition σ x₀ full_step_window_sub A (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)) q (P q (uniform_valuation_bound_valuation_bound_construction q))) *
            Real.log (q : ℕ) := mul_le_mul_of_nonneg_right h1 nonvanishing_log_representation
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_second_component_11 q (uniform_valuation_bound_valuation_bound_construction q)) nonvanishing_log_representation) all_evals_vanish_4.le
    · calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, archimedean_height_expression_weighted_log_sum_and_height_decomposition (fun i => σ i x₀) full_step_window_sub A (τ₀.comp (h_max_exists : L →+* L)) :=
            Finset.sum_le_sum fun h _ => max_image_exists h (Finset.mem_univ _)
        _ = Nat.card (L ≃ₐ[ℚ] L) * archimedean_height_expression_weighted_log_sum_and_height_decomposition (fun i => σ i x₀) full_step_window_sub A (τ₀.comp (h_max_exists : L →+* L)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h_shifted h_max_exists) all_evals_vanish_4.le
  have second_order_expansion_identity_derivation_extension : card_sum_le_nq_pow_100 S ((∑ a, (finite_valuation_nonneg w₀ (σ (A a) x₀) + finite_valuation_composition w₀ (1 - σ (A a) x₀))) -
      (∑ a, fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        correction_factor (place_map_galois h (w₀ q)) (σ (A a) x₀) (analytic_order (P q h (A a)) ((q : ℕ) : F)).toNat) -
      (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + normalized_valuation_ratio_core_diophantine_approximation (w₀ q) q (d.factorial : L)) + 1 else 0) -
      finite_valuation_composition w₀ (Matrix.of fun a => full_step_window_sub (A a)).det)
      ((∑ a, (archimedean_log_nonneg τ₀ (σ (A a) x₀) + archimedean_log_neg τ₀ (1 - σ (A a) x₀))) -
      (∑ _a : Fin s, fun _ : L ≃ₐ[ℚ] L => (0 : ℝ)) -
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) - archimedean_log_neg τ₀ (Matrix.of fun a => full_step_window_sub (A a)).det) ≤
      card_sum_le_nq_pow_100 S (fun q h => height_bound_expression_weighted_log_sum_and_height_decomposition σ x₀ full_step_window_sub A (place_map_galois h (w₀ q)) q (P q h))
        (fun h => archimedean_height_expression_weighted_log_sum_and_height_decomposition (fun i => σ i x₀) full_step_window_sub A (τ₀.comp (h : L →+* L))) := by
    refine monotonicity_weighted_log_sum_and_height_decomposition S (fun q _ h => ?_) fun h => ?_
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, finite_valuation_nonneg, finite_valuation_composition]
      exact height_bound_inequality_weighted_log_sum_and_height_decomposition σ x₀ full_step_window_sub A (hw₀ q) h (P q h)
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, archimedean_log_nonneg, archimedean_log_neg, Finset.sum_const_zero,
        sub_zero]
      exact archimedean_height_inequality_weighted_log_sum_and_height_decomposition (fun i => σ i x₀) full_step_window_sub A τ₀ h
  rw [subtraction_linearity_weighted_log_sum_and_height_decomposition, subtraction_linearity_weighted_log_sum_and_height_decomposition, subtraction_linearity_weighted_log_sum_and_height_decomposition, summation_linearity, summation_linearity] at second_order_expansion_identity_derivation_extension
  simp only [weighted_log_sum_additive] at second_order_expansion_identity_derivation_extension
  have fourier_parity : ∀ a, Nat.card (L ≃ₐ[ℚ] L) * diophantine_approximation_height_bounds.ht x₀ ≤ card_sum_le_nq_pow_100 S (finite_valuation_nonneg w₀ (σ (A a) x₀)) (archimedean_log_nonneg τ₀ (σ (A a) x₀)) := by
    intro a
    have e := product_formula_decomposition w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) S
      (fun q hq h => by simp [house_zero_eq_zero_house_function_and_theta_polynomials _ (fun q hq => filtered_set_2 q hq (A a)) q hq h])
    calc _ ≤ Nat.card (L ≃ₐ[ℚ] L) * averaged_log_height_function w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) :=
          mul_le_mul_of_nonneg_left (h_subgroup_le h_transpose_commute L F (σ (A a)) w₀ τ₀ x₀ hw₀ hx0) all_evals_vanish_4.le
      _ = _ := by
          rw [mul_comm]
          exact e
  have implies_euclidean_plane : ∀ y : L, y ≠ 0 → (∀ q ∉ S, q ∉ bad_primes_of_element y) → card_sum_le_nq_pow_100 S (finite_valuation_composition w₀ y) (archimedean_log_neg τ₀ y) = 0 := by
    intro y hy hyS
    have e := product_formula_decomposition w₀ τ₀ id y S (fun q hq h => by simp [house_zero_eq_zero_house_function_and_theta_polynomials _ hyS q hq h])
    rw [h_sigma L w₀ τ₀ y hw₀ hy, zero_mul] at e
    exact e.symm
  have lie_adj_intertwining : ∀ a, card_sum_le_nq_pow_100 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      correction_factor (place_map_galois h (w₀ q)) (σ (A a) x₀) (analytic_order (P q h (A a)) ((q : ℕ) : F)).toNat) (fun _ => 0) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d) := by
    intro a
    have e := h_coeff_bounded_2 h_transpose_commute L F (σ (A a)) w₀ x₀ (fun q h => P q h (A a)) S hw₀ hx0 hx1 (fun q h y => hP q h (A a) y)
    rw [div_le_iff₀ all_evals_vanish_4, hd] at e
    have he : card_sum_le_nq_pow_100 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        correction_factor (place_map_galois h (w₀ q)) (σ (A a) x₀) (analytic_order (P q h (A a)) ((q : ℕ) : F)).toNat) (fun _ => 0) =
        ∑ q ∈ S, ∑ᶠ h : L ≃ₐ[ℚ] L, (if (P q h (A a)).valuation F x₀ = 1 ∧ (P q h (A a)).valuation F (x₀ - 1) = 1
          then 1 - 1 / (analytic_order (P q h (A a)) ((q : ℕ) : F) : ℝ) else 1) * Real.log (q : ℕ) := by
      unfold card_sum_le_nq_pow_100
      simp only [finsum_eq_sum_of_fintype, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [valuation_transfer_formula_weighted_log_sum_and_height_decomposition (σ (A a)) (hPc q h (A a)) hx0 hx1]
    rw [he, mul_comm]
    exact e
  have h_sum_log_eq : ∑ q ∈ S, normalized_valuation_ratio_core_diophantine_approximation (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) = Real.log (d.factorial : ℝ) := by
    have e := implies_euclidean_plane _ hfac h_not_bad_prime
    unfold card_sum_le_nq_pow_100 finite_valuation_composition archimedean_log_neg at e
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_antidiag_card_bound] at e
    rw [← Finset.mul_sum] at e
    have e' : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (∑ q ∈ S, normalized_valuation_ratio_core_diophantine_approximation (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) -
        Real.log (d.factorial : ℝ)) = 0 := by
      rw [mul_sub]
      linarith
    linarith [(mul_eq_zero.1 e').resolve_left all_evals_vanish_4.ne']
  have valuation_integrality_spectral_2 : card_sum_le_nq_pow_100 S (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + normalized_valuation_ratio_core_diophantine_approximation (w₀ q) q (d.factorial : L)) + 1 else 0)
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2) := by
    have hc := weighted_log_sum_bound_weighted_log_sum_and_height_decomposition S (Nat.card (L ≃ₐ[ℚ] L)) s (fun q => normalized_valuation_ratio_core_diophantine_approximation (w₀ q) q (d.factorial : L))
      (fun q => q_int_val_nonneg (hw₀ q) (valuation_of_naturals_bounded _ _))
    rw [h_sum_log_eq] at hc
    unfold card_sum_le_nq_pow_100
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_antidiag_card_bound]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ all_evals_vanish_4.le
    linarith
  have card_height_sum_bound : (s : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) * diophantine_approximation_height_bounds.ht x₀) ≤ ∑ a : Fin s,
      (card_sum_le_nq_pow_100 S (finite_valuation_nonneg w₀ (σ (A a) x₀)) (archimedean_log_nonneg τ₀ (σ (A a) x₀)) +
        card_sum_le_nq_pow_100 S (finite_valuation_composition w₀ (1 - σ (A a) x₀)) (archimedean_log_neg τ₀ (1 - σ (A a) x₀))) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (fourier_parity a).trans_eq (add_zero _).symm |>.trans_eq (congrArg _ (implies_euclidean_plane _ (hsub (A a)) fun q hq => h_no_bad_primes q hq (A a))).symm
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have card_sum_le_nq : ∑ a : Fin s, card_sum_le_nq_pow_100 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      correction_factor (place_map_galois h (w₀ q)) (σ (A a) x₀) (analytic_order (P q h (A a)) ((q : ℕ) : F)).toNat) (fun _ => 0) ≤
      s * (Nat.card (L ≃ₐ[ℚ] L) * (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => lie_adj_intertwining a
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have weight_decomp_proximity := implies_euclidean_plane _ det_bound_divisibility h_bad_prime
  have log_bound : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (s * (diophantine_approximation_height_bounds.ht x₀ - (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d)) -
      ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-normalized_valuation_ratio_core_diophantine_approximation (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)) q
        (wit_jacobian_determinant ζ (fun i => σ i x₀) full_step_window_sub (H q (uniform_valuation_bound_valuation_bound_construction q))) -
        valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) (place_map_galois (uniform_valuation_bound_valuation_bound_construction q) (w₀ q)) (H q (uniform_valuation_bound_valuation_bound_construction q))) * Real.log (q : ℕ) +
        Real.log ‖(τ₀.comp (h_max_exists : L →+* L)) (wit_jacobian_determinant ζ (fun i => σ i x₀) full_step_window_sub (existence_bounded_near_invariant_shifted h_max_exists))‖) := by
    have mv_poly_bounded : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (s * (diophantine_approximation_height_bounds.ht x₀ - (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d)) -
        ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) =
        s * (Nat.card (L ≃ₐ[ℚ] L) * diophantine_approximation_height_bounds.ht x₀) -
          s * (Nat.card (L ≃ₐ[ℚ] L) * (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d)) -
          Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) +
            2 * s * Real.log 2) := by ring
    rw [mv_poly_bounded]
    refine le_trans ?_ (second_order_expansion_identity_derivation_extension.trans mixed_sub)
    rw [weight_decomp_proximity, sub_zero]
    exact sub_le_sub (sub_le_sub card_height_sum_bound card_sum_le_nq) valuation_integrality_spectral_2
  have h_aux_5 := le_of_mul_le_mul_left log_bound all_evals_vanish_4
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h_gap_strict : (0 : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := all_evals_vanish_4.le
  have hB : (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2 ≤
      4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
    have g1 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
      nlinarith
    have g2 : (1 : ℝ) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by nlinarith
    have eta2_over_eta3_cubed := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ s + 1)
    have analytic_zeta_polynomial_dependence_result := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ s + 1)
    have integer_null_vector_existence_result := mul_le_mul_of_nonneg_left linear_le_tower hsn
    nlinarith
  have h_height_eq : (s : ℝ) * (diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d) =
      s * (diophantine_approximation_height_bounds.ht x₀ - (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d)) := by ring
  rw [h_height_eq]
  linarith

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
