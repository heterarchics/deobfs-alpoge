module

public import Proofs.shear_matrix_node_polynomials
public import Proofs.padic_val_poly_map
public import Proofs.padic_val_matrix_rel

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial
open scoped ENNReal

variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem monotone_in_subsets (ℓ : Nat.Primes) {P : Matrix κ ι ℤ} (hP : Function.Injective P.mulVec)
    {S S' : A.M.Sub ι} (h : S' ≤ S) : A.prime_local_relation_measure ℓ P S' ≤ A.prime_local_relation_measure ℓ P S := by
  classical
  have existence_of_differentiable_determinant_function : S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ P) ⊥ = ⊥ := by
    have hb : A.stab_preserved_under ℓ (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ P) ⊥) = ⊥ := by
      rw [matroid_structure_entropy_decomposition_determinant_3.eq_inf_x ℓ P S]
      exact entropy_decomposition_determinant.shifted_submodule_shift.injective_mulvec_inf_trivial A ℓ hP (A.approx_dual_basis ℓ S).1.1
    have hlg : finite_strict_complete_distance.is_pow_of_succ (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ P) ⊥) = 0 := by
      rw [← (A.approx_dual_basis ℓ _).2, hb]
      exact ((A.pl ℓ).T.bottom_is_valid (ι := ι)).2
    by_contra kernel_nonzero_2
    have hlt := finite_strict_complete_distance.val_strictMono_x (bot_lt_iff_ne_bot.mpr kernel_nonzero_2)
    rw [finite_strict_complete_distance.rank_bot_zero, hlg] at hlt
    exact lt_irrefl _ hlt
  have hS : S ⊓ (S' ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ P) ⊥) = S' := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm, existence_of_differentiable_determinant_function, sup_bot_eq]
  have key : (A.stab_preserved_under ℓ S).map P ⊓ A.stab_preserved_under ℓ (S'.map (matrix_map_int_to_ring ℚ P)) = (A.stab_preserved_under ℓ S').map P := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, ← A.image_intersection ℓ P S (S'.map (matrix_map_int_to_ring ℚ P)), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_map_eq, hS]
  have hm : A.stab_preserved_under ℓ (S'.map (matrix_map_int_to_ring ℚ P)) ≤ A.stab_preserved_under ℓ (S.map (matrix_map_int_to_ring ℚ P)) :=
    (A.stab_preserved_under ℓ).monotone (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h)
  have hle := distance_structure_entropy_decomposition_determinant.rel_meet_contract _ (A.stab_preserved_under ℓ (S.map (matrix_map_int_to_ring ℚ P))) ((A.stab_preserved_under ℓ S).map P)
    (A.stab_preserved_under ℓ (S'.map (matrix_map_int_to_ring ℚ P)))
  rw [inf_eq_right.mpr hm, key] at hle
  exact hle

theorem relation_padic_val_times_multiplicity (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (left_kernel_of_one_minus_eps : (J.map (matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.stab_preserved_under ℓ J) ((A.stab_preserved_under ℓ J).map (poly_coeff_matrix_matrix_step_filtration_foundations f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * finite_strict_complete_distance.is_pow_of_succ J) :=
  Loc.padic_localization_relations.padic_val_of_poly_map_relation ℓ left_kernel_of_one_minus_eps hf

theorem relation_bound_by_scaled_unit (T : ring_like_structure_on_relation) {I J : T.Sub ι} (hI : I ∈ T.C ι) (left_kernel_of_one_minus_eps : J ∈ T.C ι) (h : I ≤ J) (e : ℕ) :
    T.rel J (I ⊔ T.power_2 e J) ≤ e * T.rel J (I ⊔ T.power_2 1 J) := by
  classical
  induction e with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [T.shift_zero_eq_id_shift_lift_convexity left_kernel_of_one_minus_eps, sup_eq_right.mpr h]
    exact T.rel_zero_of_le le_rfl
  | succ n ih =>
    push_cast
    have hle : I ⊔ T.power_2 ((n : ℝ) + 1) J ≤ I ⊔ T.power_2 (n : ℝ) J :=
      sup_le_sup_left (T.antitone_in_time (by linarith) left_kernel_of_one_minus_eps) I
    have h_j_le_integral : I ⊔ T.power_2 (n : ℝ) J ≤ J := sup_le h (T.infl_bound_via _ (Nat.cast_nonneg n) J left_kernel_of_one_minus_eps)
    rw [T.rel_add hle h_j_le_integral]
    have e1 : T.rel (I ⊔ T.power_2 (n : ℝ) J) (I ⊔ T.power_2 ((n : ℝ) + 1) J) =
        T.rel (T.power_2 (n : ℝ) J) (I ⊔ T.power_2 ((n : ℝ) + 1) J) := by
      have e0 := T.rel_map (1 : Matrix ι ι ℤ) (T.power_2 (n : ℝ) J) (I ⊔ T.power_2 ((n : ℝ) + 1) J)
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] at e0
      rw [← e0]
      congr 1
      exact le_antisymm (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) (sup_le le_sup_right hle)
    have h_submodule_pow_le : T.power_2 (n : ℝ) (I ⊔ T.power_2 1 J) ≤ I ⊔ T.power_2 ((n : ℝ) + 1) J := by
      rw [T.sup_shift_lift_convexity _ hI (T.power_in_span_2 1 J left_kernel_of_one_minus_eps), ← T.add_apply_2 _ _ left_kernel_of_one_minus_eps]
      exact sup_le_sup_right (T.infl_bound_via _ (Nat.cast_nonneg n) I hI) _
    have step : T.rel (I ⊔ T.power_2 (n : ℝ) J) (I ⊔ T.power_2 ((n : ℝ) + 1) J) ≤ T.rel J (I ⊔ T.power_2 1 J) := by
      rw [e1, ← T.rel_scaled_by_t (n : ℝ) left_kernel_of_one_minus_eps (Sublattice.sup_mem hI (T.power_in_span_2 1 J left_kernel_of_one_minus_eps))]
      calc T.rel (T.power_2 (n : ℝ) J) (I ⊔ T.power_2 ((n : ℝ) + 1) J)
          ≤ T.rel (T.power_2 (n : ℝ) J) (T.power_2 (n : ℝ) (I ⊔ T.power_2 1 J)) +
            T.rel (T.power_2 (n : ℝ) (I ⊔ T.power_2 1 J)) (I ⊔ T.power_2 ((n : ℝ) + 1) J) := distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
        _ = T.rel (T.power_2 (n : ℝ) J) (T.power_2 (n : ℝ) (I ⊔ T.power_2 1 J)) := by rw [T.rel_zero_of_le h_submodule_pow_le, add_zero]
    calc T.rel J (I ⊔ T.power_2 (n : ℝ) J) + T.rel (I ⊔ T.power_2 (n : ℝ) J) (I ⊔ T.power_2 ((n : ℝ) + 1) J)
        ≤ n * T.rel J (I ⊔ T.power_2 1 J) + T.rel J (I ⊔ T.power_2 1 J) := add_le_add ih step
      _ = ((n : ℝ≥0∞) + 1) * T.rel J (I ⊔ T.power_2 1 J) := by ring

theorem relation_equals_volume_difference (T : ring_like_structure_on_relation) {I J : T.Sub ι} (hI : T.is_admissible_sub I) (left_kernel_of_one_minus_eps : T.is_admissible_sub J) (h : I ≤ J) :
    T.rel J (I ⊔ T.power_2 1 J) = ENNReal.ofReal (T.rank_in_subset J - T.rank_in_subset I) := by
  classical
  have hJ1 := left_kernel_of_one_minus_eps.rel_scaled_by_t (t := 1) zero_le_one
  have hI1 := hI.rel_scaled_by_t (t := 1) zero_le_one
  rw [one_mul] at hJ1 hI1
  have bound_add_diophantine_approximation_bounds_7 := T.rel_add (le_sup_right : T.power_2 1 J ≤ I ⊔ T.power_2 1 J) (sup_le h (T.infl_bound_via 1 zero_le_one J left_kernel_of_one_minus_eps.1))
  have e2 : T.rel (I ⊔ T.power_2 1 J) (T.power_2 1 J) = T.rel I (T.power_2 1 I) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.power_2 1 J)
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] at e0
    rw [e0, ← T.rel_inf_eq_rel I (T.power_2 1 J)]
    congr 1
    rw [← left_kernel_of_one_minus_eps.2.2 1 zero_le_one, ← hI.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2, hI1] at bound_add_diophantine_approximation_bounds_7
  have hrk : 0 ≤ T.rank_in_subset I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hrk, bound_add_diophantine_approximation_bounds_7, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

theorem rel_sup_eq_measure_diff (T : ring_like_structure_on_relation) {I J : T.Sub ι} (hI : I ∈ T.C ι) (left_kernel_of_one_minus_eps : T.is_admissible_sub J) (h : I ≤ J) :
    T.rel J (I ⊔ T.power_2 1 J) = ENNReal.ofReal (T.rank_in_subset J - T.rank_in_subset I) := by
  classical
  have hJ1 := left_kernel_of_one_minus_eps.rel_scaled_by_t (t := 1) zero_le_one
  rw [one_mul] at hJ1
  have bound_add_diophantine_approximation_bounds_7 := T.rel_add (le_sup_right : T.power_2 1 J ≤ I ⊔ T.power_2 1 J) (sup_le h (T.infl_bound_via 1 zero_le_one J left_kernel_of_one_minus_eps.1))
  have e2 : T.rel (I ⊔ T.power_2 1 J) (T.power_2 1 J) = T.rel I (T.power_2 1 (T.o.pow ι)) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) I (T.power_2 1 J)
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] at e0
    rw [e0, ← T.rel_inf_eq_rel I (T.power_2 1 J), ← T.rel_inf_eq_rel I (T.power_2 1 (T.o.pow ι))]
    congr 1
    rw [← left_kernel_of_one_minus_eps.2.2 1 zero_le_one, ← inf_assoc, inf_eq_left.mpr h]
  rw [hJ1, e2] at bound_add_diophantine_approximation_bounds_7
  have kernel_nonzero_2 : T.rel I (T.power_2 1 (T.o.pow ι)) ≠ ⊤ := fun ht =>
    ENNReal.ofReal_ne_top (bound_add_diophantine_approximation_bounds_7.trans (by rw [ht]; exact add_top _))
  have hrk : ENNReal.ofReal (T.rank_in_subset I) = T.rel I (T.power_2 1 (T.o.pow ι)) := ENNReal.ofReal_toReal kernel_nonzero_2
  have rank_in_subset_nonneg : 0 ≤ T.rank_in_subset I := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ rank_in_subset_nonneg, bound_add_diophantine_approximation_bounds_7, hrk, ENNReal.add_sub_cancel_right kernel_nonzero_2]

theorem exists_poly_coeff_factorization {σ : Type} [Fintype σ] (shifted_val_difference : σ → ℤ) (hd : ∀ s, shifted_val_difference s ≠ 0) (n : σ → ℕ)
    (b : ℕ) : ∃ f' : ℤ[X], ∀ i < b,
      ((∏ s, (Polynomial.X + Polynomial.C (shifted_val_difference s)) ^ n s) * f').coeff i =
        if i = 0 then ∏ s, shifted_val_difference s ^ (n s + b) else 0 := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℤ[X]) ^ b}) with hq
  have hx : q (Polynomial.X ^ b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hs : ∀ s, q ((Polynomial.X + Polynomial.C (shifted_val_difference s)) ^ n s) ∣ q (Polynomial.C (shifted_val_difference s ^ (n s + b))) := by
    intro s
    have hmem : (q (Polynomial.X + Polynomial.C (shifted_val_difference s)) + -q Polynomial.X) ^ (n s + b) ∈
        Ideal.span {q ((Polynomial.X + Polynomial.C (shifted_val_difference s)) ^ n s)} := by
      apply Ideal.add_pow_mem_of_pow_mem_of_le (m := n s) (n := b)
      · rw [← map_pow]
        exact Ideal.mem_span_singleton_self _
      · rw [neg_pow, ← map_pow q, hx, mul_zero]
        exact Ideal.zero_mem _
      · omega
    rw [Ideal.mem_span_singleton] at hmem
    convert hmem using 1
    rw [← map_neg, ← map_add, ← map_pow]
    congr 1
    rw [map_pow]
    ring
  obtain ⟨w, hw⟩ : q (∏ s, (Polynomial.X + Polynomial.C (shifted_val_difference s)) ^ n s) ∣
      q (Polynomial.C (∏ s, shifted_val_difference s ^ (n s + b))) := by
    rw [map_prod q, map_prod Polynomial.C, map_prod q]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ => hs s
  obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨f', fun i hi => ?_⟩
  have hmem := Ideal.Quotient.eq.mp (show q ((∏ s, (Polynomial.X + Polynomial.C (shifted_val_difference s)) ^ n s) * f') =
      q (Polynomial.C (∏ s, shifted_val_difference s ^ (n s + b))) by rw [map_mul]; exact hw.symm)
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hmem
  have hi' := hmem i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, sub_eq_zero] at hi'
  exact hi'

theorem rel_decomposition_map (T : ring_like_structure_on_relation) {A' B : T.Sub ι} (hA : A' ∈ T.C ι) (hB : B ∈ T.C ι) (h : B ≤ A')
    (r : Matrix κ ι ℤ) :
    T.rel A' B = T.rel (A'.map r : T.Sub κ) (B.map r) +
      T.rel (A' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥) (B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥) := by
  classical
  have hKA : A' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥ ≤ A' := inf_le_left
  have infimum_related_value : A' ⊓ (B ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥) = B ⊔ (A' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥) := by
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm]
  have h1 : T.rel (A'.map r : T.Sub κ) (B.map r) = T.rel A' (B ⊔ (A' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥)) := by
    have e0 := T.rel_map r A' (B.map r)
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, sup_eq_left.mpr h, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_map_eq] at e0
    rw [e0, ← T.rel_inf_eq_rel A' (B ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥), infimum_related_value]
  have h2 : T.rel (B ⊔ (A' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥)) B =
      T.rel (A' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥) (B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥) := by
    have e0 := T.rel_map (1 : Matrix ι ι ℤ) (A' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥) B
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection, sup_comm] at e0
    rw [e0, ← T.rel_inf_eq_rel (A' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥) B, ← T.rel_inf_eq_rel (A' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥) (B ⊓ _)]
    congr 1
    exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      (inf_le_inf_left _ inf_le_left)
  rw [T.rel_add (le_sup_left : B ≤ B ⊔ (A' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 r ⊥)) (sup_le h hKA), h1, h2]

end spectral_character_approximation.arithmetic_geometry_heights
