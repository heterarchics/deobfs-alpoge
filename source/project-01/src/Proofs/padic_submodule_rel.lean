module

public import Proofs.ball_limit_convexity
public import Proofs.shifted_submodule_sequence
public import Proofs.submodule_pow_relations

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.padic_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem submodule_map_add_subadditive {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  exact submodule_sup_mem_iff.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (mulVec_add_2 t t' x).symm⟩

theorem sub_module_map_congruence_bound_padic_matrix_height_bounds_2 {ℓ : ℕ} (hT : T.scalar_map_padic_val_property ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.power_sum_product_bound (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have e : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext k i
    simp [← hs k i]
  rw [← hT _ pow_in_class c hc, e]
  refine (submodule_map_add_subadditive _ _ _).trans (sup_le_sup_left ?_ _)
  rw [← sub_map_map]
  exact sub_map_mono _ ((sub_map_mono _ hY).trans (sub_pow_map_le _ _))

theorem rel_add_scaled_eq_measure (hI : T.is_admissible_sub I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.power_sum_product_bound q I) + T.rel Y (T.power_sum_product_bound q (T.o.pow ι)) = ENNReal.ofReal (q * T.rank_in_subset I) := by
  have e : T.rel Y (T.power_sum_product_bound q (T.o.pow ι)) = T.rel Y (T.power_sum_product_bound q I) :=
    T.rel_eq_of_inf_eq (by rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY])
  rw [e, ← T.rel_sup_right Y, ← T.rel_add le_sup_right (sup_le hY (shifted_submodule_shift.shift_le_self hI hq)),
    shifted_submodule_shift.rel_scaling_formula hI hq]

theorem rel_independent_of_ambient (hI : T.is_admissible_sub I) (hI' : T.is_admissible_sub I') (hr : T.rank_in_subset I = T.rank_in_subset I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.power_sum_product_bound q (T.o.pow ι) = Y' ⊔ T.power_sum_product_bound q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.power_sum_product_bound q I) = T.rel I' (Y' ⊔ T.power_sum_product_bound q I') := by
  have e := rel_add_scaled_eq_measure hI hY hq
  have e' := rel_add_scaled_eq_measure hI' hY' hq
  have fin : T.rel Y' (T.power_sum_product_bound q (T.o.pow ι)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e'.le)
  rw [← T.rel_sup_right Y (T.power_sum_product_bound q (T.o.pow ι)), h, T.rel_sup_right, hr, ← e'] at e
  exact (ENNReal.add_left_inj fin).1 e

theorem rel_scaled_n_le_n_times (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.power_sum_product_bound (n * q) I) ≤ n * T.rel I (Y ⊔ T.power_sum_product_bound q I) := by
  induction n with
  | zero => simp [T.rel_eq_zero_of_le_modular_lattice_metric, shift_zero_eq_id_shift_lift_convexity hI]
  | succ n ih =>
    have approximating_set : T.rel (Y ⊔ T.power_sum_product_bound (n * q) I) (Y ⊔ T.power_sum_product_bound ((n + 1 : ℕ) * q) I) ≤ T.rel I (Y ⊔ T.power_sum_product_bound q I) := by
      have hC : Y ⊔ T.power_sum_product_bound q I ∈ T.C ι := (T.C ι).sup_mem hY (T.power_in_span _ _ hI)
      rw [T.rel_sup_left_simplify le_sup_left, ← rel_scaled_by_t (n * q) hI hC, shift_sup_x _ hY (T.power_in_span _ _ hI), ← sum_le_exp_ge_two _ _ hI,
        Nat.cast_succ, add_one_mul]
      exact T.rel_antimono_right _ (sup_le_sup_right (T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 _ (by positivity) Y hY) _)
    refine (T.rel_triangle_inequality_modular_lattice_metric_3 _ (Y ⊔ T.power_sum_product_bound (n * q) I) _).trans ?_
    rw [Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    exact add_le_add ih approximating_set

theorem rel_chain_telescoping_bound {H : ℕ → T.Sub ι} (pure : ∀ i, T.is_admissible_sub (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.power_sum_product_bound q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.rank_in_subset (H 0)) ≤ ENNReal.ofReal (q * T.rank_in_subset (H n)) := by
  induction n with
  | zero => rw [T.rel_eq_zero_of_le_modular_lattice_metric h₀, zero_add]
  | succ n ih =>
    have approximating_set := rel_add_scaled_eq_measure (pure (n + 1)) (mono n) hq
    rw [shifted_submodule_shift.rel_shift_formula_shifted_submodule_shift (pure n) hq] at approximating_set
    have h₁ : T.rel (H (n + 1)) (H n ⊔ Z) ≤ T.rel (H (n + 1)) (H n ⊔ T.power_sum_product_bound q (H (n + 1))) :=
      T.rel_antimono_right _ (sup_le le_sup_left (step n))
    have h₂ := T.rel_triangle_inequality_modular_lattice_metric_3 (H (n + 1)) (H n ⊔ Z) Z
    rw [T.rel_sup_right] at h₂
    calc _ ≤ T.rel (H (n + 1)) (H n ⊔ Z) + T.rel (H n) Z + _ := add_le_add h₂ le_rfl
      _ = T.rel (H (n + 1)) (H n ⊔ Z) + (T.rel (H n) Z + _) := add_assoc _ _ _
      _ ≤ _ := (add_le_add h₁ ih).trans approximating_set.le

end entropy_decomposition_determinant.padic_matrix_height_bounds
