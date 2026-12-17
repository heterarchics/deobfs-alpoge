module

public import Proofs.unit_subobject_action

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_2
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem stab_scalar_le (c : K) (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : implies_of_pred (c • f) ≤ implies_of_pred f := Sub.sub_map_smul_le_submodule_lattice_operations_2 c f ⊤

theorem stab_zero_is_bot : implies_of_pred (0 : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) = ⊥ := Sub.map_algEndo_zero ⊤

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Stab f ⊤ := le_top

theorem app_bot (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Stab f ⊥ := (Sub.sub_map_bot_submodule_lattice_operations_2 f).le

theorem stab_mul_eq_self {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ} (h : Stab u.1 S) : S.map_algEndo u.1 = S :=
  finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 h (unit_cardinality_invariance u S).ge

theorem inv_2 {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S := by
  unfold Stab
  nth_rw 1 [← h.stab_mul_eq_self]
  rw [← Sub.map_algEndo_mul, Units.inv_mul, Sub.map_algEndo_one]
end Stab

def stab_subalgebra (S : M.Sub Unit) : Subalgebra K M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one_2 S).smul c

namespace orthogonal_decomposition_probabilistic_independence_bounds
variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) {f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}

theorem cancel_pi_left_right (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.left_cancellation_filtration_shift_and_stabilization fun a => G.right_cancellation_2 (h a)

theorem pi_mul_sum_left (φ : ℤ → K) (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (a b : ℤ) :
    G.π a * (G.fin_succ_is_type_fn φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.lift_left_action, smul_mul_assoc, smul_mul_assoc]

theorem pi_mul_sum_right (φ : ℤ → K) (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (a b : ℤ) :
    G.π a * (f * G.fin_succ_is_type_fn φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [mul_assoc, mul_assoc, G.lift_right_action, mul_smul_comm, mul_smul_comm, mul_assoc]

theorem product_expansion_via_structure_constants (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  classical
  let χ : ℤ → K := fun m => if f * G.π m = 0 then 0 else 1
  have hχ : ∀ m, χ m • (f * G.π m) = f * G.π m := fun m => by
    by_cases hm : f * G.π m = 0 <;> simp [χ, hm]
  have h₁ : f = f * G.fin_succ_is_type_fn χ := G.right_cancellation_2 fun m => by rw [mul_assoc, G.lift_right_action, mul_smul_comm, hχ]
  have h₂ : G.fin_succ_is_type_fn χ * g = ∑ m ∈ s, χ m • (G.π m * g) := G.left_cancellation_filtration_shift_and_stabilization fun k => by
    simp only [← mul_assoc, G.lift_left_action, Finset.mul_sum, mul_smul_comm, G.pi_mul_orthogonality_filtration_shift_and_stabilization_2, smul_mul_assoc, ite_mul,
      zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rcases h k hk with h₀ | h₀ <;> simp [χ, h₀]
  calc f * g = f * (G.fin_succ_is_type_fn χ * g) := by rw [← mul_assoc, ← h₁]
    _ = _ := by
      rw [h₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m      _ => by rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, hχ]

theorem shift_pi_relation {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := by
  refine G.cancel_pi_left_right fun a c => ?_
  rw [mul_assoc, mul_assoc, G.pi_mul_orthogonality_filtration_shift_and_stabilization_2, ← mul_assoc (G.π a) (G.π (σ b)), G.pi_mul_orthogonality_filtration_shift_and_stabilization_2]
  by_cases hb : b = c
  · subst hb
    by_cases ha : a = σ b
    · simp [ha, mul_assoc]
    · simp [ha, ← mul_assoc, h a b ha]
  · by_cases ha : a = σ b
    · simp [ha, hb, h _ c (hσ.ne hb)]
    · simp [ha, hb]

def stab_sup_pi (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, implies_of_pred (G.π l)

theorem eq_stab_Ici (i : ℤ) : G.upper_tail_sup i = G.stab_sup_pi (Set.Ici i) := rfl

theorem eq_stab_Iio (i : ℤ) : G.B_lt_C i = G.stab_sup_pi (Set.Iio i) := rfl

theorem stab_sup_action (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (s : Set ℤ) : (G.stab_sup_pi s).map_algEndo f = ⨆ l ∈ s, implies_of_pred (f * G.π l) := by
  simp only [stab_sup_pi, finite_strict_complete_distance.sub_map_iSup, support_mul_anti_mul]

theorem pi_le_stab_sup {s : Set ℤ} {l : ℤ} (h : l ∈ s) : implies_of_pred (G.π l) ≤ G.stab_sup_pi s :=
  le_iSup₂ (f := fun l (_ : l ∈ s) => implies_of_pred (G.π l)) l h

theorem le_stab_sup_iff {s : Set ℤ} : implies_of_pred f ≤ G.stab_sup_pi s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  have main_existence_theorem_homogeneous_approximation_4 : ∀ a, G.π a * (G.probability_x s * f) = s.indicator (1 : ℤ → K) a • (G.π a * f) := fun a => by
    rw [← mul_assoc, probability_x, G.lift_left_action, smul_mul_assoc]
  rw [stab_sup_pi, ← G.eval_indicator_of_pi, support_le_idempotent_iff (G.indicator_idempotent_filtration_shift_and_stabilization s)]
  refine ⟨fun h a ha => ?_, fun h => G.left_cancellation_filtration_shift_and_stabilization fun a => ?_⟩
  · rw [← h, main_existence_theorem_homogeneous_approximation_4, Set.indicator_of_notMem ha, zero_smul]
  · by_cases ha : a ∈ s <;> simp [main_existence_theorem_homogeneous_approximation_4, ha, h a]

theorem le_stab_sup_two_sets_iff {s t : Set ℤ} :
    (G.stab_sup_pi s).map_algEndo f ≤ G.stab_sup_pi t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  simp only [G.stab_sup_action, iSup_le_iff, G.le_stab_sup_iff, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem le_filtration_iff {i j : ℤ} :
    (G.upper_tail_sup i).map_algEndo f ≤ G.upper_tail_sup j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  simp only [eq_stab_Ici, le_stab_sup_two_sets_iff, Set.mem_Ici, not_le, ge_iff_le]

theorem le_iff_pi_product_zero {i j : ℤ} :
    (G.B_lt_C i).map_algEndo f ≤ G.B_lt_C j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  simp only [eq_stab_Iio, le_stab_sup_two_sets_iff, Set.mem_Iio, not_lt, ge_iff_le]

theorem stab_of (φ : ℤ → K) (s : Set ℤ) : Stab (G.fin_succ_is_type_fn φ) (G.stab_sup_pi s) :=
  G.le_stab_sup_two_sets_iff.2 fun a ha b hb => by
    rw [G.lift_left_action, smul_mul_assoc, G.greedy_orthogonal_outside a b (by rintro rfl; exact ha hb), smul_zero]

def is_orthonormal_triangular (g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem centralizing_iff_filtration_shift : G.is_orthonormal_triangular g ↔ ∀ i, (G.upper_tail_sup i).map_algEndo (g - 1) ≤ G.upper_tail_sup (i + 1) := by
  simp only [le_filtration_iff, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem is_orthonormal_triangular.stab_u (h : G.is_orthonormal_triangular g) (i : ℤ) : Stab g (G.upper_tail_sup i) :=
  G.le_filtration_iff.2 fun a ha b hb => by rw [h a b (by omega), G.greedy_orthogonal_outside a b (by omega)]

theorem is_orthonormal_triangular.mul (hf : G.is_orthonormal_triangular f) (hg : G.is_orthonormal_triangular g) : G.is_orthonormal_triangular (f * g) := by
  refine centralizing_iff_filtration_shift.2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by noncomm_ring]
  refine (Sub.map_algEndo_add_le _ _ _).trans (sup_le ?_ (centralizing_iff_filtration_shift.1 hg i))
  rw [Sub.map_algEndo_mul]
  exact (Sub.sub_map_le_of_le _ (hg.stab_u i)).trans (centralizing_iff_filtration_shift.1 hf i)

theorem is_orthonormal_triangular.c_eq_one_mod_n (h : G.is_orthonormal_triangular g) (h' : ∀ i, Stab g (G.B_lt_C i)) : g = 1 := by
  refine G.cancel_pi_left_right fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.le_iff_pi_product_zero.1 (h' a) a le_rfl b hab, G.greedy_orthogonal_outside a b hab.ne']
end orthogonal_decomposition_probabilistic_independence_bounds
end entropy_decomposition_determinant.probabilistic_independence_bounds
