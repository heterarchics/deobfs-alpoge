module
public import Proofs.galois_submodule_lattice_lift

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace function_space_module

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable (A : matroid_structure_entropy_decomposition_determinant_3)

def rel {κ : Type} [Fintype κ] (S T : (galois_submodule_lattice b A).Sub κ) : ℝ≥0∞ :=
  A.M.rel (lift_submodule_to_product b A S) (lift_submodule_to_product b A T) / (Fintype.card D : ℝ≥0∞)

include b in
theorem card_D_ne_zero_enne : (Fintype.card D : ℝ≥0∞) ≠ 0 := by
  haveI := b.index_nonempty
  exact_mod_cast Fintype.card_ne_zero

theorem rel_is_additive : distance_axioms_entropy_decomposition_determinant (galois_submodule_lattice b A) (rel b A) where
  rel_zero_of_le h := by
    rw [rel, A.M.rel_zero_of_le (lift_preserves_order.2 h), ENNReal.zero_div]
  rel_inf_eq_rel S T := by
    rw [rel, rel, lift_preserves_meet_function_space_module, A.M.rel_inf_eq_rel]
  rel_add hCB hBA := by
    rw [rel, rel, rel, A.M.rel_add (lift_preserves_order.2 hCB) (lift_preserves_order.2 hBA), ENNReal.add_div]
  rel_map t S T := by
    rw [rel, rel, lift_preserves_join_function_space_module, support_map_matrix, support_comap_matrix, A.M.rel_map]

def mk_valuation_from_rel : distance_structure_entropy_decomposition_determinant.{0} L := distance_structure_entropy_decomposition_determinant.of_exists_and_bound (galois_submodule_lattice b A) (rel b A) (rel_is_additive b A)

variable {b A}

theorem rel_eq_module_rel_iff {κ : Type} [Fintype κ] {S T : (galois_submodule_lattice b A).Sub κ} :
    rel b A S T = 0 ↔ A.M.rel (lift_submodule_to_product b A S) (lift_submodule_to_product b A T) = 0 := by
  rw [rel, ENNReal.div_eq_zero_iff]
  simp [ENNReal.natCast_ne_top]

theorem rel_finite_implies_module_rel_finite {κ : Type} [Fintype κ] (f g : ℕ → (galois_submodule_lattice b A).Sub κ)
    (h : (⨆ n, rel b A (f n) (g n)) ≠ ∞) : (⨆ n, A.M.rel (lift_submodule_to_product b A (f n)) (lift_submodule_to_product b A (g n))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card D)) h) ?_
  refine iSup_le fun n => ?_
  calc A.M.rel (lift_submodule_to_product b A (f n)) (lift_submodule_to_product b A (g n))
      = (Fintype.card D : ℝ≥0∞) * rel b A (f n) (g n) := by
        rw [rel, ENNReal.mul_div_cancel (card_D_ne_zero_enne b) (ENNReal.natCast_ne_top _)]
    _ ≤ (Fintype.card D : ℝ≥0∞) * ⨆ n, rel b A (f n) (g n) := by
        gcongr
        exact le_iSup (fun n => rel b A (f n) (g n)) n

theorem limit_implies_S_closure {κ : Type} [Fintype κ] [DecidableEq κ] (B : A.M.Sub (κ × D))
    (X : ℕ → (galois_submodule_lattice b A).Sub κ) (u : ℕ → ℝ≥0∞) (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ n, A.M.rel B (lift_submodule_to_product b A (X n)) + A.M.rel (lift_submodule_to_product b A (X n)) B ≤ u n) : filter_structure_shift_lift_convexity b A B := by
  intro a
  have hX : ∀ n, (lift_submodule_to_product b A (X n)).map (at_4 b (a • (1 : Matrix κ κ L))) ≤ lift_submodule_to_product b A (X n) := fun n => by
    rw [← support_map_matrix]; exact lift_preserves_order.2 (map_single_matrix_le_self a (X n))
  have hb : ∀ n, A.M.rel (B.map (at_4 b (a • (1 : Matrix κ κ L)))) B ≤ u n := fun n => by
    set t := at_4 b (a • (1 : Matrix κ κ L))
    calc A.M.rel (B.map t) B
        ≤ A.M.rel (B.map t) ((lift_submodule_to_product b A (X n)).map t) + A.M.rel ((lift_submodule_to_product b A (X n)).map t) B :=
          distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
      _ ≤ A.M.rel B (lift_submodule_to_product b A (X n)) + (A.M.rel ((lift_submodule_to_product b A (X n)).map t) (lift_submodule_to_product b A (X n)) +
            A.M.rel (lift_submodule_to_product b A (X n)) B) := by
          gcongr
          · exact distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _
          · exact distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
      _ = A.M.rel B (lift_submodule_to_product b A (X n)) + A.M.rel (lift_submodule_to_product b A (X n)) B := by
          rw [A.M.rel_zero_of_le (hX n), zero_add]
      _ ≤ u n := hle n
  exact A.M.strict (le_antisymm (ge_of_tendsto' hu hb) (by simp))

include b in
theorem div_card_D_tendsto_zero {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => u n / (Fintype.card D : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.div_const hu (Or.inr (card_D_ne_zero_enne b))
  rwa [ENNReal.zero_div] at h

theorem valuation_satisfies_property_function_space_module : (mk_valuation_from_rel b A).distance_completeness where
  up := by
    intro κ _ X hX homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.up (fun n => lift_submodule_to_product b A (X n))
      (fun m n h => lift_preserves_order.2 (hX h)) (rel_finite_implies_module_rel_finite X (fun _ => X 0) homogeneous_poly_eval_bound_galois_valuation_analytic_structure)
    have hs : filter_structure_shift_lift_convexity b A B := limit_implies_S_closure B X _ hBt fun n => le_of_eq (by rw [hB0 n, add_zero])
    refine ⟨mk_sub_from_condition B hs, fun n => ?_, ?_⟩
    · show rel b A (X n) (mk_sub_from_condition B hs) = 0
      refine rel_eq_module_rel_iff.2 ?_
      rw [support_mk_inv]; exact hB0 n
    · show Tendsto (fun n => rel b A (mk_sub_from_condition B hs) (X n)) atTop (𝓝 0)
      simp only [rel, support_mk_inv]
      exact div_card_D_tendsto_zero (b := b) hBt
  down := by
    intro κ _ X hX homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.down (fun n => lift_submodule_to_product b A (X n))
      (fun m n h => lift_preserves_order.2 (hX h)) (rel_finite_implies_module_rel_finite (fun _ => X 0) X homogeneous_poly_eval_bound_galois_valuation_analytic_structure)
    have hs : filter_structure_shift_lift_convexity b A B := limit_implies_S_closure B X _ hBt fun n => le_of_eq (by rw [hB0 n, zero_add])
    refine ⟨mk_sub_from_condition B hs, fun n => ?_, ?_⟩
    · show rel b A (mk_sub_from_condition B hs) (X n) = 0
      refine rel_eq_module_rel_iff.2 ?_
      rw [support_mk_inv]; exact hB0 n
    · show Tendsto (fun n => rel b A (X n) (mk_sub_from_condition B hs)) atTop (𝓝 0)
      simp only [rel, support_mk_inv]
      exact div_card_D_tendsto_zero (b := b) hBt

theorem valuation_is_strictly_positive : strict_complete_finite_distance (mk_valuation_from_rel b A) where
  strict h := lift_preserves_order.1 (A.M.strict (rel_eq_module_rel_iff.1 h))
  complete := valuation_satisfies_property_function_space_module
  fin := (ENNReal.div_lt_top (finite_strict_complete_distance.rel_C_L_finite _ _) (card_D_ne_zero_enne b)).ne

variable (b A) in
def mk_valuation_strict : finite_strict_complete_distance.{0} L := finite_strict_complete_distance.of_exists_and_bound (mk_valuation_from_rel b A) valuation_is_strictly_positive

def bounded_lattice_hom_from_sub (κ : Type) [Fintype κ] : BoundedLatticeHom ((mk_valuation_strict b A).Sub κ) (A.M.Sub (κ × D)) where
  toFun := lift_submodule_to_product b A
  map_sup' := lift_preserves_join_function_space_module
  map_inf' := lift_preserves_meet_function_space_module
  map_top' := support_of_top_is_top
  map_bot' := lift_preserves_bot

include b in
theorem card_D_ne_zero_real : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem weight_scales_by_card_D {κ : Type} [Fintype κ] (S : (mk_valuation_strict b A).Sub κ) :
    finite_strict_complete_distance.theta_log_map (lift_submodule_to_product b A S) = Fintype.card D * finite_strict_complete_distance.theta_log_map S := by
  show (A.M.rel (lift_submodule_to_product b A S) ⊥).toReal = Fintype.card D *
    (A.M.rel (lift_submodule_to_product b A S) (lift_submodule_to_product b A ⊥) / (Fintype.card D : ℝ≥0∞)).toReal
  rw [lift_preserves_bot, ENNReal.toReal_div, ENNReal.toReal_natCast,
    mul_div_assoc', mul_div_cancel_left₀ _ (card_D_ne_zero_real (b := b))]

theorem valuation_of_top_is_one : (mk_valuation_strict b A).lift_sum_formula = 1 := by
  have h := weight_scales_by_card_D (⊤ : (mk_valuation_strict b A).Sub Unit)
  have ht : lift_submodule_to_product b A (⊤ : (mk_valuation_strict b A).Sub Unit) = ⊤ := support_of_top_is_top
  rw [ht, finite_strict_complete_distance.rank_top_formula, A.mass, Fintype.card_prod, Fintype.card_unit, one_mul] at h
  exact (mul_left_cancel₀ (card_D_ne_zero_real (b := b)) h).symm

end function_space_module

end additive_combinatorics_sieve.Field
