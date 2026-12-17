module
public import Proofs.integrated_counting_convexity

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.gaussian_integral_characterization
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem matrix_integral_decomposition (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : finite_strict_complete_distance.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v (fun k => (a k).elim ⊤ (step_sub_unit y)) =
        weighted_sup_of_submodules v' fun k => (a' k).elim ⊤ (step_sub_unit fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := rational_matrix_integer_scaling_entropy_decomposition_determinant.{u} v
  let a' : κ → Option ({a // ¬Z a} × ℝ) := fun k =>
    (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2)
  refine ⟨Matrix.of fun j k => if (a k).elim False fun p => Z p.1 ∧ 0 < p.2 then 0 else w j k,
    a', fun P y hy => ?_⟩
  rw [hw, weighted_sup_submodule_matrix_identity]
  unfold matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image
  refine Finset.sup_congr rfl fun k _ => ?_
  rcases hk : a k with _ | ⟨b, t⟩
  · simp [a', hk, matrix_map_int_to_ring]
  rcases le_or_gt t 0 with ht | ht <;> by_cases hb : Z b <;>
    simp [a', hk, hb, ht, not_lt.2, not_le.2, step_sub_unit, hy b, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled, matrix_map_int_to_ring,
      show Matrix.of (fun (_ : ρ) (_ : Unit) => (0 : ℚ)) = 0 from rfl]

theorem tendsto_quadratic_form {I : Type*} (l : Filter I) (M : I → finite_strict_complete_distance.{u} ℚ) (hM : ∀ i, (M i).top_val = 1)
    (y : ∀ i, A → (M i).F) (N : finite_strict_complete_distance.{u} ℚ) (hN : N.top_val = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (le_add_dup : ∀ a, ¬Z a → ∀ b, (z a).pushforward_measure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      has_standard_column_property v → Tendsto (fun i => integrated_counting_function v (fun k => y i (a k)) β) l (𝓝 (integrated_counting_function v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => finite_strict_complete_distance.is_pow_of_succ (M := M i) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun k => (a k).elim ⊤ (step_sub_unit (y i)))) l
      (𝓝 (finite_strict_complete_distance.is_pow_of_succ (M := N) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun k => (a k).elim ⊤ (step_sub_unit z)))) := by
  obtain ⟨v', a', hs⟩ := matrix_integral_decomposition.{u} Z v a
  let y' : ∀ i, {a // ¬Z a} → (M i).F := fun i b => y i b.1
  let z' : {a // ¬Z a} → N.F := fun b => z b.1
  have key : Tendsto (fun i => finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v' fun k => (a' k).elim ⊤ (step_sub_unit (y' i)))) l
      (𝓝 (finite_strict_complete_distance.is_pow_of_succ (weighted_sup_of_submodules v' fun k => (a' k).elim ⊤ (step_sub_unit z')))) := by
    refine tendsto_step_functional l M hM y' N hN z' (fun b => le_add_dup b.1 b.2) ?_ v' a'
    intro ρ' κ' _ _ _ w c β hw
    convert h w (fun k => (c k).elim a₀ Subtype.val) β hw using 3 <;>
      funext k <;> cases c k <;> simp [y', z', hy, hz, h₀]
  rw [hs N z hz]
  exact key.congr fun i => by rw [hs (M i) (y i) (hy i)]

theorem hom_preserves_quadratic_form {K : Type} [Field K] {M N : finite_strict_complete_distance.{u} K} {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun k => finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (y k)) β = integrated_counting_function v y β := by
  have e : ∀ U : κ → M.Sub Unit, weighted_sup_of_submodules v (fun k => φ.app Unit (U k)) = φ.app ρ (weighted_sup_of_submodules v U) := fun U => by
    simp only [weighted_sup_of_submodules, hφ.phi_app_iSup, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_smul_family]
  simp only [integrated_counting_function, counting_function_with_offset, finite_strict_complete_distance.isometry_step_commutes, e, hφ ρ]

end entropy_decomposition_determinant.gaussian_integral_characterization
