module

public import Proofs.gl2_fixed_points
public import Proofs.gl2_projective_action_kernel
public import Proofs.orbit_stabilizer_class
public import Proofs.trace_shift_fixed_points

@[expose] public section

namespace valuation_height_bounds_3

open scoped LinearAlgebra.Projectivization

theorem gl2_subgroup_dichotomy (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ¬ p ∣ Nat.card G) :
    (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ J.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) ∨
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  classical
  have hcard : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G =
      Nat.card (G.map (gl2_zmod_to_perm_galois p)) := by
    rw [← gl2_action_kernel_is_center, Subgroup.relIndex_ker]
  have existence_of_differentiable_determinant_function (g : GL (Fin 2) (ZMod p)) :
      gl2_zmod_to_perm_galois p g = 1 ↔ g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    rw [← gl2_action_kernel_is_center, MonoidHom.mem_ker]
  have add_order_eq_n (g) (hg : g ∈ G) : ¬ p ∣ orderOf g := fun hd ↦
    hG (hd.trans (Subgroup.orderOf_dvd_natCard G hg))
  have h2 : ∀ h : G.map (gl2_zmod_to_perm_galois p), h ≠ 1 →
      {x : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2) | h • x = x}.ncard = 2 := by
    rintro ⟨h, hmem⟩ kernel_nonzero
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hmem
    exact fixed_points_of_noncentral_gl2_modp (fun hc ↦ kernel_nonzero (Subtype.ext ((existence_of_differentiable_determinant_function g).2 hc))) (add_order_eq_n g hg)
  rcases fixed_point_two_group_classification h2 with
    h1 | ⟨x, y, hxy, hfix, ⟨h, hmem⟩, kernel_nonzero, hx, hy⟩ | ⟨hmem, h5⟩
  · refine Or.inl ⟨!![1, 0; 0, -1], by simp [Matrix.trace_fin_two], by simp [Matrix.det_fin_two],
      fun g hg ↦ Or.inl ?_⟩
    have : Subsingleton (G.map (gl2_zmod_to_perm_galois p)) := (Nat.card_eq_one_iff_unique.mp h1).1
    obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
      ((existence_of_differentiable_determinant_function g).mp (congrArg Subtype.val
        (Subsingleton.elim (⟨_, Subgroup.mem_map_of_mem _ hg⟩ : G.map (gl2_zmod_to_perm_galois p)) 1)))
    rw [← hc]
    exact Matrix.scalar_commute c (fun _ ↦ Commute.all _ _) _
  · obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hmem
    refine Or.inl ⟨2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1, ?_,
      gl2_noncentral_eigenvalue_discriminant_nonzero (fun hc ↦ kernel_nonzero (Subtype.ext ((existence_of_differentiable_determinant_function g).2 hc)))
        (add_order_eq_n g hg),
      fun g' hg' ↦ two_fixed_points_commutation hxy hx hy
        (hfix ⟨_, Subgroup.mem_map_of_mem _ hg'⟩)⟩
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp only [nsmul_eq_mul, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
    ring
  · refine Or.inr ⟨hcard ▸ hmem, fun g hg ↦ ?_⟩
    obtain ⟨e, he, house_pow_le_pow_house⟩ := h5 ⟨_, Subgroup.mem_map_of_mem _ hg⟩
    exact ⟨e, he, (existence_of_differentiable_determinant_function _).mp (by rw [map_pow]; exact congrArg Subtype.val house_pow_le_pow_house)⟩

end valuation_height_bounds_3
