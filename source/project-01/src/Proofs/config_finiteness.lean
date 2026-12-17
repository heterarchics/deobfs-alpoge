module
public import Proofs.specialization_congruence

@[expose] public section

namespace bounded_height_framework_2.V.height_bound_assembly

theorem finiteness_of_valid_configurations_instance : finiteness_of_valid_configurations := by
  intro Φ B _ _ s l c W A
  let g : combinatorial_data_structure Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
    fun κ => (κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N)
  have hg : Function.Injective g := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine Set.Finite.subset (Set.finite_univ.prod (Set.finite_univ.prod (Set.finite_univ.prod
    ((Set.Finite.pi' fun _ : Fin s => Set.finite_Icc (-(A : ℤ)) A).prod
      ((Set.finite_Iic 1).prod (Set.finite_Iic W)))))) ?_
  rintro _ ⟨κ, ⟨he, hk⟩, rfl⟩
  refine ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, fun i => ?_, ?_, ?_⟩
  · have h : |κ.e i| ≤ A := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast he i
    exact abs_le.mp h
  · rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [g, h]
  · rcases hk with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [g, h]

end bounded_height_framework_2.V.height_bound_assembly
