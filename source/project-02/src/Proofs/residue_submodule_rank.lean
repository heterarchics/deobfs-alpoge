import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.residue_field_linear_algebra
open Module IsLocalRing
open scoped Classical

theorem fiber_card {k M V : Type} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (e : M →ₗ[k] V) (C : Submodule k V)
    (hC : LinearMap.range e ⊔ C = ⊤) :
    finrank k (C.comap e) + finrank k V = finrank k M + finrank k C := by
  have hr : LinearMap.range (C.mkQ ∘ₗ e) = ⊤ := by
    have := congrArg (Submodule.map C.mkQ) hC
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq, Submodule.map_top, Submodule.range_mkQ] at this
    rw [LinearMap.range_comp, this]
  have hk : LinearMap.ker (C.mkQ ∘ₗ e) = C.comap e := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h1 := LinearMap.finrank_range_add_finrank_ker (C.mkQ ∘ₗ e)
  rw [hr, hk, finrank_top] at h1
  have h2 := Submodule.finrank_quotient_add_finrank C
  omega

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

variable (f : L) in
def height_function_structure_valuation_module_main_theorems (N : Finset (tower_solution L W)) : Submodule (ResidueField W) (↥N → ResidueField W) where
  carrier := {v | ∀ b b' : ↥N, b.1.center_subring f = b'.1.center_subring f → v b = v b'}
  add_mem' := by
    intro v w frame_derivative_formula hw b b' e
    simp [frame_derivative_formula b b' e, hw b b' e]
  zero_mem' := by
    intro b b' e
    rfl
  smul_mem' := by
    intro a v frame_derivative_formula b b' e
    simp [frame_derivative_formula b b' e]

theorem residue_submodule_rank_bound (f : L) (N : Finset (tower_solution L W)) :
    finrank (ResidueField W) (height_function_structure_valuation_module_main_theorems f N) ≤ (N.image fun b => b.center_subring f).card := by
  let P : ((↥(N.image fun b => b.center_subring f)) → ResidueField W) →ₗ[ResidueField W] (↥N → ResidueField W) :=
    LinearMap.funLeft _ _ (fun b : ↥N => ⟨b.1.center_subring f, Finset.mem_image_of_mem _ b.2⟩)
  have hle : height_function_structure_valuation_module_main_theorems f N ≤ LinearMap.range P := by
    intro v frame_derivative_formula
    refine ⟨fun O => v ⟨(Finset.mem_image.1 O.2).choose, (Finset.mem_image.1 O.2).choose_spec.1⟩,
      funext fun b => ?_⟩
    exact frame_derivative_formula _ _ (Finset.mem_image.1 (Finset.mem_image_of_mem (fun b => b.center_subring f) b.2)).choose_spec.2
  calc finrank (ResidueField W) (height_function_structure_valuation_module_main_theorems f N) ≤ finrank (ResidueField W) (LinearMap.range P) :=
        Submodule.finrank_mono hle
    _ ≤ finrank (ResidueField W) ((↥(N.image fun b => b.center_subring f)) → ResidueField W) :=
        LinearMap.finrank_range_le P
    _ = _ := by simp

end bounded_height_framework.filter_structure_shift_lift_convexity.residue_field_linear_algebra
