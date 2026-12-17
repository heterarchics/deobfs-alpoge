import Proofs.schanuel_main_implications

noncomputable section

open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.height_valuation_transfer

namespace bounded_height_framework.schanuel_main

theorem scaled_vector_property {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (y : Fin p → K) :
    has_bounded_lift (submodule_2 L ![1 / ∏ i, y i] ![y]) := fun O _ =>
  ⟨1, ![1], ![y], fun a => by fin_cases a; exact O.one_mem, by simp [submodule_2]⟩

theorem discriminant_transfer {L K : Type} [Field L] [Field K] [Algebra L K] {X : auxiliary_polynomial_system_height_bound_transcendence L K} {Δ : delta_structure X}
    {n p m : ℕ} {τ : Fin p → K} {f : Fin (p + 1) → K} (h : joint_solvability_condition Δ n m τ f) :
    good_position_condition Δ n m (kaehler_differential_wedge L p τ) f := h

theorem trivial_instance_schanuel_main : atlas_condition (n := 0) (J := Unit) (fun _ => Set.univ) (fun _ _ => Set.univ) (fun _ _ => id)
    (fun _ _ _ => 1) (fun _ _ => 0) fun _ _ _ => 0 where
  isOpen _ _ := ⟨isOpen_univ, isOpen_univ, le_rfl⟩
  transition _ _ _ _ := ⟨trivial, rfl, differentiableAt_id⟩
  smooth _ _ := ⟨contDiffOn_const, fun _ _ => zero_le_one⟩
  agree _ _ _ _ _ := rfl
  support _ _ _ h := (h.2 trivial).elim
  compact _ := ⟨Set.univ, le_rfl, (Set.toFinite _).isCompact, fun _ h => (h.2 trivial).elim⟩
  field_data_zeta _ _ _ := by simp
  complex_analytic_subalgebra_discriminant_fiber_algebra _ := ⟨contDiffOn_const, fun _ => contDiffOn_const⟩
  h_atlas_condition _ _ _ _ := by simp
  top _ _ _ _ := by simp
  below _ _ _ _ _ := Subsingleton.elim _ _

end bounded_height_framework.schanuel_main
