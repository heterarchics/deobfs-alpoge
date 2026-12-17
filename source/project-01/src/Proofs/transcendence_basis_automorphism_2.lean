import Proofs.parametrization_bound_framework
import Proofs.transcendence_automorphism

set_option autoImplicit false
namespace parametrization_bound_main_framework.approximation
open MvPolynomial Matrix hilbert_function_degree_bounds
open Fintype (card)
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

theorem conditional_vector_value : transcendence_basis_automorphism_property := fun Ω L τ ι ι' _ _ _ _ _ _ _ y v h => by
  classical
  obtain ⟨r, σ, α, c, s, d, X⟩ := span_decomposition_transcendence_automorphism h v
  refine ⟨r, σ, α, c, s, d, fun i n => ?_⟩
  obtain ⟨x, e⟩ := X i n
  exact ⟨U c i x, (U_at_index_not_in_range_eq_ite n).trans (by simp), fun i' p q => (U_at_index_not_in_range_eq_ite p).trans (by simp [q]), fun a => (U_smul_sum_decomposition _).trans (e a)⟩

theorem psi_bot_comap (al : master_axioms) (rational_units_to_U_map : adjoin_transfer_property_parametrization_bound_main_framework) : subgroup_is_special := by
  intro k Ω L β τ τ' ι ι' V _ _ _ _ _ _ _ _ _ _ _ _ _ _ g b S y v φ t fb integrated_slice_measure ⟨u, u0, var_index_eq⟩
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain e | ⟨⟨a₀⟩⟩ := isEmpty_or_nonempty ι'
  · obtain ⟨l, n⟩ : ∃ l, φ (Pi.single l 1) ≠ 0 := by
      by_contra! n
      exact u0 (by rw [(Pi.basisFun Ω ι).ext (f₁ := φ) (f₂ := 0) fun l => by rw [Pi.basisFun_apply]; exact n l]; rfl)
    refine ⟨_, n, e.elim, fun l' => ⟨if l' = l then 1 else 0, ?_⟩⟩
    rw [Pi.single_apply]
    split_ifs <;> simp
  have I := is_unit_of_is_unit_submodule t (fun l => (fb.2.2 l).imp fun _ h => ⟨h.1, h.2.2⟩) (integrated_slice_measure a₀).1
  obtain ⟨r, ψ, α, c, i, x, upper_triangular_forces_zero_column, sh, n, nat_index_eq, d, cr⟩ := main_existence_theorem_transcendence_automorphism I v φ u0 var_index_eq
  have c1 := (integrated_slice_measure a₀).2.1
  have r1 : r ≤ card ι := by simpa using Fintype.card_le_of_embedding c
  have c2 : card (Fin r × ι) ≤ g * g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul (by omega) (by omega)
  have F : char_zero_reduction_valuation k (g + g * g + 1) (Sum.elim (algebraMap Ω (AlgebraicClosure L) ∘ b ∘ S) (algebraMap L _ ∘ y))
      fun p : Fin r × ι => ψ p.1 (v (α p.1) p.2) := by
    refine ⟨?_, by omega, fun p => ?_⟩
    · convert (integrated_slice_measure a₀).1.map' (f := IsScalarTower.toAlgHom k L (AlgebraicClosure L)) (algebraMap L _).injective using 1
      exact funext (Sum.rec (fun _ => IsScalarTower.algebraMap_apply Ω L _ _) fun _ => rfl)
    obtain ⟨P, p0, dg, e⟩ := (integrated_slice_measure (α p.1)).2.2 p.2
    obtain ⟨Q, q0, dq, e'⟩ := shift (y' := Sum.elim (algebraMap Ω (AlgebraicClosure L) ∘ b ∘ S) (algebraMap L _ ∘ y))
      ((ψ p.1).restrictScalars k) (Sum.rec (fun _ => ⟨0, ((ψ p.1).commutes _).trans (by simp)⟩) (sh p.1)) p0 e
    exact ⟨Q, q0, dq.trans (dg.trans (by omega)), e'⟩
  have D : ∀ f : Fin r → ι, aeval (fun p : Fin r × ι => ψ p.1 (v (α p.1) p.2)) (of fun j j' => (X (j, f j') : MvPolynomial _ k)).det =
      (of fun j j' => ψ j (v (α j) (f j'))).det := fun f => (AlgHom.map_det _ _).trans (congrArg det (Matrix.ext fun _ _ => aeval_X _ _))
  have g1 : g ≤ T 8 (g + g * g + 1) := T_lower_bound_via_x 8
  have Q : ∀ l, is_fraction_of_algebraic k (T 20 (T 8 (g + g * g + 1))) b (x l) := fun l => by
    obtain ⟨P, p, dg, e⟩ := (al k _ _ _ _ _ _ F).1 (.C (of fun j j' => X (j, c j')).det * .X +
      .C (of fun j j' => X (j, Function.update c l i j')).det) (algebraMap Ω _ (x l)) (Polynomial.natDegree_linear_le.trans (by omega))
      (fun m => by
        have := fun f => (exponent_phase (Ω := k) (ι := Fin r × ι) f).trans (show r ≤ g + g * g + 1 by omega)
        rcases m with _ | _ | m <;> simp [this, Polynomial.coeff_X])
      (fun z => d (by simpa [D] using congrArg (·.coeff 1) z)) (by simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, D] using cr l)
    exact rational_units_to_U_map k Ω τ β _ _ b ⟨fb.1, fb.2.1.trans g1, fun l => (fb.2.2 l).imp fun _ h => ⟨h.1, h.2.1.trans g1, h.2.2⟩⟩
      (Set.range_comp_subset_range S b) _ (t ▸ trivial) ((spec (I.map' (f := IsScalarTower.toAlgHom Ω L (AlgebraicClosure L))
        (algebraMap L _).injective) p e).imp fun _ h => ⟨h.1, h.2.1.trans dg, h.2.2⟩)
  obtain ⟨s, s0, P⟩ := house_bound_upgrade (k := k) (b := b) (u := U c i x) (G := T 20 (T 8 (g + g * g + 1))) fun l => by
    obtain ⟨l, rfl⟩ | m := em (l ∈ Set.range c)
    · rw [U_at_c_l_eq_x_l upper_triangular_forces_zero_column]; exact Q l
    · refine ⟨if l = i then 1 else 0, 1, ?_⟩
      rw [U_at_index_not_in_range_eq_ite m]
      split_ifs <;> simp
  have a : ∀ j, Le j (T 0 g) g := fun _ => .le_of_le_R (shifted_iterate_le_self 0 g)
  have g2 : T 20 (T 8 (g + g * g + 1)) ≤ T 33 g := tower_le_monotone (k := 12) (tower_le_monotone (k := 3) (T_inequality_via_sum_indices 3 0 (((a 1).add ((a 0).mul (a 0))).add .le_of_le_default)))
  refine ⟨s • U c i x, by rw [map_smul]; exact smul_ne_zero s0 n, fun a => ?_, fun l => (P l).imp fun _ h => ⟨h.1.trans
    (T_inequality_via_sum_indices 2 33 ((Le.le_of_le_R g2).add ((Le.le_of_le_R (T_lower_bound_via_x 33)).mul (.le_of_le_R g2)))), h.2⟩⟩
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, nat_index_eq, smul_zero]

end parametrization_bound_main_framework.approximation
