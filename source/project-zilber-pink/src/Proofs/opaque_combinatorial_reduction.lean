import Proofs.exp_algebraic_monomials

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem opaque_combinatorial_reduction (l1 : inverse_sq_list) (h1 : seminorm_axioms) (h3 : orbit_decomposition_axioms) (h5 : orbit_stabilizer_axioms) (hp : rational_pullback_bounds_axioms) (sl : SL) : galois_orbit_coverage := by
  have key : ∀ g r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ 𝔭 T₀, T₀ ∈ extended_siegel_domain g r ∧ pair_well_formed g 𝔲 ≤ 𝔭 ∧ ∀ T ∈ extended_siegel_domain g r, good_sequence_properties 𝔭 T := by
    intro g r 𝔲 hs
    obtain ⟨𝔭, p1, p2⟩ := (h5 g r).2.1
    obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
    refine ⟨𝔭, _, ((h3 g r).2.1 τ hτ 0 0 isSymm_zero).1, fun A hA => (p1 A).2 ?_, fun T hT => (p2 T hT).1⟩
    obtain ⟨S, hS, e⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨x, y⟩ := ((h1 g r).2.1 ℚ A 0).2 ⟨0, 0, S, by simp [anti_commutes_with_J], hs S hS, e⟩
    exact ⟨x, _, y⟩
  intro g r M 𝔲 V _ hs
  refine ⟨fun _ _ => trivial, ?_, fun 𝔮 h_subgroup_bound 𝔟 T a _ _ _ b c d => ?_, fun n h_sub hu => ?_⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g r 𝔲 hs
    exact ⟨𝔭, T, c T a, b, fun x hx => element_in_closure _ ((c T a).kernel_membership_iff_stability.2 (c x hx.2)), trivial⟩
  · obtain ⟨h_lie_subalgebra, theta_series_sub, -, s, -⟩ := sl g r h_subgroup_bound 𝔟 𝔲 T a b c d
    exact ⟨h_lie_subalgebra, theta_series_sub, s, trivial⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g (r + n) h_sub fun S' h => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 h
      have e : Sᵀ = S := hs S hS
      simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, e, Matrix.mul_assoc]
    refine ⟨𝔭, T, c T a, b, trivial, fun x hx => ⟨1, one_mem _, fun w => c _ ?_⟩⟩
    have m := ((hp g r (r + n) (zero_linear_map r n)).1 x hx.2).1
    obtain ⟨-, one_le_y_x, -, y2⟩ := (h3 g (r + n)).1 _ m
    rw [gl_rep_one, pair_shift, y2]
    exact ((h3 g (r + n)).2.1 _ m.2 _ _ (one_le_y_x.add (isSymm_diagonal _))).1

end theta_series_lie_algebra
