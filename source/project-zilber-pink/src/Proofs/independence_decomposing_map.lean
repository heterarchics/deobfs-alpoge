module
public import Proofs.field_sieve_construction
public import Proofs.galois_valuation_product
public import Proofs.basis_unit_mod_powers
public import Proofs.galois_twisted_basis_map

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem existence_of_decomposing_map {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) {q : ℕ} [NeZero q]
    (h_pow_bound_3 : (P : ℕ) ^ n ≤ q) {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) {Δ : Type} [Fintype Δ] {Z : saturation_set → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q) E (fun _ => w.twisted_module_map 1 X) ∧
        Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  let e1 : uniform_ball w.D q ≃ (Unit → uniform_ball w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : proper_analytic_action_data fun o (_ : Unit) => X o := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config hX e1
  have h_indep_22 : Indep (fun o (_ : Unit) => X o) Z :=
    Indep.mono hXZ (fun _ _ h => funext fun _ => h) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.Z_independent_of_itself Z)
  obtain ⟨F, shifted_polynomial_power, affine_theta_formula, h_ae_linear, hpr⟩ := multi_basis_approximation_mod_m (σ := Unit) (m := m) (fun _ => w.ext_galois_basis 1)
    (q := fun _ => q) (X := fun _ => X) hX1 one_point_weighted_sum_probabilistic_independence_bounds h_indep_22 (fun _ => h_pow_bound_3)
  let e2 : (Unit → uniform_ball w.D m × (w.D → Fin (q / m))) ≃
      (Unit → uniform_ball w.D m) × (Unit → (w.D → Fin (q / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have zmod_two_2 := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config affine_theta_formula e2
  have hF : proper_analytic_action_data fun o (u : Unit) => F u o :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.joint_valid_implies_component_valid (E' := fun o (u : Unit) => shifted_polynomial_power u o) zmod_two_2
  let poly_ring : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (basis_evaluation_map (w.ext_galois_basis 1) poly_ring) := w.bijectivity_of_composed_map hP n
  refine ⟨fun i o => basis_evaluation_map (w.ext_galois_basis 1) poly_ring (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert bijective_basis_map_preserves_surjectivity (w.ext_galois_basis 1) poly_ring hb hF
  · have hrd : ∀ a, w.gamma_existence_2 P n a = w.ring_hom_map P hP n a := fun a => by rw [main_construction_data_additive_combinatorics_sieve.gamma_existence_2, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.gamma_existence_2 P n (τ' • a) = poly_ring τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, inv_apply_2 (w.ext_galois_basis 1) (X o) =
        inv_apply_2 (w.ext_galois_basis 1) (F α o) + (m : ℤ) • ∑ j, ((shifted_polynomial_power α o j : ℕ) : ℤ) • w.ext_galois_basis 1 j →
        basis_evaluation_map (w.ext_galois_basis 1) poly_ring (F α o) τ' = w.gamma_existence_2 P n (τ' • w.twisted_module_map 1 X o) := by
      intro o ho
      rw [hg, main_construction_data_additive_combinatorics_sieve.twisted_module_map, ho, map_add, map_zsmul, ring_hom_map_basis_expansion]
      simp only [basis_evaluation_map, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc probability_x (fun o => basis_evaluation_map (w.ext_galois_basis 1) poly_ring (F α o) τ' ≠ w.gamma_existence_2 P n (τ' • w.twisted_module_map 1 X o))
        ≤ probability_x (fun o => inv_apply_2 (w.ext_galois_basis 1) (X o) ≠
            inv_apply_2 (w.ext_galois_basis 1) (F α o) + (m : ℤ) • ∑ j, ((shifted_polynomial_power α o j : ℕ) : ℤ) • w.ext_galois_basis 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q := hpr α
  · refine Indep.mono h_ae_linear (fun ω ω' h => ?_) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.Z_independent_of_itself Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds
