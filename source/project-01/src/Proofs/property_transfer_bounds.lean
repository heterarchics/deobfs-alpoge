import Proofs.height_bound_nullstellensatz
import Proofs.main_algebraic_property
import Proofs.homogeneous_dehomogenization
import Proofs.transcendence_basis_cardinality
set_option autoImplicit false

namespace parametrization_bound_main_framework.P
end parametrization_bound_main_framework.P
namespace effective_nullstellensatz_2.P
open parametrization_bound_main_framework parametrization_bound_main_framework.P
variable [height_bound_class]
open MvPolynomial reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure Sum
open Fintype (card)

theorem aux_construction.property_transfer_via_surjection {σ τ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} {t' : τ → K} (g : τ → σ) (s : g.Surjective) (l : e ≤ e')
    (h : ∀ a, t' a = t (g a)) : has_small_degree_annihilator e t → has_small_degree_annihilator e' t' := fun ⟨H, a, b, c⟩ =>
  ⟨rename (Function.surjInv s) H, (map_ne_zero_iff _ (rename_injective _ (Function.injective_surjInv s))).2 a,
    (trace_ball τ τ e e' _ 0).1 l ((trace_ball σ τ e 0 H 0).2.2.2.2.2.2.2.2.2.1 b _), by
      rw [aeval_rename, ← c]
      exact congrArg (aeval · H) (_root_.funext fun i => (h _).trans (congrArg t (Function.surjInv_eq s i)))⟩
theorem aux_construction.sum_is_type_fn {M κ δ l : ℕ} {D : diagonal_structure M κ δ} {z : affine_space_over_algebraic_closure_polynomial_degree_height_tower M} (h : z ∈ D.P l) {c : carrier_type} (n : (c : dual_algebraic_closure_Q) ≠ 0) : (c : dual_algebraic_closure_Q) • z ∈ D.P l :=
  ⟨smul_ne_zero n h.1, transcendence_bounded_freeness.asymptotic_height_bound.ideal_le_scalar_mul D.hom h.2.1 _, fun j => (h.2.2.1 j).elim fun q e => ⟨c * q, by rw [Pi.smul_apply, e]; rfl⟩, D.P_scalar_invariant n h.2.2.2⟩
attribute [local irreducible] T in
theorem holds_height_bounds : inductive_step_property_height_bounds := fun M κ δ k j G U D R _ _ e le => by
  refine ⟨⟨Fin.elim0, Fin.elim0, (·.elim0), mt (aux_construction.property_transfer_via_surjection inl (by rintro (a | p); exacts [⟨a, rfl⟩, p.1.elim0]) le fun _ => rfl) R.gen⟩,
    fun l x ⟨c, y, hy, ne⟩ => ?_⟩
  have field_extension_valuation_closure := Fintype.card_le_of_embedding R.S
  have existence_of_t_and_pi := Fintype.card_le_of_embedding R.e
  have ev_negation_identity := R.le
  simp only [Fintype.card_fin, add_le_add_iff_right] at field_extension_valuation_closure existence_of_t_and_pi
  have existence_of_z_v_t_pi := Nat.mul_le_mul_left l existence_of_t_and_pi
  obtain ⟨Γ, d, g_at_base, g1, g2, eta2_over_eta3_cubed⟩ := not_not.1 (mt (B.eigenvalue_lattice_bounds.one_2 (ν := κ) (Y := {x | ¬ _}) B.eigenvalue_lattice_bounds.main_result_3_2 ne (k := e + k + (l + 1) * M) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_mul]; omega)) fun ⟨x, m, h⟩ => m h)
  obtain ⟨one_le_I1, d', one_le_two_pow_nat, one_le_Co_choice_cardinality_bounds_2⟩ := R.off
  refine ⟨R.Δ * rename R.e (map (algebraMap carrier_type dual_algebraic_closure_Q) Γ), ⟨fun m => (D.prime.mem_or_mem m).elim one_le_I1 fun m =>
    g_at_base ((map_eq_zero_iff _ (map_injective _ (RingHom.injective _))).1 (R.ind _ m)), d' + d,
      T_inequality_via_sum_indices 1 12 ((Le.le_of_le_R (T_lower_bound_via_x 12)).add (.le_of_le_R g2)), one_le_Co_choice_cardinality_bounds_2.mul (g1.map _).rename_isHomogeneous⟩, fun z m n => ?_⟩
  choose r hr using m.2.2.1
  obtain rfl : z = algebraMap carrier_type dual_algebraic_closure_Q ∘ r := _root_.funext hr
  rw [map_mul, mul_ne_zero_iff, eval_rename, Function.comp_assoc, ← map_eval, map_ne_zero (algebraMap carrier_type dual_algebraic_closure_Q)] at n
  obtain ⟨poly_f, ex⟩ := not_not.1 fun m => eta2_over_eta3_cubed (r ∘ R.e) m n.2
  replace poly_f : r (R.e 0) ≠ 0 := poly_f
  have i0 : (((r (R.e 0))⁻¹ : carrier_type) : dual_algebraic_closure_Q) ≠ 0 := (map_ne_zero (algebraMap carrier_type dual_algebraic_closure_Q)).2 (inv_ne_zero poly_f)
  have e1 : (fun l => ((r l / r (R.e 0) : carrier_type) : dual_algebraic_closure_Q)) = (((r (R.e 0))⁻¹ : carrier_type) : dual_algebraic_closure_Q) • (algebraMap carrier_type dual_algebraic_closure_Q ∘ r) :=
    _root_.funext fun l => congrArg Subtype.val (div_eq_inv_mul _ _)
  refine ⟨Fin.snoc c (r (R.e 0)), Fin.snoc y fun l => r l / r (R.e 0), fun i => ?_, mt (aux_construction.property_transfer_via_surjection
    (Sum.elim (fun a => inr (.last l, a)) (Sum.map id fun p => (p.1.castSucc, p.2))) ?_ le_rfl ?_) ex⟩
  · induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc] using hy i
    | last =>
      simp only [Fin.snoc_last, e1]
      exact ⟨(map_ne_zero (algebraMap carrier_type dual_algebraic_closure_Q)).2 poly_f, (smul_inv_smul₀ ((map_ne_zero (algebraMap carrier_type dual_algebraic_closure_Q)).2 poly_f) _).symm, aux_construction.sum_is_type_fn m i0,
        div_self poly_f, (B.eigenvalue_lattice_bounds.ev_smul_tree_pullback_submodule_2 one_le_Co_choice_cardinality_bounds_2 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ i0) n.1)⟩
  · rintro (a | ⟨i, a⟩)
    · exact ⟨inr (inl a), rfl⟩
    exact i.lastCases ⟨inl a, rfl⟩ fun i => ⟨inr (inr (i, a)), rfl⟩
  rintro (a | a | ⟨i, a⟩) <;> simp [index_reindexing_map]

end effective_nullstellensatz_2.P
