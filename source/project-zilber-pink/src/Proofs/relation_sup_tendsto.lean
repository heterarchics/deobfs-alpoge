module
public import Proofs.scalar_submodule_action

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace jacobian_semimodule_scaling
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} {p_ne_o : measure_preserving_embedding_structure T ω f} {B : field_structure_field_valuation_galois T ω f}

theorem rel_sup_formula (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ S ∈ all_germs_degenerate p_ne_o B ι, ∀ S' ∈ all_germs_degenerate p_ne_o B ι,
    p_ne_o.Q.rel S S' = ⨆ φ : ℕ, p_ne_o.Q.rel (S ⊔ S' ⊔ scale_submodule p_ne_o (φ : ℝ) ((p_ne_o.unit_of_not_dvd_O B).pow ι))
      (S' ⊔ scale_submodule p_ne_o (φ : ℝ) ((p_ne_o.unit_of_not_dvd_O B).pow ι)) := by
  intro S hS S' hS'
  have key : ∀ φ : ℕ, T.rel (p_ne_o.J ι S ⊔ p_ne_o.J ι S' ⊔ T.nat_poly_bound_growth_bound_predicates (φ : ℝ) (T.o.pow (ι × D)))
      (p_ne_o.J ι S' ⊔ T.nat_poly_bound_growth_bound_predicates (φ : ℝ) (T.o.pow (ι × D))) =
      T.rel (p_ne_o.J ι (S ⊔ S' ⊔ scale_submodule p_ne_o (φ : ℝ) ((p_ne_o.unit_of_not_dvd_O B).pow ι)))
        (p_ne_o.J ι (S' ⊔ scale_submodule p_ne_o (φ : ℝ) ((p_ne_o.unit_of_not_dvd_O B).pow ι))) := by
    intro φ
    have hu : B.monotone_predicate_le (T.nat_poly_bound_growth_bound_predicates (φ : ℝ) (B.u ι)) := field_structure_field_valuation_galois.monotone_predicate_le.nat_poly_bound_growth_bound_predicates B B.u_is_closed (field_structure_field_valuation_galois.u_is_transverse B) _
    rw [p_ne_o.embedding_preserves_sup, p_ne_o.embedding_preserves_sup, p_ne_o.embedding_preserves_sup, scale_pow_equals_u, B.smul_pow_decomposition]
    simp only [← sup_assoc]
    exact B.transverse_sup_rel_preserved (field_structure_field_valuation_galois.monotone_predicate_le.height_sup_le_bounded_arithmetic_instances_3 B (field_structure_field_valuation_galois.monotone_predicate_le.height_sup_le_bounded_arithmetic_instances_3 B hS.2 hS'.2) hu)
      (field_structure_field_valuation_galois.monotone_predicate_le.height_sup_le_bounded_arithmetic_instances_3 B hS'.2 hu) _
  rw [p_ne_o.rel_scaled_via_approx hf S S', T.rel_pow_join_formula (p_ne_o.J ι S) hS.1 (p_ne_o.J ι S') hS'.1, ENNReal.mul_iSup]
  refine iSup_congr fun φ => ?_
  rw [p_ne_o.rel_scaled_via_approx hf, key φ]

theorem rel_tendsto_zero_jacobian_semimodule_scaling (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ A ∈ finite_rel_sublattice p_ne_o B ι, Tendsto (fun φ : ℝ =>
    p_ne_o.Q.rel A (scale_submodule p_ne_o (-φ) ((p_ne_o.unit_of_not_dvd_O B).pow ι)) + p_ne_o.Q.rel (scale_submodule p_ne_o φ ((p_ne_o.unit_of_not_dvd_O B).pow ι)) A) atTop (𝓝 0) := by
  intro A hA
  have hXC : p_ne_o.J ι A ∈ T.C (ι × D) := hA.1.1
  have hXI : B.monotone_predicate_le (p_ne_o.J ι A) := hA.1.2
  have hZC : p_ne_o.J ι A ⊔ B.u' ι ∈ T.C (ι × D) := (T.C _).sup_mem hXC B.u_prime_is_closed
  have h_z_in_l : p_ne_o.J ι A ⊔ B.u' ι ∈ T.L (ι × D) := by
    rw [ring_like_structure_on_relation.le_iff_rel_pow_ne_infinity hZC, ← B.sup ι]
    refine ne_top_of_le_ne_top ?_ (rel_sup_left_subadditive _ _ _)
    rw [T.rel_zero_of_le (le_sup_right : B.u' ι ≤ p_ne_o.J ι A ⊔ B.u' ι), add_zero]
    exact ne_top_of_le_ne_top hA.2 (rel_anti_right_field_valuation_galois _ le_sup_left)
  have h2 : Tendsto (fun φ : ℝ => T.rel (T.nat_poly_bound_growth_bound_predicates φ (B.u ι)) (p_ne_o.J ι A)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ h_z_in_l)
      (fun _ => zero_le) (fun φ => ?_)
    show T.rel (T.nat_poly_bound_growth_bound_predicates φ (B.u ι)) (p_ne_o.J ι A) ≤ _
    calc T.rel (T.nat_poly_bound_growth_bound_predicates φ (B.u ι)) (p_ne_o.J ι A)
        = T.rel (T.nat_poly_bound_growth_bound_predicates φ (B.u ι) ⊔ T.nat_poly_bound_growth_bound_predicates 0 (B.u' ι)) (p_ne_o.J ι A ⊔ T.nat_poly_bound_growth_bound_predicates 0 (B.u' ι)) :=
          (B.transverse_sup_rel_preserved (field_structure_field_valuation_galois.monotone_predicate_le.nat_poly_bound_growth_bound_predicates B B.u_is_closed (field_structure_field_valuation_galois.u_is_transverse B) φ) hXI 0).symm
      _ = T.rel (T.nat_poly_bound_growth_bound_predicates φ (B.u ι)) (p_ne_o.J ι A ⊔ B.u' ι) := by
          rw [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity B.u_prime_is_closed, rel_sup_left_absorb _ le_sup_right]
      _ ≤ T.rel (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow (ι × D))) (p_ne_o.J ι A ⊔ B.u' ι) := by
          apply rel_mono_left_field_valuation_galois
          rw [B.smul_pow_decomposition]
          exact le_sup_left
      _ ≤ _ := le_add_self
  have h1 : Tendsto (fun φ : ℝ => T.rel (p_ne_o.J ι A) (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u ι))) atTop (𝓝 0) := hXI
  have e1 := p_ne_o.ultraproduct_rel_tendsto hf (fun _ : ℝ => A) (fun φ : ℝ => scale_submodule p_ne_o (-φ) ((p_ne_o.unit_of_not_dvd_O B).pow ι))
    (by simpa only [scale_pow_equals_u] using h1)
  have e2 := p_ne_o.ultraproduct_rel_tendsto hf (fun φ : ℝ => scale_submodule p_ne_o φ ((p_ne_o.unit_of_not_dvd_O B).pow ι)) (fun _ : ℝ => A)
    (by simpa only [scale_pow_equals_u] using h2)
  simpa only [add_zero] using e1.add e2

end jacobian_semimodule_scaling

end additive_combinatorics_sieve.Field
