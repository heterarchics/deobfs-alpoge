module

public import Proofs.bounded_lattice_norm_limit
import Proofs.unit_lattice_distance

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure gaussian_convexity_structure (r : tagged_rmk E E) : Prop where
  integral_scaling_preserves_relation : r.rmk_exp_scaling
  gaussian_space_structure : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix κ (Option ι) ℚ)
    (ξ index_map_x : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • index_map_x, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) *
        (r.N b (fun o => o.elim ⟨index_map_x, β'⟩ a) m : ℝ) ^ θ
  gaussian_matrix_prop : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) *
        (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.stab_one ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

private theorem weighted_am_gm_simplification {w y z x θ : ℝ} (h : w ≤ y ^ (1 - θ) * z ^ θ) (hx : 0 ≤ x)
    (hy : y = x) (hz : z = x) : w ≤ x := by
  rwa [hy, hz, ← Real.rpow_add' hx (by norm_num), sub_add_cancel, Real.rpow_one] at h

namespace gaussian_convexity_structure
variable {r : tagged_rmk E E} (h : gaussian_convexity_structure r) (ρ : relation_data_indexed_norm_entropy_fiber r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem rmk_dual : gaussian_convexity_structure r.rmk_dual := by
  have e : ∀ {ι : Type} (t : Tag E) (a : ι → Tag E),
      Tag.tag_negate ∘ (fun o : Option ι => o.elim t a) = fun o => o.elim t.tag_negate (Tag.tag_negate ∘ a) :=
    fun _ _ => funext fun o => by cases o <;> rfl
  refine ⟨h.integral_scaling_preserves_relation.rmk_dual, fun b a M ξ index_map_x β β' θ hθ => ?_, fun b a M ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => ?_⟩
  · simpa only [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, e, Tag.tag_negate, mul_neg, neg_add] using
      h.gaussian_matrix_prop (Tag.tag_negate ∘ a) (Tag.tag_negate ∘ b) M.transpose ξ index_map_x (-β) (-β') θ hθ
  · simpa only [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, e, Tag.tag_negate, mul_neg, neg_add] using
      h.gaussian_space_structure (Tag.tag_negate ∘ a) (Tag.tag_negate ∘ b) M.transpose ζ ζ' (-β) (-β') θ hθ
  · simpa only [matrix_norm_structure_indexed_norm_entropy_fiber.stab_one, matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, Function.comp_def, Tag.tag_negate, neg_zero,
      Matrix.transpose_one, norm_sub_rev] using h.pair ζ ξ

theorem kernel_pairing_r0_pc (ξ ζ : E) (c d : ℝ) :
    r.stab_one ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have z : ∀ (x : E) (t : ℝ), (fun _ : Unit => (⟨x, t⟩ : Tag E)) = Tag.up t ∘ fun _ => ⟨x, 0⟩ :=
    fun x t => funext fun _ => Tag.ext rfl (zero_add t).symm
  have hp := h.pair ξ ζ
  rw [matrix_norm_structure_indexed_norm_entropy_fiber.stab_one] at hp
  rw [matrix_norm_structure_indexed_norm_entropy_fiber.stab_one, z ξ c, h.integral_scaling_preserves_relation.col, z ζ d, h.integral_scaling_preserves_relation.row, hp, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

theorem upper_convexity_bound (ξ index_map_x : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • index_map_x, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨index_map_x, c'⟩ ⊔ ρ.low b := by
  have hx := weighted_am_gm_simplification (h.gaussian_space_structure b ![(⟨ξ, c⟩ : Tag E), ⟨index_map_x, c'⟩] (fun _ _ => 1) ξ index_map_x c c' θ hθ)
    (lattice_distance_bracketing.nonneg_lattice_distance_bracketing_3 r b _) (lattice_distance_bracketing.option_elim_high_invariant ρ b ![⟨ξ, c⟩, ⟨index_map_x, c'⟩] 0)
    (lattice_distance_bracketing.option_elim_high_invariant ρ b ![⟨ξ, c⟩, ⟨index_map_x, c'⟩] 1)
  rw [← lattice_distance_bracketing.high_pair_is_sup]
  refine (lattice_distance_bracketing.sub_unit_instance_lattice_distance_bracketing ρ.M).rel_join_leq_imp_le ?_ ?_
  · show ρ.M.rel _ _ ≤ ρ.M.rel _ _
    rw [← lattice_distance_bracketing.high_option_elim_eq_sup_lattice_distance_bracketing, ρ.rel_high_low_eq_n, ρ.rel_high_low_eq_n]
    exact ENNReal.ofReal_le_ofReal hx
  · show ρ.M.rel _ _ ≠ ⊤
    rw [ρ.rel_high_low_eq_n]
    exact ENNReal.ofReal_ne_top

theorem lower_convexity_bound (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤
      ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  have hx := weighted_am_gm_simplification (h.gaussian_matrix_prop ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩] a (fun _ _ => 1) ζ ζ' d d' θ hθ)
    (lattice_distance_bracketing.nonneg_lattice_distance_bracketing_3 r _ a) (lattice_distance_bracketing.option_elim_low_invariant ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 0)
    (lattice_distance_bracketing.option_elim_low_invariant ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 1)
  rw [← lattice_distance_bracketing.low_pair_is_inf]
  show OrderDual.toDual _ ≤
    OrderDual.toDual (ρ.low ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩]) ⊔ OrderDual.toDual (ρ.high a)
  refine (lattice_distance_bracketing.sub_unit_instance_lattice_distance_bracketing ρ.M).global_map.rel_join_leq_imp_le ?_ ?_ <;>
    dsimp only [lattice_distance_bracketing.lattice_distance_structure.global_map, lattice_distance_bracketing.sub_unit_instance_lattice_distance_bracketing, _root_.ofDual_sup,
      OrderDual.ofDual_toDual]
  · rw [← lattice_distance_bracketing.low_option_elim_eq_inf_lattice_distance_bracketing, ρ.rel_high_low_eq_n, ρ.rel_high_low_eq_n]
    exact ENNReal.ofReal_le_ofReal hx
  · rw [ρ.rel_high_low_eq_n]
    exact ENNReal.ofReal_ne_top

private def sub_unit_instance_gaussian_measure_limit_bounds : lattice_distance_bracketing.structure_tagged_lattice E (ρ.Sub Unit) where
  __ := lattice_distance_bracketing.sub_unit_instance_lattice_distance_bracketing ρ.M
  U := ρ.U
  K := ρ.K
  monotone_map_x := ρ.monotone_map_x
  h_monotone_5 := ρ.h_monotone_5
  pair ξ ζ c d := (ρ.rel_U_K_eq_n _ _).trans (by rw [h.kernel_pairing_r0_pc])
  upper_convexity_bound ξ index_map_x c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.upper_convexity_bound ρ ξ index_map_x c c' hθ b
  lower_convexity_bound ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.lower_convexity_bound ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := lattice_distance_bracketing.rel_high_up_exp_c h.integral_scaling_preserves_relation ρ c (fun _ : Unit => u) b
    simp only [relation_data_indexed_norm_entropy_fiber.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    lattice_distance_bracketing.rel_equiv_under_bound (lattice_distance_bracketing.pull_N_identity h.integral_scaling_preserves_relation c) ρ
      (ρ.pull (lattice_distance_bracketing.tag_shift_monotone_lattice_distance_bracketing_3 E c) (lattice_distance_bracketing.tag_shift_monotone_lattice_distance_bracketing_3 E c)) u₀ u₁ u k b i hi

private def dual_sub_unit_instance : lattice_distance_bracketing.structure_tagged_lattice E (ρ.Sub Unit)ᵒᵈ where
  __ := (lattice_distance_bracketing.sub_unit_instance_lattice_distance_bracketing ρ.M).global_map
  U t := OrderDual.toDual (ρ.K t.tag_negate)
  K t := OrderDual.toDual (ρ.U t.tag_negate)
  monotone_map_x _ _ h := ρ.h_monotone_5 ⟨h.1.symm, neg_le_neg h.2⟩
  h_monotone_5 _ _ h := ρ.monotone_map_x ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.rel_U_K_eq_n _ _).trans
    (by rw [Tag.tag_negate, Tag.tag_negate, h.kernel_pairing_r0_pc, norm_sub_rev]; congr 2; ring)
  upper_convexity_bound ξ index_map_x c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.lower_convexity_bound ρ ξ index_map_x (-c) (-c') hθ (Tag.tag_negate ∘ b)).trans
      (ρ.h_monotone_5 ⟨rfl, by simp only [Tag.tag_negate]; linarith⟩)
  lower_convexity_bound ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.upper_convexity_bound ρ ζ ζ' (-d) (-d') hθ (Tag.tag_negate ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := lattice_distance_bracketing.rel_low_up_exp_neg_c h.integral_scaling_preserves_relation ρ (-c) (Tag.tag_negate ∘ b) (fun _ : Unit => u.tag_negate)
    simp only [relation_data_indexed_norm_entropy_fiber.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg,
      ← lattice_distance_bracketing.tag_up_v_commutativity] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := lattice_distance_bracketing.rel_equiv_under_dual_bound (lattice_distance_bracketing.pull_N_identity h.integral_scaling_preserves_relation (-c)) ρ
      (ρ.pull (lattice_distance_bracketing.tag_shift_monotone_lattice_distance_bracketing_3 E (-c)) (lattice_distance_bracketing.tag_shift_monotone_lattice_distance_bracketing_3 E (-c)))
      u₀.tag_negate u₁.tag_negate u.tag_negate k.tag_negate (Tag.tag_negate ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, lattice_distance_bracketing.tag_up_v_commutativity]
    exact this

theorem tendsto_convex_combination_approx (ξ index_map_x : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨index_map_x, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨index_map_x, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • index_map_x, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (sub_unit_instance_gaussian_measure_limit_bounds h ρ).convexity_tendsto_zero ξ index_map_x c c' hθ ⟨κ, inferInstance, b, rfl⟩

theorem upper_shift_inequality (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (sub_unit_instance_gaussian_measure_limit_bounds h ρ).split ξ e c β ⟨κ, inferInstance, b, rfl⟩

theorem lower_shift_inequality (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤
      ρ.K ⟨ζ, d⟩ := by
  have hn : ∀ t : Tag E, t.tag_negate.tag_negate = t := fun t => Tag.ext rfl (neg_neg t.h)
  have H := (dual_sub_unit_instance h ρ).split ζ e (-d) (-β) (B := OrderDual.toDual (ρ.high a))
    ⟨ι, inferInstance, Tag.tag_negate ∘ a, by
      show univ.inf (OrderDual.toDual ∘ ρ.U ∘ a) = _
      exact Finset.inf_congr rfl fun i _ =>
        congrArg (fun t => OrderDual.toDual (ρ.U t)) (hn (a i)).symm⟩
  simp only [dual_sub_unit_instance, Tag.tag_negate, neg_neg, sub_neg_eq_add, neg_add', ← _root_.toDual_inf,
    ← _root_.toDual_sup, OrderDual.toDual_le_toDual] at H
  rw [sup_comm (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩),
    sup_inf_assoc_of_le _ (le_sup_right : ρ.K ⟨ζ, d⟩ ≤ ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ _)]
  refine sup_le le_rfl (le_trans (le_inf (inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le))
    ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans ?_)) H)
  exact (sup_inf_assoc_of_le _ inf_le_left).le.trans
    (sup_le (le_sup_of_le_right (inf_comm _ _).le) le_sup_left)

end gaussian_convexity_structure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
