module

public import Proofs.lattice_hom_norm_duality
import Proofs.lattice_distance_bracketing

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure gaussian_space_structure (r : finite_gen_and_algebraic_trivial E E) : Prop where
  commutation_preserves_relation : r.good_shift_structure
  gaussian_space_structure_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ)
    (ξ index_map_x : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • index_map_x, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) * (r.N b (fun o => o.elim ⟨index_map_x, β'⟩ a) m : ℝ) ^ θ
  gaussian_matrix_prop : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) * (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.one_2 ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

namespace gaussian_space_structure
variable {r : finite_gen_and_algebraic_trivial E E} (h : gaussian_space_structure r) (ρ : relation_data_indexed_norm_entropy_fiber r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem swap_2 : gaussian_space_structure r.swap_2 where
  commutation_preserves_relation := h.commutation_preserves_relation.swap_2
  gaussian_space_structure_2 b a m ξ index_map_x β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.int_neg_primrec ∘ fun o => o.elim t a) = fun o : Option _ => o.elim t.int_neg_primrec (Tag.int_neg_primrec ∘ a) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.gaussian_matrix_prop (Tag.int_neg_primrec ∘ a) (Tag.int_neg_primrec ∘ b) m.transpose ξ index_map_x (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, e]
    exact this
  gaussian_matrix_prop b a m ξ index_map_x β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.int_neg_primrec ∘ fun o => o.elim t b) = fun o : Option _ => o.elim t.int_neg_primrec (Tag.int_neg_primrec ∘ b) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.gaussian_space_structure_2 (Tag.int_neg_primrec ∘ a) (Tag.int_neg_primrec ∘ b) m.transpose ξ index_map_x (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, e]
    exact this
  pair ξ ζ := by
    rw [norm_sub_rev, ← h.pair, norm_structure_indexed_norm_entropy_fiber.one_2, norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, Matrix.transpose_one]
    simp only [norm_structure_indexed_norm_entropy_fiber.one_2, Function.comp_def, Tag.int_neg_primrec, neg_zero]

theorem exp_formula (ξ ζ : E) (c d : ℝ) : r.one_2 ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have hc := h.commutation_preserves_relation.col (fun _ : Unit => (⟨ζ, d⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 c
  have hr := h.commutation_preserves_relation.row (fun _ : Unit => (⟨ζ, 0⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [norm_structure_indexed_norm_entropy_fiber.one_2, hc, hr, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h.pair, mul_assoc]
  rfl

theorem convex_combo_upper_bound (ξ index_map_x : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • index_map_x, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨index_map_x, c'⟩ ⊔ ρ.low b := by
  let a : Fin 2 → Tag E := ![⟨ξ, c⟩, ⟨index_map_x, c'⟩]
  have hN : r.ones_matrix b (fun o : Option (Fin 2) => o.elim _ a) ≤
      r.ones_matrix b (fun o : Option (Fin 2) => o.elim (a 0) a) ^ (1 - θ) *
        r.ones_matrix b (fun o : Option (Fin 2) => o.elim (a 1) a) ^ θ := h.gaussian_space_structure_2 b a (fun _ _ => 1) ξ index_map_x c c' θ hθ
  rw [lattice_distance_bracketing.option_elim_invariance_high ρ, lattice_distance_bracketing.option_elim_invariance_high ρ, ← Real.rpow_add' (lattice_distance_bracketing.nonneg_lattice_distance_bracketing_2 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.rel_high_low_eq, ← ρ.rel_high_low_eq, lattice_distance_bracketing.high_option_elim_is_sup] at hrel
  rw [← lattice_distance_bracketing.high_pair_is_sup]
  exact (lattice_distance_bracketing.sub_unit_instance_lattice_distance_bracketing ρ.M).rel_bound_implies_le_sup hrel ((ρ.rel_high_low_eq _ _).trans_ne ENNReal.ofReal_ne_top)

theorem convex_combo_lower_bound (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤ ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  let b : Fin 2 → Tag E := ![⟨ζ, d⟩, ⟨ζ', d'⟩]
  have hN : r.ones_matrix (fun o : Option (Fin 2) => o.elim _ b) a ≤
      r.ones_matrix (fun o : Option (Fin 2) => o.elim (b 0) b) a ^ (1 - θ) *
        r.ones_matrix (fun o : Option (Fin 2) => o.elim (b 1) b) a ^ θ := h.gaussian_matrix_prop b a (fun _ _ => 1) ζ ζ' d d' θ hθ
  rw [lattice_distance_bracketing.option_elim_invariance_low ρ, lattice_distance_bracketing.option_elim_invariance_low ρ, ← Real.rpow_add' (lattice_distance_bracketing.nonneg_lattice_distance_bracketing_2 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.rel_high_low_eq, ← ρ.rel_high_low_eq, lattice_distance_bracketing.low_option_elim_is_inf] at hrel
  rw [← lattice_distance_bracketing.low_pair_is_inf]
  exact (lattice_distance_bracketing.sub_unit_instance_lattice_distance_bracketing ρ.M).global_map.rel_bound_implies_le_sup (A := OrderDual.toDual _) (B := OrderDual.toDual (ρ.low b))
    (C := OrderDual.toDual (ρ.high a)) hrel ((ρ.rel_high_low_eq a b).trans_ne ENNReal.ofReal_ne_top)

private def sub_instance_construction : lattice_distance_bracketing.semimetric_lattice_structure E (ρ.Sub Unit) where
  __ := lattice_distance_bracketing.sub_unit_instance_lattice_distance_bracketing ρ.M
  U := ρ.U
  K := ρ.K
  monotone_map_x := ρ.monotone_map_x
  h_monotone_2 := ρ.h_monotone_2
  pair ξ ζ c d := (ρ.rel_U_K_eq _ _).trans (by rw [h.exp_formula])
  convex_combo_upper_bound ξ index_map_x c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.convex_combo_upper_bound ρ ξ index_map_x c c' hθ b
  convex_combo_lower_bound ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.convex_combo_lower_bound ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := lattice_distance_bracketing.rel_high_tag_up_scales_by_exp_c h.commutation_preserves_relation ρ c (fun _ : Unit => u) b
    simp only [relation_data_indexed_norm_entropy_fiber.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    lattice_distance_bracketing.rel_transfer_under_low_bound (lattice_distance_bracketing.pull_tag_shift_scales_by_one h.commutation_preserves_relation c) ρ (ρ.pull (lattice_distance_bracketing.tag_shift_monotone_lattice_distance_bracketing_2 E c) (lattice_distance_bracketing.tag_shift_monotone_lattice_distance_bracketing_2 E c)) u₀ u₁ u k b i hi

private def dual_instance_construction : lattice_distance_bracketing.semimetric_lattice_structure E (ρ.Sub Unit)ᵒᵈ where
  __ := (lattice_distance_bracketing.sub_unit_instance_lattice_distance_bracketing ρ.M).global_map
  U t := OrderDual.toDual (ρ.K t.int_neg_primrec)
  K t := OrderDual.toDual (ρ.U t.int_neg_primrec)
  monotone_map_x _ _ h := ρ.h_monotone_2 ⟨h.1.symm, neg_le_neg h.2⟩
  h_monotone_2 _ _ h := ρ.monotone_map_x ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.rel_U_K_eq _ _).trans (by rw [Tag.int_neg_primrec, Tag.int_neg_primrec, h.exp_formula, norm_sub_rev]; congr 2; ring)
  convex_combo_upper_bound ξ index_map_x c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.convex_combo_lower_bound ρ ξ index_map_x (-c) (-c') hθ (Tag.int_neg_primrec ∘ b)).trans (ρ.h_monotone_2 ⟨rfl, by simp only [Tag.int_neg_primrec]; linarith⟩)
  convex_combo_lower_bound ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.convex_combo_upper_bound ρ ζ ζ' (-d) (-d') hθ (Tag.int_neg_primrec ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := lattice_distance_bracketing.rel_low_tag_up_scales_by_exp_neg_c h.commutation_preserves_relation ρ (-c) (Tag.int_neg_primrec ∘ b) (fun _ : Unit => u.int_neg_primrec)
    simp only [relation_data_indexed_norm_entropy_fiber.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg, ← lattice_distance_bracketing.tag_up_neg_swap] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := lattice_distance_bracketing.rel_transfer_under_high_bound (lattice_distance_bracketing.pull_tag_shift_scales_by_one h.commutation_preserves_relation (-c)) ρ (ρ.pull (lattice_distance_bracketing.tag_shift_monotone_lattice_distance_bracketing_2 E (-c)) (lattice_distance_bracketing.tag_shift_monotone_lattice_distance_bracketing_2 E (-c)))
      u₀.int_neg_primrec u₁.int_neg_primrec u.int_neg_primrec k.int_neg_primrec (Tag.int_neg_primrec ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, lattice_distance_bracketing.tag_up_neg_swap]
    exact this

theorem tendsto_pair_approximation (ξ index_map_x : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨index_map_x, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨index_map_x, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • index_map_x, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (h.sub_instance_construction ρ).convex_tendsto_zero ξ index_map_x c c' hθ ⟨_, _, b, rfl⟩

theorem upper_triangle_inequality (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (h.sub_instance_construction ρ).split ξ e c β ⟨_, _, b, rfl⟩

theorem lower_triangle_inequality (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤ ρ.K ⟨ζ, d⟩ := by
  have hS : lattice_distance_bracketing.bounded_height_and_action_data (h.dual_instance_construction ρ).K (OrderDual.toDual (ρ.high a)) :=
    ⟨_, _, Tag.int_neg_primrec ∘ a, congrArg (fun a => OrderDual.toDual (ρ.high a)) (funext fun i => Tag.ext rfl (neg_neg _).symm)⟩
  have key : (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ + e, -(-d - -β)⟩ ⊓ ρ.high a) ⊓
      (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ - e, -(-d + -β)⟩ ⊓ ρ.high a) ≤ ρ.K ⟨ζ, - -d⟩ :=
    (h.dual_instance_construction ρ).split ζ e (-d) (-β) hS
  rw [neg_neg, (by ring : -(-d - -β) = d - β), (by ring : -(-d + -β) = d + β)] at key
  rw [sup_comm (_ ⊓ ρ.K ⟨ζ + e, d - β⟩), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_rfl (le_trans (le_inf ?_ ?_) key)
  · exact inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le)
  · rw [sup_comm (ρ.K ⟨ζ, d⟩ ⊓ _), inf_comm (ρ.K ⟨ζ - e, d + β⟩), ← sup_inf_assoc_of_le _ inf_le_left]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)

end gaussian_space_structure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
