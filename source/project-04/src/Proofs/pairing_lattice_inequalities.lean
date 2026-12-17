module

public import Proofs.gaussian_softplus_expectation
public import Proofs.submodule_rel_tendsto

@[expose] public section

open Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.tagged_relation_lattice
open ProbabilityTheory MeasureTheory

section lattice
variable {L : Type*} [Lattice L] [IsModularLattice L] {U V K T : L}

theorem lattice_inequality_distrib : (U ⊔ K ⊓ T) ⊓ T ≤ U ⊓ T ⊔ K := by
  rw [sup_comm U, sup_inf_assoc_of_le U inf_le_right, sup_comm]
  exact sup_le_sup_left inf_le_left _

theorem lattice_inequality_with_hypothesis_tagged_relation_lattice_2 (h : K ⊓ (U ⊔ V) ≤ T) : (U ⊔ K) ⊓ (V ⊓ T ⊔ K) ≤ U ⊓ T ⊔ K := by
  rw [inf_comm, sup_comm (V ⊓ T), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_sup_right (le_trans (le_inf ?_ (inf_le_left.trans inf_le_right)) lattice_inequality_distrib)
  calc V ⊓ T ⊓ (U ⊔ K) ≤ (U ⊔ K) ⊓ (U ⊔ V) := le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans le_sup_right))
    _ = U ⊔ K ⊓ (U ⊔ V) := sup_inf_assoc_of_le K le_sup_left
    _ ≤ U ⊔ K ⊓ T := sup_le_sup_left (le_inf inf_le_left h) U
end lattice

section len
variable (M : distance_structure_entropy_decomposition_determinant.{0} ℚ) {X Y K T : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit}

theorem relation_subtraction_inequality (hK : K ≤ X) (hX : X ≤ Y) {s t : ℝ} (hY : M.rel Y K ≤ ENNReal.ofReal s) (ht : 0 ≤ t)
    (hX' : M.rel X K = ENNReal.ofReal t) : M.rel Y X ≤ ENNReal.ofReal (s - t) := by
  rw [M.rel_add hK hX, hX'] at hY
  rw [ENNReal.ofReal_sub _ ht]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hY

theorem rel_meet_decomposition_tagged_relation_lattice_2 (h : K ⊓ X ≤ T) : M.rel X K = M.rel X T + M.rel (X ⊓ T) K := by
  have trace : M.rel (X ⊓ T) (X ⊓ K) = M.rel (X ⊓ T) K :=
    M.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_eq_left.2 inf_le_left])
  rw [← M.rel_inf_eq_rel X K, M.rel_add (B := X ⊓ T) (le_inf inf_le_left ((inf_comm X K).le.trans h)) inf_le_left, M.rel_inf_eq_rel,
    trace]
end len

theorem pairing_nonneg {C R : Type} (r : finite_gen_and_algebraic_trivial C R) (τ : Tag R) (u : Tag C) : 0 ≤ r.one_2 τ u := NNReal.coe_nonneg _

theorem pairing_exp_scaling {C R : Type} {r : finite_gen_and_algebraic_trivial C R} (hs : r.good_shift_structure) (τ : R) (u : C) (c d : ℝ) :
    r.one_2 ⟨τ, d⟩ ⟨u, c⟩ = Real.exp (c - d) * r.one_2 ⟨τ, 0⟩ ⟨u, 0⟩ := by
  have hc := hs.col (fun _ : Unit => (⟨τ, d⟩ : Tag R)) (fun _ : Unit => (⟨u, 0⟩ : Tag C)) 1 c
  have hr := hs.row (fun _ : Unit => (⟨τ, 0⟩ : Tag R)) (fun _ : Unit => (⟨u, 0⟩ : Tag C)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [norm_structure_indexed_norm_entropy_fiber.one_2, hc, hr, sub_eq_add_neg, Real.exp_add, mul_assoc]
  rfl

theorem pairing_decay_convergence {C R : Type} {r : finite_gen_and_algebraic_trivial C R} (ρ : relation_data_indexed_norm_entropy_fiber r) {u : ℝ → Tag C} {τ : ℝ → Tag R} {c δ : ℝ}
    (hδ : 0 < δ) (h : ∀ y ≥ (0 : ℝ), r.one_2 (τ y) (u y) ≤ Real.exp (c - y * δ)) :
    ρ.M.witt_congruence_pair atTop (fun y => ρ.U (u y)) fun y => ρ.K (τ y) := by
  have lim : Tendsto (fun y : ℝ => c - y * δ) atTop atBot :=
    tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ))
  refine .rel_tendsto_zero_of_domination (by simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp lim))
    ((eventually_ge_atTop 0).mono fun y hy => ?_)
  rw [ρ.rel_U_K_eq]
  exact ENNReal.ofReal_le_ofReal (h y hy)

theorem nonneg_tagged_relation_lattice_2 (σ b : ℝ) : 0 ≤ gaussian_tail_probability_indexed_norm_entropy_fiber σ b := measureReal_nonneg

theorem right_continuous_2 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (gaussian_tail_probability_indexed_norm_entropy_fiber σ) (𝓝[>] b) (𝓝 (gaussian_tail_probability_indexed_norm_entropy_fiber σ b)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have tail : ∀ b, gaussian_tail_probability_indexed_norm_entropy_fiber σ b = 1 - cdf (gaussianReal 0 1) (b / σ) := fun b => by
    have e : {z | b ≤ σ * z} = (Iio (b / σ))ᶜ := by
      ext z
      simp [div_le_iff₀' hσ]
    rw [gaussian_tail_probability_indexed_norm_entropy_fiber, e, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]
  have right : ContinuousWithinAt (fun x => cdf (gaussianReal 0 1) (x / σ)) (Ioi b) b :=
    ((cdf (gaussianReal 0 1)).right_continuous (b / σ)).comp (f := fun x => x / σ) (by fun_prop)
      fun x hx => div_le_div_of_nonneg_right (le_of_lt hx) hσ.le
  simp only [funext tail]
  exact right.tendsto.const_sub 1

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.tagged_relation_lattice
