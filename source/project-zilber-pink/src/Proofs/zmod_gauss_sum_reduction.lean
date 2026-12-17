module

public import Proofs.splitting_homomorphism_independence

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (equals_cast_hom reduction_eq_iff_dvd le_implies_shift_invariance)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {i j n : ℕ}

def zmod_reduction_hom_lift_interpolation_and_zmod_reduction_3 (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (truncated_composition_in_kernel p j) (reduction_additive h)

theorem zmod_reduction_surjective_lift_interpolation_and_zmod_reduction_3 (h : j ≤ n) : Function.Surjective (zmod_reduction_hom_lift_interpolation_and_zmod_reduction_3 (p := p) h) := fun y =>
  (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))) y).imp
    fun x hx => (equals_cast_hom h x).trans hx

theorem zmod_reduction_kernel_characterization_lift_interpolation_and_zmod_reduction_3 (h : j ≤ n) (x : ZMod (p ^ n)) :
    zmod_reduction_hom_lift_interpolation_and_zmod_reduction_3 h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (zmod_reduction_hom_lift_interpolation_and_zmod_reduction_3 (p := p) h)]; exact (reduction_eq_iff_dvd h x 0).trans (by rw [sub_zero])

theorem zmod_reduction_nat_cast_lift_interpolation_and_zmod_reduction_3 (h : j ≤ n) (m : ℕ) : truncated_composition_in_kernel p j (m : ZMod (p ^ n)) = m := by
  rw [equals_cast_hom h, map_natCast]

variable {E E' : saturation_set → ZMod (p ^ n)}

theorem zmod_reduction_preserves_property (h : j ≤ n) (hE : proper_analytic_action_data E) : proper_analytic_action_data (truncated_composition_in_kernel p j ∘ E) := hE.comp (reduction_injective_probabilistic_independence_bounds h)

theorem zmod_reduction_pair_property (h : i ≤ n) (h' : j ≤ n) (hE : proper_analytic_action_data (pair_height_add E E')) :
    proper_analytic_action_data (pair_height_add (truncated_composition_in_kernel p i ∘ E) (truncated_composition_in_kernel p j ∘ E')) := by
  obtain ⟨h1, h2, h3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h1.comp (reduction_injective_probabilistic_independence_bounds h), h2.comp (reduction_injective_probabilistic_independence_bounds h'),
    h3.mono (fun _ _ e => congrArg (truncated_composition_in_kernel p i) e) fun _ _ e => congrArg (truncated_composition_in_kernel p j) e⟩

theorem zmod_reduction_additive_lift_interpolation_and_zmod_reduction_3 (h : j ≤ n) (E E' : saturation_set → ZMod (p ^ n)) :
    (truncated_composition_in_kernel p j ∘ fun ω => E ω + E' ω) = fun ω => (truncated_composition_in_kernel p j ∘ E) ω + (truncated_composition_in_kernel p j ∘ E') ω :=
  funext fun _ => reduction_additive h _ _

theorem zmod_reduction_scaled_additive (h : j ≤ n) (E E' : saturation_set → ZMod (p ^ n)) :
    (truncated_composition_in_kernel p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (truncated_composition_in_kernel p j ∘ E) ω + (p : ZMod (p ^ j)) * (truncated_composition_in_kernel p j ∘ E') ω := by
  funext ω; simp [reduction_additive h, residue_map_multiplicative_valuation_subring_residue_4 h, zmod_reduction_nat_cast_lift_interpolation_and_zmod_reduction_3 h]

variable {x y : divisibility_structure W j}

theorem up_lift_composition_lemma (h : i ≤ j) (h' : j ≤ n) (x : divisibility_structure W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => reduction_transitive_probabilistic_independence_bounds h h' _)

theorem up_congruence_preservation (h : j ≤ n) (x : divisibility_structure W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) :
    x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (reduction_eq_iff_dvd h _ _).2 (e ω))

theorem up_preserves_property_lift_interpolation_and_zmod_reduction_3 (h : j ≤ n) (hx : eqv_and_measurable_structure x) : eqv_and_measurable_structure (x.up n) :=
  ⟨hx.eqv.comp (reduction_injective_probabilistic_independence_bounds h), fun _ hE => hx.valid_implies_well_formed _ (zmod_reduction_preserves_property h hE)⟩

theorem monotonicity_of_up_lift (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  simp only [divisibility_structure.up]; rw [zmod_reduction_additive_lift_interpolation_and_zmod_reduction_3 h]; exact le _ _ (zmod_reduction_pair_property h h hE)

theorem up_preserves_unit_scaling_invariance_lift_interpolation_and_zmod_reduction_3 (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, proper_analytic_action_data E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : proper_analytic_action_data E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨u, hu⟩ := reduction_preserves_units h β.isUnit
  simp only [divisibility_structure.up]; rw [← hx u _ (zmod_reduction_preserves_property h hE)]
  exact congrArg x (funext fun _ => by simp [residue_map_multiplicative_valuation_subring_residue_4 h, hu])

theorem up_preserves_additive_shift_invariance (h : j ≤ n)
    (hx : ∀ L L', proper_analytic_action_data (pair_height_add L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L')
    (hE : proper_analytic_action_data (pair_height_add E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  simp only [divisibility_structure.up]; rw [zmod_reduction_scaled_additive h]; exact hx _ _ (zmod_reduction_pair_property h h hE)

theorem up_commutes_with_pairing_lift_interpolation_and_zmod_reduction (h : j ≤ n) (x y : divisibility_structure W j) (E₁ E₂ : saturation_set → ZMod (p ^ n)) :
    scaled_ker_projection (x.up n) (y.up n) E₁ E₂ = scaled_ker_projection x y (truncated_composition_in_kernel p j ∘ E₁) (truncated_composition_in_kernel p j ∘ E₂) := by
  funext s
  cases s <;> simp only [scaled_ker_projection, one_point_linear_combo, one_point_swap_combo, divisibility_structure.up]
  congr 2; funext ω; simp only [Function.comp_apply, reduction_additive h, residue_map_multiplicative_valuation_subring_residue_4 h, zmod_reduction_nat_cast_lift_interpolation_and_zmod_reduction_3 h]

variable [W.IsDense]

theorem up_preserves_scaled_bound (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • gamma_condition W E) :
    Le (x.up n) fun E => ϱ • gamma_condition W E := fun E E' hE => by
  obtain ⟨h1, -, h3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  simp only [divisibility_structure.up]; rw [zmod_reduction_additive_lift_interpolation_and_zmod_reduction_3 h]
  exact le_implies_shift_invariance hx le (h1.comp (reduction_injective_probabilistic_independence_bounds h))
    (h3.mono (fun _ _ e => congrArg (truncated_composition_in_kernel p j) e) fun _ _ e => e) (truncated_composition_in_kernel p j)

theorem up_preserves_canonical_bound (h : j ≤ n) (hx : Eqv x) (le : Le x (gamma_condition W)) : Le (x.up n) (gamma_condition W) := by
  simpa using up_preserves_scaled_bound h hx (ϱ := 1) (by simpa using le)

theorem up_commutes_with_seminorm (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : proper_analytic_action_data E) :
    meet_ladder W c (y.up n) E = meet_ladder W c y (truncated_composition_in_kernel p j ∘ E) :=
  equivalence_invariance_under_composition (φ := zmod_reduction_hom_lift_interpolation_and_zmod_reduction_3 h) (zmod_reduction_surjective_lift_interpolation_and_zmod_reduction_3 h) hy c hE

theorem up_additive_shift_bound {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j}
    (hG : good_function_structure_probabilistic_independence_bounds D η l j G) (hn : j + 1 ≤ n) {c ϱ : ℝ≥0} (h_kernel_cond : c ≤ ϱ) (hE : proper_analytic_action_data (pair_height_add E E')) :
    preserves_truncation E (c • gamma_condition W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (lift_one_plus G).up n E := by
  have hj := Nat.le_of_succ_le hn
  refine (distributional_equality_under_map (φ := zmod_reduction_hom_lift_interpolation_and_zmod_reduction_3 hn) (zmod_reduction_surjective_lift_interpolation_and_zmod_reduction_3 hn) (χ := zmod_reduction_hom_lift_interpolation_and_zmod_reduction_3 hj)
    (zmod_reduction_surjective_lift_interpolation_and_zmod_reduction_3 hj) (μ := AddMonoidHom.mulLeft (p : ZMod (p ^ n)))
    (fun x hx => (zmod_reduction_kernel_characterization_lift_interpolation_and_zmod_reduction_3 hn _).2 ?_) (fun y hy => ?_) hE c
    ((hG.Z_is_equivalence.eqv.smul ϱ).span_implies (zmod_reduction_preserves_property hj hE.snd))).trans ?_
  · rw [pow_succ']; exact mul_dvd_mul_left _ ((zmod_reduction_kernel_characterization_lift_interpolation_and_zmod_reduction_3 hj x).1 hx)
  · obtain ⟨k, hk⟩ := (zmod_reduction_kernel_characterization_lift_interpolation_and_zmod_reduction_3 hn y).1 hy
    exact ⟨_ * k, (zmod_reduction_kernel_characterization_lift_interpolation_and_zmod_reduction_3 hj _).2 (dvd_mul_right _ _), by simp [hk, pow_succ', mul_assoc]⟩
  · convert hG.lift_truncation_identity h h_kernel_cond (zmod_reduction_pair_property hn hj hE) using 5
    · rfl
    · funext ω
      show truncated_composition_in_kernel p (j + 1) (E ω + (p : ZMod (p ^ n)) * E' ω) = _
      rw [Function.comp_apply, Function.comp_apply, ← reduction_transitive_probabilistic_independence_bounds (Nat.le_succ j) hn (E' ω), up_eq_mul_p,
        reduction_additive hn, residue_map_multiplicative_valuation_subring_residue_4 hn, zmod_reduction_nat_cast_lift_interpolation_and_zmod_reduction_3 hn]
    · rfl

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation
