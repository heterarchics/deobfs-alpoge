module
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_approximation
public import Proofs.bounded_coefficient_cond
public import Proofs.entropy_distance_bounds
public import Proofs.cone_mollifier_construction
public import Proofs.exceptional_set_density_sieve
public import Proofs.normed_cone_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem base_case_base_case_and_polynomial_bound (n : ℕ) : decreasing_truncated_sequence_prop n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem monotone_additive_combinatorics_sieve_4 {A B : saturation_set → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

theorem independent_family_composition {τ : Type} [Fintype τ] [DecidableEq τ] {m : ℕ} [NeZero m] {i : τ → σ}
    (hi : Function.Injective i) {E : σ → saturation_set → ZMod m} (hE : proper_analytic_action_data fun o α => E α o) :
    proper_analytic_action_data fun o β => E (i β) o := by
  let f : (σ → ZMod m) →+ (τ → ZMod m) :=
    { toFun := fun x β => x (i β), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨Function.extend i y 0, funext fun β => hi.extend_apply y 0 β⟩
  exact hE.comp (surjective_add_hom_is_measurable f hf)

theorem componentwise {m : ℕ} [NeZero m] {E : σ → saturation_set → ZMod m} (hE : proper_analytic_action_data fun o α => E α o) (α : σ) :
    proper_analytic_action_data (E α) :=
  (indep_pi_iff.mp hE).1 α

theorem equals_cast_hom {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (x : ZMod ((P : ℕ) ^ n)) :
    truncated_composition_in_kernel (P : ℕ) j x = ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]; rfl

theorem of_integer_cast {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (z : ℤ) :
    truncated_composition_in_kernel (P : ℕ) j ((z : ZMod ((P : ℕ) ^ n))) = (z : ZMod ((P : ℕ) ^ j)) := by
  rw [equals_cast_hom hjn, map_intCast]

theorem zmod_reduction_preserves_property {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)}
    (hE : proper_analytic_action_data fun o α => E α o) : proper_analytic_action_data fun o α => truncated_composition_in_kernel (P : ℕ) j (E α o) := by
  let g := ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j))
  let f : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ j)) :=
    { toFun := fun x α => g (x α), map_zero' := by ext; simp, map_add' := fun _ _ => by ext; simp }
  have hf : Function.Surjective f := fun y =>
    ⟨fun α => (ZMod.ringHom_surjective g (y α)).choose,
      funext fun α => (ZMod.ringHom_surjective g (y α)).choose_spec⟩
  have := hE.comp (surjective_add_hom_is_measurable f hf)
  have e : (fun o α => truncated_composition_in_kernel (P : ℕ) j (E α o)) = f ∘ fun o α => E α o := by
    funext o α; exact equals_cast_hom hjn _
  rw [e]; exact this

theorem valid_modular_assignment.truncated_composition_in_kernel {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ} {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)}
    {V : σ → saturation_set → ℤ} (h : valid_modular_assignment t E V) : valid_modular_assignment t (fun α o => truncated_composition_in_kernel (P : ℕ) j (E α o)) V := by
  refine ⟨zmod_reduction_preserves_property hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine monotone_additive_combinatorics_sieve_4 fun o hA hB => hA ?_
  simp only [real_span_lie] at hB ⊢
  rw [hB]; exact of_integer_cast hjn _

theorem main_construction_data_additive_combinatorics_sieve.restriction_truncation_compatibility (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, decreasing_truncated_sequence_prop j (a α)) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun o α => E α o) :
    w.cone_module_from_family P n a E = w.cone_module_from_family P j a (fun α o => truncated_composition_in_kernel (P : ℕ) j (E α o)) := by
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family
  congr 1
  funext α
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
  split_ifs with h
  · exact congrArg _ (Cone.cone_level_compatibility (w.sys P h) (ha α) hjn (componentwise hE α)).2
  · rfl

end additive_combinatorics_sieve
