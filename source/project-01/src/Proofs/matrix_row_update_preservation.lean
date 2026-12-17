import Proofs.solution_transfer_bound
import Proofs.entropy_modular_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.implication_chain_framework.approximation_transfer_3.update_preservation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.implication_chain_framework

theorem independence_add_left {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω) {α γ : σ} (kernel_nonzero : α ≠ γ) {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    proper_analytic_action_data fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (surj_hom_preserves_independence (eval_succ_ring_hom α γ b c) (update_hom_surjective kernel_nonzero hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [eval_succ_ring_hom]
  · simp [eval_succ_ring_hom, hδ]

theorem trivial_property_instance_update_preservation_bounds : prop_pmt_transfer_estimate := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn kernel_nonzero hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n)) ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [zmod_reduction_compatible hn] using hN) isUnit
    (by rw [zmod_reduction_compatible hn, zmod_reduction_compatible hn, div_mul_cancel₀ _ hp])
  simp only [zmod_reduction_compatible hn] at bound
  have hinj : Function.Injective fun v => embed_zmod_to_algebraic_closure (((N v : ℤ) : ZMod p)) := zmod_to_algebraic_closure_injective.comp hN
  have hu_prop : ∀ v, proper_analytic_action_data fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using independence_add_left hE kernel_nonzero isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := independence_add_left hE kernel_nonzero isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have eval_eq_equiv := eval_eq_of_equiv hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := embed_zmod_to_algebraic_closure (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := mackey_prime_characteristic (K := AlgebraicClosure (ZMod p)) p (fun v => embed_zmod_to_algebraic_closure (((N v : ℤ) : ZMod p))) z s with hh
  have realized_L_lipschitz := dist_and_weight_bound W.mass p hinj u z s
  have coordinate_norm_bound_cocycle_weight_and_analytic_approximation := dist_and_weight_bound W.mass p hinj z z s
  have aux_result : normed_smul_metric_space.hermitian_norm h ≤ k * normed_smul_metric_space.hermitian_norm (ζ E a) := coordinate_norm_bound_cocycle_weight_and_analytic_approximation.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => eval_eq_of_equiv hζ (hu_prop v) hE a, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have of_target : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (mackey_prime_characteristic (K := AlgebraicClosure (ZMod p)) p (fun v => embed_zmod_to_algebraic_closure (((N v : ℤ) : ZMod p))) u s) h
    linarith [realized_L_lipschitz.1]
  have inner_product_def : k * normed_smul_metric_space.hermitian_norm (ζ E a) ^ 2 -
      (top_val n κ (fun j => a (α, j)) - top_val n κ (fun j => a (γ, j)) + e) ≤
      normed_smul_metric_space.inner_product_def h (ζ (Function.update E α fun ω => ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have primrec_composition_preserves_relation := metric_energy_inequality hk aux_result eval_eq_equiv inner_product_def of_target
  refine ⟨primrec_composition_preserves_relation.1, primrec_composition_preserves_relation.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : normed_smul_metric_space.hermitian_norm h = dist h 0 := rfl
  linarith

end bounded_height_framework_2.E.implication_chain_framework.approximation_transfer_3.update_preservation_bounds
