import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain
import Proofs.real_place_product_def
import Proofs.log_space_weight_map

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem as_tsum_x (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (Y : InfinitePlace K → ℝ) : average_gap S w A Y = ∑' a : S, w a * real_place_product_times_gaussian A (a : K) Y := by
  unfold average_gap real_place_product_times_gaussian
  exact tsum_congr fun a => by ring

theorem unit_scaling_identity_mellin_transform_zeta (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    real_place_exp_product A y * real_place_product_times_gaussian A ((ε : K) * a) (fun v ↦ t * log_space_weight_exp y v) =
      real_place_product A ((ε : 𝓞 K) : K) * (real_place_exp_product A (y + logEmbedding K (Additive.ofMul ε)) *
        real_place_product_times_gaussian A a (fun v ↦ t * log_space_weight_exp (y + logEmbedding K (Additive.ofMul ε)) v)) := by
  have hε : (ε : K) ≠ 0 := coe_ne_zero ε
  have hpos : ∀ v : InfinitePlace K, 0 < v (ε : K) := fun v => pos_iff.mpr hε
  have hu : ∀ v, log_space_weight_exp (y + logEmbedding K (Additive.ofMul ε)) v =
      log_space_weight_exp y v * v (ε : K) ^ 2 := by
    intro v
    unfold log_space_weight_exp
    rw [log_map_unit_shift, Real.exp_add, two_mul, Real.exp_add, Real.exp_log (hpos v)]
    ring
  have hU : real_place_exp_product A (y + logEmbedding K (Additive.ofMul ε)) =
      real_place_exp_product A y * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold real_place_exp_product
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [log_map_unit_shift, add_div, Real.exp_add]
    congr 1
    rw [show 2 * Real.log (v.1 (ε : K)) / 2 = Real.log (v.1 (ε : K)) by ring,
      Real.exp_log (hpos v.1)]
  have bounded_dep_constant : (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) =
      real_place_product A ((ε : 𝓞 K) : K) * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold real_place_product
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs]
    unfold sign_as_complex
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring
  have H_product_rule : (∏ v ∈ A, ((embedding_of_isReal v.2 ((ε : K) * a) : ℝ) : ℂ)) =
      (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) *
        ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_mul]
    push_cast
    ring
  have exp_nilpotent_intertiner : (∑ v : InfinitePlace K, (v.mult : ℝ) * (t * log_space_weight_exp y v) * v ((ε : K) * a) ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) *
        (t * log_space_weight_exp (y + logEmbedding K (Additive.ofMul ε)) v) * v a ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hu, map_mul]
    ring
  unfold real_place_product_times_gaussian
  rw [exp_nilpotent_intertiner, H_product_rule, bounded_dep_constant, hU]
  ring

theorem unit_invariance_of (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    real_place_exp_product A (y + logEmbedding K (Additive.ofMul ε)) *
        average_gap (S : Set K) w A (fun v ↦ t * log_space_weight_exp (y + logEmbedding K (Additive.ofMul ε)) v) =
      real_place_exp_product A y * average_gap (S : Set K) w A (fun v ↦ t * log_space_weight_exp y v) := by
  have hmem : ∀ (u : (𝓞 K)ˣ) (a : K), a ∈ (S : Set K) → (u : K) * a ∈ (S : Set K) := by
    intro u a ha
    have h := Submodule.smul_mem (S : Submodule (𝓞 K) K) (u : 𝓞 K) ha
    rw [Algebra.smul_def] at h
    exact h
  have hinv : ∀ b : K, ((ε⁻¹ : (𝓞 K)ˣ) : K) * ((ε : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, inv_mul_cancel]
    simp
  have hinv' : ∀ b : K, (ε : K) * (((ε⁻¹ : (𝓞 K)ˣ) : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, mul_inv_cancel]
    simp
  let e : (S : Set K) ≃ (S : Set K) :=
    { toFun := fun a => ⟨(ε : K) * a, hmem ε a a.2⟩
      invFun := fun a => ⟨((ε⁻¹ : (𝓞 K)ˣ) : K) * a, hmem ε⁻¹ a a.2⟩
      left_inv := fun a => Subtype.ext (hinv a)
      right_inv := fun a => Subtype.ext (hinv' a) }
  rw [as_tsum_x, as_tsum_x,
    ← e.tsum_eq (fun a => w a * real_place_product_times_gaussian A (a : K) (fun v ↦ t * log_space_weight_exp y v)),
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change _ = real_place_exp_product A y * (w ((ε : K) * a) * real_place_product_times_gaussian A ((ε : K) * a) _)
  rw [mul_left_comm (real_place_exp_product A y), unit_scaling_identity_mellin_transform_zeta, ← mul_assoc (w _) (real_place_product _ _),
    hunit ε a a.2]
  ring

end mellin_transform_zeta

end invariant_function_structure
