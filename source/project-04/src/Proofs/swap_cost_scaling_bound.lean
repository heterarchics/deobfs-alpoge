import Proofs.sieve_approximation_implications

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.swap_cost_scaling_implications
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

theorem prop_a_implies_b_implies_f : axioms_hypotheses_imply_swap_cost_bound := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_destructure_2, h_v_last, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_approx_monotone, hAnd, -, -, -, -, h_smooth_coprime, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m α γ β χ T kernel_nonzero hβ hT h_pos_zero_two
  have h_nonneg_product_7 := h_smooth_coprime S β T hβ (by simpa [Int.cast_abs] using hT)
  constructor
  · intro h
    refine h_approx_monotone S _ _ _ _ (hAnd S m (2 * T) _ _ h h_nonneg_product_7) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E' h_k_exists_2
    obtain ⟨E, hE, rfl⟩ := h_v_last ((P : ℕ) ^ n) Z E' p α γ β χ kernel_nonzero hu h_k_exists_2
    show dist (A.res_functorial_map P y) (S.ζ P _ a) ≤ e
    rw [(S.weighted_sum_is_homomorphism P hP).upper_unipotent_3x3 E a α γ (β : ZMod ((P : ℕ) ^ n)) (χ : ZMod ((P : ℕ) ^ n)) kernel_nonzero hu hE.1 h_pos_zero_two]
    exact h1 E hE
  · intro h
    refine h_approx_monotone S _ _ _ _ (hAnd S m (2 * T) _ _ h h_nonneg_product_7) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E hE
    have h2 : dist (A.res_functorial_map P y) (S.ζ P _ a) ≤ e := h1 _ (h_destructure_2 ((P : ℕ) ^ n) Z E p α γ β χ hE kernel_nonzero hu)
    rwa [(S.weighted_sum_is_homomorphism P hP).upper_unipotent_3x3 E a α γ (β : ZMod ((P : ℕ) ^ n)) (χ : ZMod ((P : ℕ) ^ n)) kernel_nonzero hu hE.1 h_pos_zero_two] at h2

theorem prop_a_implies_b_implies_g : axioms_hypotheses_imply_scaling_preservation := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_homogeneous_in_ideal_2, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_approx_monotone, hAnd, -, -, -, -, h_smooth_coprime, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have h_nonneg_product_7 := h_smooth_coprime S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine h_approx_monotone S _ _ _ _ (hAnd S m (2 * T) _ _ h h_nonneg_product_7) le_rfl ?_
  rintro P hP ⟨h1, -, hu⟩ E' h_k_exists_2
  have hu' : ∀ α, IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) := fun α =>
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod ((P : ℕ) ^ n)))
      (Finset.dvd_prod_of_mem β (Finset.mem_univ α))) hu
  let u : σ → (ZMod ((P : ℕ) ^ n))ˣ := fun α => (hu' α).unit
  have hu1 : ∀ α, ((u α : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) = ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    fun α => (hu' α).unit_spec
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * v α
      map_zero' := by funext α; simp
      map_add' := by intro v w; funext α; simp [mul_add] }
  have hsurj : Function.Surjective Φ := by
    intro w
    refine ⟨fun α => (u α : ZMod ((P : ℕ) ^ n)) * w α, ?_⟩
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * ((u α : ZMod ((P : ℕ) ^ n)) * w α) = w α
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hcomp : ∀ ω, Φ (fun α => (((fun α ω => β α * Z α ω) α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((Z α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * (((β α * Z α ω : ℤ)) : ZMod ((P : ℕ) ^ n)) = _
    rw [Int.cast_mul, ← hu1 α, ← mul_assoc, Units.inv_mul, one_mul]
  have hE := h_homogeneous_in_ideal_2 ((P : ℕ) ^ n) (fun α ω => β α * Z α ω) E' p Z Φ h_k_exists_2 hsurj hcomp
  have q_exists : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' := by
    funext α ω
    show (u α : ZMod ((P : ℕ) ^ n)) * ((((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * E' α ω) = E' α ω
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h2 := S.unit P hP (fun α ω => Φ (fun α' => E' α' ω) α) a u hE.1
  rw [q_exists] at h2
  show dist (A.res_functorial_map P y) (S.ζ P E' a) ≤ e
  rw [h2]
  exact h1 _ hE

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.swap_cost_scaling_implications
