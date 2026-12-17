import Proofs.equiv_polynomial_axioms
import Proofs.abs_value_log_height

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial derivation_frame_existence.primcodable_structure

theorem residue_ring_homomorphism.val {K ι : Type} [Field K] [Fintype ι] {b : ℕ} {y : ι → K} {t : K} (h : derivation_frame_existence.primcodable_structure.Val b y t) (v : AbsoluteValue K ℝ) :
    v t ≤ ((Fintype.card ι + 1) ^ b * b : ℕ) * (∏ a, max (v (y a)) 1) ^ b ∧ (IsNonarchimedean v → v t ≤ (∏ a, max (v (y a)) 1) ^ b) := by
  classical
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := h
  have e : aeval y (over_implies a) = ∑ w, (a w : K) * ∏ j, (w j).elim 1 y := by
    have u : ∀ o : Option ι, aeval y (o.elim 1 X : MvPolynomial ι ℤ) = o.elim 1 y := fun o => by cases o <;> simp
    simp only [over_implies, map_sum, map_mul, map_prod, eq_intCast, map_intCast, u]
  have o : ∀ s : Finset ι, 1 ≤ ∏ a ∈ s, max (v (y a)) 1 := fun s => Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => le_max_right _ _
  have m : ∀ w : Fin b → Option ι, v (∏ j, (w j).elim 1 y) ≤ (∏ a, max (v (y a)) 1) ^ b := fun w => by
    rw [map_prod, ← Fin.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => ?_
    cases w j with
    | none => exact v.map_one.trans_le (o _)
    | some i =>
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact (le_max_left _ 1).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (o _))
  rw [e]
  refine ⟨(derivation_frame_existence.primcodable_structure.product_ideal_membership_ideal_membership_bounds.galois_sum_norm_bound v a ha _ m).trans_eq ?_, fun n => derivation_frame_existence.primcodable_structure.product_ideal_membership_ideal_membership_bounds.valuation_bound_unit n a (pow_nonneg (zero_le_one.trans (o _)) b) _ m⟩
  simp [mul_assoc]

theorem implication_chain_main_implication_chain_5_3 : auxiliary_data_spectral_sl2_analytic → environment_bundle → number_field_height_bound_main_implication_chain_5 := fun _ e => by
  refine ⟨fun σ => (σ + 1) ^ σ * σ, ((e.closure_under_arithmetic_2 (fun σ => (σ + 1) ^ σ) id).2 ((e.closure_under_arithmetic_2 Nat.succ id).2 .succ .id).2.2.1 .id).2.1, ?_⟩
  rintro σ k T K _ _ y x l ⟨s, s0, p, q⟩
  have c1 : (Fintype.card (Fin T) + 1) ^ k * k ≤ (σ + 1) ^ σ * σ := by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))) (by omega)
  have c2 : k ≤ (σ + 1) ^ σ * σ := (Nat.le_mul_of_pos_left k (by positivity)).trans c1
  beta_reduce
  generalize (σ + 1) ^ σ * σ = c at c1 c2 ⊢
  have m : ∀ v : AbsoluteValue K ℝ, v s * max (v x) 1 = max (v (s * x)) (v s) := fun v => by rw [mul_max_of_nonneg _ _ (v.nonneg s), mul_one, map_mul]
  have := derivation_frame_existence.primcodable_structure.product_ideal_membership_ideal_membership_bounds.advance_and_pair (u := x) y k c s0 (fun v => (m v).trans_le ((max_le (residue_ring_homomorphism.val q v).1 (residue_ring_homomorphism.val p v).1).trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.2 c1).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) (by positivity))))
    fun v n => (m v).trans_le (max_le ((residue_ring_homomorphism.val q v).2 n) ((residue_ring_homomorphism.val p v).2 n))
  rw [NumberField.totalWeight_eq_finrank] at this
  have t := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 c2) (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Height.zero_le_logHeight₁ (y i))
  linarith
end ideal_saturation_main_theorems.E
