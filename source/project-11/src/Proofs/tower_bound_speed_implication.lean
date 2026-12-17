import Proofs.separation_variable_elimination
import Proofs.weight_growth_lift_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.speed_implication_prop
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial _root_.diophantine_approximation_height_bounds
open Fintype (card)

theorem mv_polynomial_coeff_zero_when_degree_exceeds_card {A S σ : Type} [CommRing A] [Fintype S] [Fintype σ] (c : S → σ → A)
    {α : σ →₀ ℕ} {p : σ}
    (h : card S < α p) : (∏ s, ∑ o, C (c s o) * X o : MvPolynomial σ A).coeff α = 0 := by
  have hom : (∏ s, ∑ o, C (c s o) * X o : MvPolynomial σ A).IsHomogeneous (∑ _s : S, 1) :=
    IsHomogeneous.prod _ _ _ fun s _ => IsHomogeneous.sum _ _ _ fun o _ =>
        (isHomogeneous_X A o).C_mul _
  refine hom.coeff_eq_zero fun e => ?_
  have := Finsupp.le_degree p α
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at e
  omega

theorem tower_bound_le_iterated_power_at_quartic (g : ℕ) : tower_bound_variable_elimination_step_group (2 * (g + 2) ^ 2 + 1) ≤ sub_fin_succ 2 ((g + 2) ^ 4) := by
  have hy : 4 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_left 2 g) 2
  rw [show (g + 2) ^ 4 = ((g + 2) ^ 2) ^ 2 by ring]
  generalize (g + 2) ^ 2 = y at hy
  have h₁ : y + 1 ≤ 2 ^ y := Nat.lt_two_pow_self
  have h₂ : 8 * (2 * y + 1 + 1) ≤ 2 ^ (y + 4) := by rw [pow_add]; omega
  have h₃ : y + 4 ≤ 2 ^ (y + 1) := by rw [pow_succ]; omega
  refine (Nat.pow_le_pow_left h₂ _).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_right _ h₃).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right two_pos (show _ ≤ y ^ 2 by nlinarith)

theorem sequence_selector_def {g d B : ℕ} (hd : d ≤ g) (hB : B = sub_fin_succ 2 ((g + 2) ^ 2)) :
    (d * d + 1 + 1) ^ d ^ d ≤ B ∧ d.factorial + 2 ≤ B ∧ d ^ d + 2 ≤ B ∧ (d ^ d) ^ 2 ≤ B ∧
        d * d + 1 ≤ B ∧
    4 + 3 * d ^ d + (2 + (d.factorial + 3) + 3 * d ^ d) * d ^ d ≤ B := by
  have hg : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have hn : d ^ d ≤ 2 ^ (g * g) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by omega) d).trans (Nat.pow_le_pow_right (by positivity) hd)
  have hf : d.factorial ≤ d ^ d := d.factorial_le_pow
  have h₀ : 0 < d ^ d := d.factorial_pos.trans_le hf
  have hs : d * d + 1 + 1 ≤ 2 ^ (4 * g + 4) := by
    have h₁ : 2 ^ (2 * g + 1) ≤ 2 ^ (4 * g + 4) := Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_succ, two_mul, pow_add] at h₁
    nlinarith [Nat.mul_le_mul hd hd, Nat.mul_le_mul hg hg]
  have hy : (d * d + 1 + 1) * d ^ d ≤ 2 ^ (g + 2) ^ 2 := by
    rw [show (g + 2) ^ 2 = 4 * g + 4 + g * g by ring, pow_add]
    exact Nat.mul_le_mul hs hn
  have b₁ : (d * d + 1 + 1) ^ d ^ d ≤ B := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d * d + 1 + 1)).le _).trans ?_
    rw [← pow_mul, hB]
    exact Nat.pow_le_pow_right two_pos hy
  have b₂ : 16 * (d ^ d * d ^ d) ≤ B := by
    have h₁ : 4 + (g * g + g * g) ≤ 2 ^ (g + 2) ^ 2 := by
      have h₂ : g * g + 1 ≤ 2 ^ (g * g) := Nat.lt_two_pow_self
      have h₃ : 2 ^ (g * g + 2) ≤ 2 ^ (g + 2) ^ 2 := Nat.pow_le_pow_right two_pos (by nlinarith)
      rw [pow_add] at h₃
      omega
    have h₂ : 2 ^ (4 + (g * g + g * g)) ≤ B := hB ▸ Nat.pow_le_pow_right two_pos h₁
    rw [pow_add, pow_add] at h₂
    exact (Nat.mul_le_mul_left 16 (Nat.mul_le_mul hn hn)).trans h₂
  have b₃ : d * d + 1 + 1 ≤ B := (Nat.le_self_pow h₀.ne' _).trans b₁
  refine ⟨b₁, ?_⟩
  generalize d ^ d = n at hf h₀ b₂
  have hnn : n ≤ n * n := Nat.le_mul_self n
  refine ⟨by omega, by omega, by nlinarith, by omega, ?_⟩
  nlinarith [Nat.mul_le_mul_right n hf]

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.speed_implication_prop

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial TrivSqZeroExt _root_.diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
  bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results speed_implication_prop
open Fintype (card)

theorem speed_implication_holds : speed_implication_prop := by
  intro f_is_additive restatement_of_main_property product separation vector cone_zero_set_characterization g d x hd hx
  have mono : ∀ {a b : ℕ} {P : MvPolynomial (Fin d) ℤ}, a ≤ b → main_estimates_and_descent a P → main_estimates_and_descent b P :=
      fun {a b P} =>
    (f_is_additive (Fin d) (Fin d) a b P P).1
  let y : Option (Fin d × Fin d) → MvPolynomial (Fin d) ℤ :=
      fun o => o.elim x fun index_map_fin2_to_fin7 => X index_map_fin2_to_fin7.1 - X index_map_fin2_to_fin7.2
  let x' : Option (Option (Fin d × Fin d)) → MvPolynomial (Fin d) ℤ := fun o => o.elim 1 y
  have hX : ∀ a : Fin d, main_estimates_and_descent 1 (X a : MvPolynomial (Fin d) ℤ) :=
      (f_is_additive (Fin d) (Fin d) 0 0 0 0).2.2.1
  have hx' : ∀ o, main_estimates_and_descent ((g + 2) ^ 2) (x' o) := by
    rintro (_ | _ | ⟨a, b⟩)
    · exact (f_is_additive (Fin d) (Fin d) _ 0 0 0).2.2.2.1 1 Nat.one_le_two_pow
    · exact hx
    · have := (f_is_additive (Fin d) (Fin d) 1 0 (X a) (-X b)).2.2.2.2.2.1 (hX a)
        ((f_is_additive (Fin d) (Fin d) 1 0 (X b) 0).2.2.2.2.1 (hX b))
      rw [← sub_eq_add_neg] at this
      exact mono (by nlinarith) this
  have hcard : card (Fin d → Fin d) = d ^ d := by simp
  obtain ⟨f, hfb, hfv⟩ := cone_zero_set_characterization ((g + 2) ^ 2) d _ x' (by simp; nlinarith [Nat.mul_le_mul hd hd]) hx'
  refine ⟨fun i => f (Finsupp.equivFunOnFinite.symm fun o => i o), fun i =>
      mono (speed_implication_prop.tower_bound_le_iterated_power_at_quartic g) (hfb _), ?_⟩
  obtain ⟨b₂, b₃, b₄, h_b3_prop, b₆, h_b6⟩ := speed_implication_prop.sequence_selector_def hd rfl
  generalize sub_fin_succ 2 ((g + 2) ^ 2) = B at b₂ b₃ b₄ h_b3_prop b₆ h_b6
  intro F _ w θ Λ z β r chain_from_atTop_convergence hz hΛ hf hr
  let ρ : Option (Fin d × Fin d) → F := fun o => o.elim r fun index_map_fin2_to_fin7 => (z index_map_fin2_to_fin7.1 - z index_map_fin2_to_fin7.2)⁻¹
  have key := minimal_poly_height_bounds.vandermonde_main_results.speed_condition.relation_descend vector chain_from_atTop_convergence (j := d.factorial + 3) hΛ
      (fun (s : Fin d → Fin d) p => ρ p * aeval (z ∘ s) (y p))
    (fun p => ρ p * edge_point z β (y p)) id (hcard ▸ b₄) (hcard ▸ h_b3_prop) (by simpa using b₆) ?_ ?_ ?_ none
  · rw [hcard] at key
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one chain_from_atTop_convergence.pos.le chain_from_atTop_convergence.le_one h_b6)
        (w.nonneg _)).trans key
  · rintro (_ | ⟨a, b⟩)
    · exact hr
    · by_cases hab : z a - z b = 0
      · simp [ρ, hab]
      · simp [ρ, y, hab]
  · intro s hs
    obtain ⟨a, b, hab⟩ := separation F w _ d θ z s chain_from_atTop_convergence b₃ hz hs
    refine ⟨some (a, b), hab.trans (le_of_eq ?_)⟩
    simp only [ρ, y, Option.elim_some, map_sub, aeval_X, Function.comp_apply, id_eq, mul_sub]
  · intro t M hM
    have hb := product F (Fin d → Fin d) _ w _ θ Λ (fun s o => aeval (z ∘ s) (x' o))
      (fun s o => edge_point (z ∘ s) (β ∘ s) (x' o))
      (fun o => o.elim (-∑ p, t p * (ρ p * aeval (z ∘ id) (y p))) fun p => t p * ρ p) M id chain_from_atTop_convergence
      (by simpa using b₂) hΛ (fun s => (w.nonneg _).trans (hM s).1) ?_ ?_ ?_
    · refine le_trans (le_of_eq ?_) hb
      congr 2
      · congr 1
        rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
        simp only [x', Option.elim_none, Option.elim_some, Function.comp_id]
        rw [show edge_point z β (1 : MvPolynomial (Fin d) ℤ) = 0 by simp [edge_point], zero_mul, zero_add]
        exact Finset.sum_congr rfl fun p _ => by ring
      · refine Finset.prod_congr rfl fun s _ => congrArg w ?_
        rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
        simp only [x', Option.elim_none, Option.elim_some, map_one, one_mul]
        rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
    · intro α
      by_cases hα : ∃ o, d ^ d < α o
      · obtain ⟨o, ho⟩ := hα
        rw [speed_implication_prop.mv_polynomial_coeff_zero_when_degree_exceeds_card _ (hcard ▸ ho)]
        simp
      have hα' : ∀ o, α o < d ^ d + 1 := fun o => Nat.lt_succ_of_le (not_lt.1 fun ho => hα ⟨o, ho⟩)
      have e : (∏ s : Fin d → Fin d, ∑ o, C (global_map (fun o => aeval (z ∘ s) (x' o))
          (fun o => edge_point (z ∘ s) (β ∘ s) (x' o)) o) * X o).coeff α =
          inl (aeval (fst_divisor_height z) (f α)) + inr (edge_point (fst_divisor_height z) (dual_product_coeff z β) (f α)) := by
        have monomial_weight : ∀ (y v : Fin d → F) (P : MvPolynomial (Fin d) ℤ),
            eval₂ (Int.castRingHom _) (global_map y v) P = inl (aeval y P) + inr (edge_point y v P) :=
                fun y v P =>
          (minimal_poly_height_bounds.vandermonde_main_results.speed_condition.aeval_eq_eval2_int _ _).symm.trans ((restatement_of_main_property F).1 _ y v P)
        have h₁ := hfv (DualNumber F) (global_map z β) α
        simp only [minimal_poly_height_bounds.vandermonde_main_results.speed_condition.aeval_eq_eval2_int] at h₁
        rw [← monomial_weight, ← (restatement_of_main_property F).2, h₁]
        refine congrArg (fun Q : MvPolynomial (Option (Option (Fin d × Fin d))) (DualNumber F) =>
            Q.coeff α) ?_
        refine Finset.prod_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
        exact congrArg (fun c => C c * X o) (monomial_weight (z ∘ s) (β ∘ s) (x' o)).symm
      rw [e]
      simpa using hf fun o => ⟨α o, hα' o⟩
    · rintro s (_ | p)
      · simp only [x', Option.elim_none, map_one, one_mul, AbsoluteValue.map_neg]
        exact (hM s).1
      · refine le_trans (le_of_eq (congrArg w ?_)) ((hM s).2 p)
        simp only [x', Option.elim_some]
        ring
    · rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
      simp only [x', Option.elim_none, Option.elim_some, map_one, one_mul]
      rw [neg_add_eq_zero]
      exact Finset.sum_congr rfl fun p _ => by ring

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
