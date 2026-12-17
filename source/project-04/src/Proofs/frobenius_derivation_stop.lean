import Proofs.derivation_frobenius_submodule

set_option autoImplicit false
noncomputable section
namespace valuation_derivation_bounds_2.nonvanishing_rank_stop
open Submodule Set Module
open derivation_approximation_framework.is_fourier_type
theorem stop {k Ω R τ : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {p : ℕ} {C : R →+ R} {Y : R} (h1 : ∀ a b, C (a ^ p * b) = a * C b) [Fact p.Prime] [CharP R p]
    (δ : τ → Derivation k R R) (h4 : ∀ g, ∀ F : Submodule Ω R, (∀ c : Ω, C (c • g) ∈ F) → g ∈ divisibility_constraints_full p C Y F)
    (h5 : ∀ S ≥ kernel_of_map_submodule Ω C, (∀ a, ∀ g ∈ S, δ a g ∈ S) → ∀ g ∈ S, C g ^ p * Y ∈ S) (reduction_coordinate_height_dichotomy : ∀ a, ∀ g ∈ kernel_of_map_submodule Ω C, δ a g ∈ kernel_of_map_submodule Ω C)
    {F V : Submodule Ω R} {K : ℕ → Submodule Ω R} {ρ J : ℕ} (f : V.FG) (r : finrank Ω V < ρ) (h_vanishing_cardinality : ρ ≤ J)
    (ch : ∀ i < ρ, ∀ v ∈ F, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)) (cl : ∀ i ≤ ρ, ∀ g ∈ F ^ (J - i) * K i, C g ∈ V) :
    ∃ n ≤ ρ, divisibility_constraints_full p C Y (image_submodule_under_C h1 (F ^ (J - n) * K n)) ≤ F ^ (J - n) * K n ⊔ kernel_of_map_submodule Ω C := by
  obtain ⟨perm_invariant_family_pointwise, formal_derivative_lift⟩ := fin (p := p) (C := C) (Y := Y) f
  have lt : ∀ {U U' : Submodule Ω R}, kernel_of_map_submodule Ω C ≤ U → U < U' → U' ≤ divisibility_constraints_full p C Y V → quotient_finite_rank C U < quotient_finite_rank C U' := fun n l q => strict_rank_increase (perm_invariant_family_pointwise.of_le (map_mono q)) n l
  have build_step_result : ∀ j ≤ ρ, F ^ (J - j) * K j ⊔ kernel_of_map_submodule Ω C ≤ divisibility_constraints_full p C Y V := fun j l => sup_le (fun g m => h4 g _ fun c => cl j l _ (smul_mem _ c m)) le_sup_right
  have moment_generating_function : ∀ j < ρ, J - j = J - (j + 1) + 1 := fun j l => by omega
  have deg_lex_monomial_order : ∀ j < ρ, F ^ (J - j) * K j ⊔ kernel_of_map_submodule Ω C ≤ F ^ (J - (j + 1)) * K (j + 1) ⊔ kernel_of_map_submodule Ω C := fun j l => sup_le_sup_right (by
    rw [moment_generating_function j l, pow_succ, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le.2 fun v m η q => (ch j l v m η q).1)) _
  obtain ⟨n, box_power, complex_expression_le_bound⟩ : ∃ n, n < ρ ∧ F ^ (J - n) * K n ⊔ kernel_of_map_submodule Ω C = F ^ (J - (n + 1)) * K (n + 1) ⊔ kernel_of_map_submodule Ω C := by
    by_contra! H
    have : ∀ n ≤ ρ, n ≤ quotient_finite_rank C (F ^ (J - n) * K n ⊔ kernel_of_map_submodule Ω C) := fun n => by
      induction n with
      | zero => exact fun _ => Nat.zero_le _
      | succ n ih => exact fun l => (ih (by omega)).trans_lt (lt le_sup_right ((deg_lex_monomial_order _ l).lt_of_ne (H n l)) (build_step_result _ l))
    have c := this ρ le_rfl
    rcases (build_step_result ρ le_rfl).eq_or_lt with e | l
    · rw [e] at c; omega
    · have := lt le_sup_right l le_rfl
      omega
  refine ⟨n, box_power.le, sup_le (span_le.2 ?_) le_sup_right⟩
  rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩
  refine h5 _ le_sup_right (fun a g m => ?_) g (mem_sup_left m)
  obtain ⟨g, u, z, v, rfl⟩ := mem_sup.1 m
  rw [map_add, complex_expression_le_bound]
  refine add_mem (mem_sup_left ?_) (mem_sup_right (reduction_coordinate_height_dichotomy a z v))
  rw [moment_generating_function _ box_power] at u
  refine Submodule.mul_induction_on (C := fun g => δ a g ∈ F ^ (J - (n + 1)) * K (n + 1)) u (fun x c η q => ?_) fun _ _ p q => map_add (δ a) _ _ ▸ add_mem p q
  rw [(δ a).leibniz, smul_eq_mul, smul_eq_mul, mul_comm η]
  refine add_mem ?_ ?_
  · have : F * span Ω {δ a η} ≤ K (n + 1) := mul_le.2 fun v m z l => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 l
      exact mul_smul_comm c v _ ▸ smul_mem _ c ((ch _ box_power v m η q).2 a).2
    refine mul_le_mul' le_rfl this ?_
    rw [← mul_assoc, ← pow_succ]
    exact mul_mem_mul c (subset_span rfl)
  · have : span Ω (δ a '' F) * span Ω {η} ≤ K (n + 1) := by
      rw [span_mul_span]
      refine span_le.2 ?_
      rintro _ ⟨_, ⟨v, m, rfl⟩, _, rfl, rfl⟩
      exact ((ch _ box_power v m _ q).2 a).1
    refine mul_le_mul' le_rfl this ?_
    rw [← mul_assoc]
    exact mul_mem_mul (derivation_leibniz_power _ F _ x c) (subset_span rfl)
end valuation_derivation_bounds_2.nonvanishing_rank_stop
