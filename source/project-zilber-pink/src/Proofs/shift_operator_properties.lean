import Proofs.sieve_bilinear_implication_chain

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

namespace sum_type_lift_extension

variable {𝒜 𝒜' : Type} [Fintype 𝒜']

private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0

private theorem shift_additive_shift_operator_properties (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]

private theorem shift_idempotent_zero (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]

private theorem surj_onto_image (F : 𝒜' → 𝒜 → ℤ) : surjective_pair_condition fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [shift_additive_shift_operator_properties]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := shift_additive_shift_operator_properties F (u - shift F u) (shift F u)
      rw [sub_add_cancel, shift_idempotent_zero, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]

private theorem shift_depends_on_inr (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' boolean_component_weight
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [boolean_component_weight (.inr b) (by simp)]
  | inr b => rfl

private theorem shift_vanishes_on_inl (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl

private theorem bound_shift {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b l, |(F b l : ℝ)| * Real.exp (z' b + 2 * x) ≤ Real.exp (z l))
    (hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp x) (v : 𝒜 ⊕ 𝒜' → ℤ)
    (boolean_component_weight : ∀ β, |(v β : ℝ)| ≤ Real.exp (Sum.elim z z' β)) (α : 𝒜 ⊕ 𝒜') :
    |(shift F v α : ℝ)| ≤ Real.exp (Sum.elim z z' α - x) := by
  cases α with
  | inr b => simpa [shift] using (Real.exp_pos _).le
  | inl l =>
    have log_height_bound_2 : ∀ b, |((v (.inr b) * F b l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * x) := by
      intro b
      have h1 : |(v (.inr b) : ℝ)| ≤ Real.exp (z' b) := by simpa using boolean_component_weight (.inr b)
      rw [Int.cast_mul, abs_mul]
      calc |(v (.inr b) : ℝ)| * |(F b l : ℝ)| ≤ Real.exp (z' b) * |(F b l : ℝ)| := by gcongr
        _ = |(F b l : ℝ)| * Real.exp (z' b + 2 * x) * Real.exp (-(2 * x)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right, mul_comm]
        _ ≤ Real.exp (z l) * Real.exp (-(2 * x)) := by gcongr; exact hF b l
        _ = Real.exp (z l - 2 * x) := by rw [← Real.exp_add, sub_eq_add_neg]
    calc |(shift F v (.inl l) : ℝ)| = |∑ b, ((v (.inr b) * F b l : ℤ) : ℝ)| := by
          simp [shift]
      _ ≤ ∑ b, |((v (.inr b) * F b l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : 𝒜', Real.exp (z l - 2 * x) := Finset.sum_le_sum fun b _ => log_height_bound_2 b
      _ = Fintype.card 𝒜' * Real.exp (z l - 2 * x) := by simp [Finset.card_univ]
      _ ≤ Real.exp x * Real.exp (z l - 2 * x) := by gcongr
      _ = Real.exp (Sum.elim z z' (.inl l) - x) := by
          rw [← Real.exp_add, Sum.elim_inl]
          congr 1
          ring

private theorem shift_matrix_factorization [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, four_point_cayley_matrix w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) :
    compatible_weight_transfer (fun v => v + shift F v) (sum_elim_weight w w')
      (modified_weights (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => N) (sum_elim_weight w w')) := by
  refine ⟨surj_onto_image F, fun α v => ?_⟩
  cases α with
  | inl a =>
    simp only [four_point_cayley_matrix, modified_weights, Fintype.sum_sum_type, sum_elim_weight, Function.comp_apply, Sum.inl.injEq,
      mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply, shift,
      Sum.elim_inl, Sum.elim_inr, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    simp_rw [← hF]
    simp only [four_point_cayley_matrix, Finset.sum_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | inr a =>
    simp [four_point_cayley_matrix, modified_weights, Fintype.sum_sum_type, sum_elim_weight, shift]

private theorem lattice_norm_pi_bound {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, h_level_bound, h_norm_sq_bound_2, h_root_subfield, -, -⟩ := hL.normalized_squared_norm
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have u_squared_lower : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.linear_poly_t - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) h_root_subfield])
  have h2 : 2 * L.N * Real.exp (-L.x) ≤ L.π :=
    calc 2 * L.N * Real.exp (-L.x) ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) := by
          gcongr
      _ ≤ L.π := h_norm_sq_bound_2
  refine ⟨?_, h2⟩
  have h1 : (L.N : ℝ) * Real.exp (-L.x) ≤ 1 := by linarith
  calc (L.N : ℝ) = L.N * Real.exp (-L.x) * Real.exp L.x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp L.x := by gcongr
    _ = Real.exp L.x := one_mul _

end sum_type_lift_extension

open sum_type_lift_extension in
theorem hypothesis_pair_conditional_2_main_estimates_and_descent_2 : hypothesis_pair_conditional_2_main_estimates_and_descent_3 := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨h_descent_approx, lattice_norm_bound⟩ := lattice_norm_pi_bound hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x :=
    (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans h_descent_approx
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ lattice_norm_bound
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : exists_renaming_subgroup, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple φ Z) L.π ∧
      compatible_weight_transfer φ (sum_elim_weight w w')
        (modified_weights (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => (N : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (sum_elim_weight w w')) := by
    intro N
    by_cases hN : |(N : ℝ)| ≤ Real.exp Y
    · choose F h_eval_factor h_nested_poly_bounded using hF N hN
      obtain ⟨g, hg⟩ := (hB Z (Sum.elim z z') L.x one_point_weighted_sum_probabilistic_independence_bounds).2 (Set.range Sum.inl) (shift F)
        (shift_depends_on_inr F) (shift_vanishes_on_inl F) (bound_shift F h_eval_factor hc)
      exact ⟨g, fun _ => ⟨_, le_trans hg hoff, shift_matrix_factorization w w' top bot _ F h_nested_poly_bounded⟩⟩
    · exact ⟨1, fun h => absurd h hN⟩
  choose g hg using key
  exact ⟨g, hg⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
