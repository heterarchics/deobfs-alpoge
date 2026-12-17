import Proofs.hypothesis_implication_chain_2

open NumberField Module bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open Cone integral_covering_and_lifting

private theorem good_condition_monotone_in_parameters (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) {g n r r' : ℕ} {ε ε' B B' : ℝ}
    (h : uniform_height_bound_statement_height_bound_conjectures_3_3 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : uniform_height_bound_statement_height_bound_conjectures_3_3 g n r' ε' B' := by
  intro F _ _ hF A χ S hA hχ hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (tensor_add_subgroup_closure.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

private theorem size_monotone_inductive_step_arithmetic {Q : System} {s s' : ℕ} (h : Q.has_nat_size s) (hs : s ≤ s') : Q.has_nat_size s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, bounded_height_number_field_structure s P → bounded_height_number_field_structure s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

private theorem grow_gt_id {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem pow_le_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b k : ℕ} (hk : k ≤ b + 2) : (b + 2) ^ k ≤ G b :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 b)

private theorem iterate_growth_bound_growing_function_iteration_bounds {f : ℕ → ℕ} (hf : ∀ b, b < f b) (b k : ℕ) : b + k ≤ f^[k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := hf (f^[k] b)
    omega

private theorem iterate_monotone_teichmuller_lift_construction_3 {f : ℕ → ℕ} (hf : ∀ b, b < f b) {k k' : ℕ} (h : k ≤ k') (b : ℕ) :
    f^[k] b ≤ f^[k'] b :=
  Function.monotone_iterate_of_id_le (fun x => (hf x).le) h b

private theorem inverse_growey_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 99 ≤ iterated_99_composition G b := by
  have h₁ := iterate_growth_bound_growing_function_iteration_bounds (grow_gt_id hG) b (G^[99] b)
  have h₂ := iterate_growth_bound_growing_function_iteration_bounds (grow_gt_id hG) b 99
  show b + 99 ≤ G^[G^[99] b] b
  omega

private theorem inverse_growey_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : Monotone (iterated_99_composition G) := by
  intro b b' h
  show G^[G^[99] b] b ≤ G^[G^[99] b'] b'
  exact ((hG.1.iterate _) h).trans (iterate_monotone_teichmuller_lift_construction_3 (grow_gt_id hG) ((hG.1.iterate 99) h) b')

private theorem factorial_growth_inequality {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g s : ℕ} (hg : g ≤ s) :
    G (iterated_99_composition G s) + iterated_99_composition G s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ iterated_99_composition (iterated_99_composition G) s := by
  have inc := grow_gt_id hG
  have hJs := inverse_growey_lower_bound hG s
  set J := iterated_99_composition G s with left_kernel_of_one_minus_eps
  set G₂ := G (G J) with hG₂
  have e₁ : 4 * g + 4 ≤ (J + 2) ^ 2 := by nlinarith
  have e₂ : (4 * g + 4) ^ 2 ≤ G J := (Nat.pow_le_pow_left e₁ 2).trans (by
    rw [← pow_mul]
    exact pow_le_G hG (by omega))
  have e₃ : (4 * g + 2) ^ 4 ≤ G J := by
    have : (4 * g + 2) ^ 4 ≤ ((J + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    refine this.trans ?_
    rw [← pow_mul]
    exact pow_le_G hG (by omega)
  have two : 2 ^ (4 * g + 4) ^ 2 ≤ G₂ := by
    set x := (4 * g + 4) ^ 2
    calc 2 ^ x ≤ (x + 2) ^ x := Nat.pow_le_pow_left (by omega) x
      _ ≤ G x := pow_le_G hG (by omega)
      _ ≤ G₂ := hG.1 e₂
  have fac : small g ≤ G₂ := by
    set y := (4 * g + 2) ^ 4
    calc small g = y.factorial := rfl
      _ ≤ y ^ y := Nat.factorial_le_pow y
      _ ≤ (y + 2) ^ y := Nat.pow_le_pow_left (by omega) y
      _ ≤ G y := pow_le_G hG (by omega)
      _ ≤ G₂ := hG.1 e₃
  have sigma_tendsto_at_top : 3 * J + 1 ≤ G₂ := by
    have : (J + 2) ^ 2 ≤ G J := pow_le_G hG (by omega)
    have := inc (G J)
    nlinarith
  have one : G J ≤ G₂ := (inc _).le
  have three : G (iterated_99_composition G s) + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ G^[3] J := by
    have sqrt_integral_bounded : G₂ * G₂ ≤ G G₂ := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_left (by omega) 2).trans (pow_le_G hG (by omega))
    have : J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ J * (3 * G₂) := Nat.mul_le_mul_left _ (by omega)
    calc G J + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ (3 * J + 1) * G₂ := by nlinarith
      _ ≤ G₂ * G₂ := Nat.mul_le_mul_right _ sigma_tendsto_at_top
      _ ≤ G G₂ := sqrt_integral_bounded
      _ = G^[3] J := rfl
  have four : G^[3] J ≤ iterated_99_composition G J := by
    show G^[3] J ≤ G^[G^[99] J] J
    have := iterate_growth_bound_growing_function_iteration_bounds inc J 99
    exact iterate_monotone_teichmuller_lift_construction_3 inc (by omega) J
  have step_2a5_reduction : iterated_99_composition G J ≤ iterated_99_composition (iterated_99_composition G) s := by
    show (iterated_99_composition G)^[2] s ≤ (iterated_99_composition G)^[(iterated_99_composition G)^[99] s] s
    have h_tau_eq : ∀ b, b < iterated_99_composition G b := fun b => by have := inverse_growey_lower_bound hG b; omega
    have := iterate_growth_bound_growing_function_iteration_bounds h_tau_eq s 99
    exact iterate_monotone_teichmuller_lift_construction_3 h_tau_eq (by omega) s
  exact three.trans (four.trans step_2a5_reduction)

theorem condition_e_holds : condition_e_hahn_series_coefficients_and_embeddings := by
  intro main_hypothesis_bundle_assembled galois_invariant_subfield f_is_additive triple_from_pair encoding_height_bound G hG height s g n pos hgn
  have hg : g ≤ s := le_of_add_le_left hgn
  have le : s ≤ iterated_99_composition G s := by have := inverse_growey_lower_bound hG s; omega
  have h := encoding_height_bound g n (iterated_99_composition G s) (1 / ((iterated_99_composition G s : ℕ) + 1)) (G (iterated_99_composition G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := galois_invariant_subfield G (iterated_99_composition G) ⟨hG, fun _ => le_rfl⟩ g n S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (size_monotone_inductive_step_arithmetic size (inverse_growey_monotone hG hgn)) (f_is_additive g n S Q co cell pos hQ)
      (triple_from_pair g n S Q co cell pos hQ)⟩
  refine good_condition_monotone_in_parameters main_hypothesis_bundle_assembled.tensor_add_subgroup_closure h le (by gcongr) ?_
  exact_mod_cast factorial_growth_inequality hG hg

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
