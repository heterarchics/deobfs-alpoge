import Proofs.bounded_degree_implications
import Proofs.vanishing_ideal_properties
import Proofs.mv_poly_subfield_decomposition
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.zariski_covering_trans.Y
open MvPolynomial IntermediateField special_subvariety_dynamical_conjectures Set derivation_approximation_framework.derivation_vanishing_ideal
open derivation_approximation_framework.span_relation_weighted_sum_generators (main_sieve_estimate morphism_group)
open transcendence_main_conjectures.W (iterated_ack bounded_by_m iterated_ack_monotone)

theorem exists_frame_bound {k : Type} [Field k] [CharZero k] {N δ c : ℕ} (t : Set k)
    (H : ∀ X : Set (Fin N → k), (∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ ∧ ∀ α, A.coeff α ∈ (adjoin ℚ t : Set k)) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
      (∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e X) → transcendence_main_conjectures.prime_ideal_approximation c (adjoin ℚ t : Set k) X) (Z : Set (Fin N → k)) (int_to_complex_embedding_multivariate_system_framework : main_sieve_estimate δ Z) (dom : ∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e Z) :
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ c ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧ ∀ x ∈ morphism_group (adjoin ℚ t : Set k) Z, eval x P = 0 := by
  obtain ⟨T, hT, morphism_evaluation_at_points⟩ := int_to_complex_embedding_multivariate_system_framework
  obtain ⟨h_poly_set_exists, sym_implies⟩ : ∃ h_poly_set_exists : Set (MvPolynomial (Fin N) k), h_poly_set_exists = {B | (B.totalDegree ≤ δ ∧ ∀ α, B.coeff α ∈ (adjoin ℚ t : Set k)) ∧ ∀ x ∈ morphism_group (adjoin ℚ t : Set k) Z, eval x B = 0} := ⟨_, rfl⟩
  by_cases h : ∀ B ∈ h_poly_set_exists, ∀ x ∈ Z, eval x B = 0
  · have e : Z = {x | ∀ A ∈ h_poly_set_exists, eval x A = 0} := Subset.antisymm (fun x hx B hB => h B hB x hx) fun y hy => by
      rw [morphism_evaluation_at_points]
      intro A hA
      obtain ⟨n, u, B, li, dg, eA⟩ := c_vertex_element (Ω := adjoin ℚ t) A
      have power_bound_formula : ∀ i, map (algebraMap (adjoin ℚ t) k) (B i) ∈ h_poly_set_exists := fun i => by
        rw [sym_implies]
        refine ⟨⟨(Finset.sup_mono (support_map_subset _ _)).trans ((dg i).trans (hT A hA)), fun α => by rw [coeff_map]; exact Subtype.mem _⟩, fun x hx => ?_⟩
        have ex : x = algebraMap (adjoin ℚ t) k ∘ fun j => (⟨x j, hx.2 j⟩ : adjoin ℚ t) := rfl
        have z : eval x A = 0 := (morphism_evaluation_at_points ▸ hx.1 : x ∈ {x | ∀ A ∈ T, eval x A = 0}) A hA
        rw [eA, ex] at z
        rw [ex, ← map_eval, (eval_vanishing_iff_componentwise li B _).1 z i, map_zero]
      rw [eA, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hy _ (power_bound_formula i), mul_zero]
    obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := H Z ⟨h_poly_set_exists, fun A hA => (sym_implies ▸ hA : A ∈ {B | _}).1, e⟩ dom
    exact ⟨P, p1.trans (le_max_right _ _), p2, two_pow_le_ack_three⟩
  · push_neg at h
    obtain ⟨B, hB, x, hx, n⟩ := h
    rw [sym_implies] at hB
    exact ⟨B, hB.1.1.trans (le_max_left _ _), ⟨x, hx, n⟩, hB.2⟩

def valuation_bound_coefficient_valuation_bound (c₁ c₂ : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, δ => c₁ δ
  | n + 1, δ => max δ (c₁ δ) * (valuation_bound_coefficient_valuation_bound c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))) + 1) + (max δ (c₁ δ) + valuation_bound_coefficient_valuation_bound c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))))

theorem iterated_covering_nonvanishing {k : Type} [Field k] {N : ℕ} (Ω : Set k) (c₁ c₂ : ℕ → ℕ)
    (comp : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), main_sieve_estimate δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ c₁ δ ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ main_sieve_estimate (c₁ δ) Z)
    (teichm_ller_lift : ∀ δ, N ≤ δ → ∀ Z : Set (Fin N → k), main_sieve_estimate δ Z → (∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e Z) → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ (c₂ δ) ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧
      ∀ x ∈ morphism_group Ω Z, eval x P = 0) (n : ℕ) : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), main_sieve_estimate δ X → (∀ Z, is_prime_variety X Z → (N : ℕ∞) < (vanishing_ideal_derivation_vanishing_ideal Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ valuation_bound_coefficient_valuation_bound c₁ c₂ n δ ∧ morphism_group Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ main_sieve_estimate (valuation_bound_coefficient_valuation_bound c₁ c₂ n δ) Z ∧ ∀ e, ¬ derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e Z := by
  induction n with
  | zero =>
    intro δ hN X c h
    obtain ⟨𝒵, h1, h2, h3⟩ := comp δ hN X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z morphism_evaluation_at_points => ((h Z (h3 Z morphism_evaluation_at_points).1).not_ge ?_).elim⟩
    simpa using vanishing_ideal_height_le_N (h3 Z morphism_evaluation_at_points).1
  | succ n ih =>
    intro δ hN X c h
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = valuation_bound_coefficient_valuation_bound c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : valuation_bound_coefficient_valuation_bound c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have l₁ : c₁ δ ≤ B₁ := e₁ ▸ le_max_right _ _
    have n₁ : N ≤ B₁ := hN.trans (e₁ ▸ le_max_left _ _)
    have l₂ : B₁ ≤ B₂ := e₂ ▸ le_max_left _ _
    rw [eB]
    obtain ⟨𝒵, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := comp δ hN X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ morphism_group Ω Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, is_prime_variety X Y ∧ main_sieve_estimate (B₁ + B₃) Y ∧ ∀ e, ¬ derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e Y := fun Z morphism_evaluation_at_points => by
      obtain ⟨iZ, int_to_complex_embedding_multivariate_system_framework⟩ := power_p_minus_one_in_closure Z morphism_evaluation_at_points
      by_cases q : ∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, two_pow_le_ack_three⟩ := teichm_ller_lift B₁ n₁ Z (monotone_fiber_count_bounds l₁ int_to_complex_embedding_multivariate_system_framework) q
        rw [← e₂] at p1
        obtain ⟨𝒴, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := ih B₂ (n₁.trans l₂) {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := int_to_complex_embedding_multivariate_system_framework
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans (l₁.trans l₂)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := vanishing_ideal_is_prime_derivation_vanishing_ideal iZ
            have := vanishing_ideal_is_prime_derivation_vanishing_ideal iY
            have lt : vanishing_ideal_derivation_vanishing_ideal Z < vanishing_ideal_derivation_vanishing_ideal Y := ⟨fun A hA => vanishing_ideal_iff_eval.2 fun y hy => vanishing_ideal_iff_eval.1 hA y (Z_subset_X iY hy).1,
              fun le => p2 (vanishing_ideal_iff_eval.1 (le (vanishing_ideal_iff_eval.2 fun y hy => (Z_subset_X iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        rw [← e₃] at parameter_y_at_least_one h_zero_set_cover
        refine ⟨𝒴, parameter_y_at_least_one.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, two_pow_le_ack_three y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, discriminant_coeff, aux_expression⟩ := h_zero_set_cover Y hY
        refine ⟨⟨?_, iY.2⟩, monotone_fiber_count_bounds (Nat.le_add_left _ _) discriminant_coeff, aux_expression⟩
        obtain ⟨T, -, hT⟩ := discriminant_coeff
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨Z_subset_X iZ (Z_subset_X iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, monotone_fiber_count_bounds (l₁.trans (Nat.le_add_right _ _)) int_to_complex_embedding_multivariate_system_framework, fun e d => q ⟨e, d⟩⟩
    choose! f f1 f2 parametric_hypotheses_imply_cardinality_bound using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encard_union_bounded_by_card_times_bound (finite_of_encard_le_coe derivation_pair_in_closure) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' (derivation_pair_in_closure.trans (Nat.cast_le.2 l₁)) le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, morphism_evaluation_at_points, x_left_var⟩ := total_scale.ge hx.1
      obtain ⟨Y, hY, combined_right_adjustment⟩ := f2 Z morphism_evaluation_at_points ⟨x_left_var, hx.2⟩
      exact ⟨Y, mem_biUnion morphism_evaluation_at_points hY, combined_right_adjustment⟩
    · obtain ⟨Z, morphism_evaluation_at_points, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, discriminant_coeff, q⟩ := parametric_hypotheses_imply_cardinality_bound Z morphism_evaluation_at_points Y hY
      exact ⟨iY, monotone_fiber_count_bounds (Nat.le_add_left _ _) discriminant_coeff, q⟩

theorem degree_bound_estimate {c₁ c₂ : ℕ → ℕ} (b₁ : ∀ s, c₁ s ≤ iterated_ack 7 (100 ^ 3) s) (b₂ : ∀ s, c₂ s ≤ iterated_ack 20 (100 ^ 1) s) (n : ℕ) : ∀ δ, valuation_bound_coefficient_valuation_bound c₁ c₂ n δ ≤ iterated_ack 20 (1000200 * (n + 1)) δ := by
  induction n with
  | zero => exact fun δ => (b₁ δ).trans (iterated_ack_monotone (by norm_num) (by norm_num) le_rfl)
  | succ n ih =>
    intro δ
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = valuation_bound_coefficient_valuation_bound c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : valuation_bound_coefficient_valuation_bound c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have h1 : bounded_by_m 20 1000000 δ B₁ := e₁ ▸ bounded_by_m.max (bounded_by_m.le_of_le_R le_rfl) ((b₁ δ).trans (iterated_ack_monotone (by norm_num) (by norm_num) le_rfl))
    have h2 : bounded_by_m 20 1000100 δ (c₂ B₁) := bounded_by_m.mono (bounded_by_m.ack_le_add_iter (b₂ B₁) h1 le_rfl) (by norm_num)
    have h3 : bounded_by_m 20 1000100 δ B₂ := e₂ ▸ bounded_by_m.max (bounded_by_m.mono h1 (by norm_num)) h2
    have h4 : bounded_by_m 20 (1000200 * (n + 1) + 1000100) δ B₃ := e₃ ▸ bounded_by_m.ack_le_add_iter (ih B₂) h3 le_rfl
    have h5 : bounded_by_m 20 (1000200 * (n + 1) + 1000100) δ B₁ := bounded_by_m.mono h1 (by omega)
    rw [eB]
    exact bounded_by_m.mono (bounded_by_m.add (bounded_by_m.mul (bounded_by_m.mono h5 (Nat.le_succ _)) (bounded_by_m.step_succ h4 (by norm_num) (by norm_num)) (by norm_num)) (bounded_by_m.mono (bounded_by_m.add h5 h4 (by norm_num)) (Nat.le_succ _)) (by norm_num)) (by omega)

theorem block_to_move_alt (Zariski_dense_covering_assembly : transcendence_main_conjectures.Y.prop_zariski_dense_covering) (decomposition_and_linear_preservation_from_effective_bounds : transcendence_main_conjectures.Y.prop_decomposition_and_linear_preservation) : transcendence_main_conjectures.Y.prop_covering_without_solutions := fun v w => by
  obtain ⟨c₂, b₂, h₂⟩ := Zariski_dense_covering_assembly v w
  obtain ⟨c₁, b₁, h₁⟩ := decomposition_and_linear_preservation_from_effective_bounds
  refine ⟨fun s => valuation_bound_coefficient_valuation_bound c₁ c₂ (s + 1) s, fun s => ?_, fun s k _ _ _ N hN t ht X variable_in_iterated_poly_has_degree_one => ?_⟩
  · have n1 : bounded_by_m 21 1 s 250 := bounded_by_m.le_of_le_default (j := 0) (by norm_num) (by norm_num)
    have shift_two : bounded_by_m 21 2 s (250 * 250) := bounded_by_m.mul n1 n1 (by norm_num)
    have degree_triple : bounded_by_m 21 3 s (250 * 250 * 250) := bounded_by_m.mul shift_two (bounded_by_m.mono n1 (by norm_num)) (by norm_num)
    have s2 : bounded_by_m 21 3 s (s + 1 + 1) := bounded_by_m.mono (bounded_by_m.step_succ (bounded_by_m.step_succ (bounded_by_m.le_of_le_R (j := 0) le_rfl) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
    have hb : bounded_by_m 21 4 s (1000200 * (s + 1 + 1)) := (Nat.mul_le_mul_right _ (by norm_num)).trans (bounded_by_m.mul degree_triple s2 (by norm_num))
    exact bounded_by_m.mono (bounded_by_m.cross_level (degree_bound_estimate b₁ b₂ (s + 1) s) (bounded_by_m.le_of_le_R le_rfl) hb (by norm_num)) (by norm_num)
  · exact iterated_covering_nonvanishing (adjoin ℚ t : Set k) c₁ c₂ (fun δ hδ X c => (h₁ δ k N hδ X c).1) (fun δ hδ => exists_frame_bound t (h₂ δ k N hδ t ht)) (s + 1) s hN X variable_in_iterated_poly_has_degree_one
      fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le hN)).trans_le le_add_self
end transcendence_main_conjectures.zariski_covering_trans.Y
