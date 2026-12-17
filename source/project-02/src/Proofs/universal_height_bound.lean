import Proofs.system_prop_transfer
import Proofs.fast_growing_iterate_bounds

open NumberField Module bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
open Cone

theorem bound_property_monotone_in_B (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) {g r r' : ℕ} {ε ε' B B' : ℝ} (h : uniform_height_bound_statement_height_bound_conjectures_3_2 g r ε B)
    (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : uniform_height_bound_statement_height_bound_conjectures_3_2 g r' ε' B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A S hA hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (tensor_add_subgroup_closure.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem size_monotone_inductive_step_arithmetic {Q : System} {s s' : ℕ} (h : Q.has_nat_size s) (hs : s ≤ s') : Q.has_nat_size s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, bounded_height_number_field_structure s P → bounded_height_number_field_structure s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

theorem poly_exp_bound_208_2000 {H : ℕ → ℕ} (hH : good_function_structure_probabilistic_independence_bounds H) {g s : ℕ} (hg : g ≤ s) :
    2 ^ (4 * g + 4) ^ 2 ≤ H^[6] s ∧ small g ≤ H^[6] s := by
  have four : 4 ≤ H^[2] s := le_trans (by norm_num) (hH.thousand_le_double_iterate s)
  have a : 4 * g ≤ H^[3] s := hH.entropy_subadditive four (hg.trans (hH.le_iterate_self 2 s))
  have b : 4 * g + 4 ≤ H^[4] s := hH.c_plus_8_le_C a (hH.up four (by norm_num))
  have c : 4 ≤ H^[4] s := hH.up four (by norm_num)
  exact ⟨hH.two_pow_leq_growth (hH.two_pow_q_le_C b (by omega)), hH.factorial_leq_growth (hH.two_pow_q_le_C (x := 4 * g + 2) (by omega) c)⟩

theorem height_bound_from_growth_integral_covering_and_lifting (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) (galois_invariant_subfield : existence_of_encoding_system) (f_is_additive : holds_for_all_encodings System.entropy_admissibility)
    (triple_from_pair : holds_for_all_encodings System.differential_operator_structure) (encoding_height_bound : epsilon_bound_propagation) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (height : cone_system_growth_condition G)
    {s g : ℕ} (pos : 0 < g) (hg : g ≤ s) : uniform_height_bound_statement_height_bound_conjectures_3_2 g s (1 / (s + 1)) (iterated_99_composition (iterated_99_composition G) s) := by
  have hH := hG.iterated_99_composition
  have le : s ≤ iterated_99_composition G s := (hH.lower_tail_sup s).le
  have h := encoding_height_bound g (iterated_99_composition G s) (1 / ((iterated_99_composition G s : ℕ) + 1)) (G (iterated_99_composition G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := galois_invariant_subfield G (iterated_99_composition G) ⟨hG, fun _ => le_rfl⟩ g S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (size_monotone_inductive_step_arithmetic size (hH.1 hg)) (f_is_additive g S Q co cell pos hQ) (triple_from_pair g S Q co cell pos hQ)⟩
  refine bound_property_monotone_in_B tensor_add_subgroup_closure h le (by gcongr) ?_
  obtain ⟨c₁, c₂⟩ := poly_exp_bound_208_2000 hH hg
  have one : iterated_99_composition G s ≤ (iterated_99_composition G)^[1] s := le_rfl
  have a : G (iterated_99_composition G s) ≤ (iterated_99_composition G)^[2] s := (hG.G_le_f_omega _).trans (hH.iterate_bound_apply_g one)
  have b : 2 ^ (4 * g + 4) ^ 2 + (small g + small g) ≤ (iterated_99_composition G)^[8] s :=
    hH.c_plus_8_le_C (hH.up c₁ (by norm_num)) (hH.c_plus_8_le_C c₂ c₂)
  have c := hH.c_plus_8_le_C (hH.up a (by norm_num : 2 ≤ 9)) (hH.entropy_subadditive (hH.up one (by norm_num)) b)
  have d := (hH.up c (by norm_num : 9 + 1 ≤ 99 ^ 1)).trans (hH.pow_99_iterate_bounded_by_f_omega (by norm_num) s)
  rw [← two_mul] at d
  exact_mod_cast d

theorem universal_height_bound (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) {H : ℕ → ℕ}
    (h : ∀ s g, 0 < g → g ≤ s → uniform_height_bound_statement_height_bound_conjectures_3_2 g s (1 / (s + 1)) (H s)) : main_uniform_bound_conjecture := by
  intro g r pos ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, bound_property_monotone_in_B tensor_add_subgroup_closure (h (g + r + n) g pos (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
