import Proofs.transcendence_witness
import Proofs.valuation_ring_fraction_subring
import Proofs.dual_derivations_transcendence_3
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.fraction_subring_valuation
open MvPolynomial IntermediateField Set
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J (wronskian_2x2)

theorem index_to_variable (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (galois_fixed_matrix_entries : derivation_approximation_framework.valuation_ring_special_element_existence) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (irreducibility_preservation_instance : transcendence_main_conjectures.irreducibility_preservation_and_prime_ideals) : transcendence_main_conjectures.not_implies_x := by
  intro k K _ _ _ _ fg σ _ _ u D G_composition ac m m0 f term_neg_x
  obtain ⟨O, height_data_distance, nonarchimedean_valuation_sum_bound⟩ : ∃ O, derivation_approximation_framework.derivation_on_ideal_derivation_extension_algebraic k O ∧ ¬ derivation_approximation_framework.tale_point_data D O m f 1 := by
    by_contra n
    exact term_neg_x fun O d => by_contra fun a => n ⟨O, d, a⟩
  obtain ⟨-, a2, a3⟩ := height_function_diameter_properties_from_analyticity k K fg σ u D G_composition O height_data_distance
  obtain ⟨w, i, adjugate_times_eval, un⟩ := (div_valuation_eq_one k K fg σ u D G_composition O height_data_distance).resolve_left fun h => nonarchimedean_valuation_sum_bound (by
    clear nonarchimedean_valuation_sum_bound term_neg_x
    induction m, m0 using Nat.le_induction with
    | base => exact h f
    | succ n _ ih => simpa only [mul_one] using (a3 _ _ _ ih).2.1 _ _ _ (h 1))
  rw [a2 w i m f 1 adjugate_times_eval un, one_mul] at nonarchimedean_valuation_sum_bound
  obtain ⟨⟨D', h_tangent_struct, -⟩, ch⟩ := main_result_6_2 k K fg σ w adjugate_times_eval.1
  have aeval_ring_hom_transcendence_composite_result : wronskian_2x2 D w * wronskian_2x2 D' u = 1 := ((ch u D G_composition).2 D' h_tangent_struct u).symm.trans (derivation_approximation_framework.valuation_bound_transcendence_basis_replacement.jacobian_of_dual_is_one G_composition.dual)
  have g1 : f * wronskian_2x2 D' u ^ m ∉ O := fun o => nonarchimedean_valuation_sum_bound (by
    have : f = f * wronskian_2x2 D' u ^ m * wronskian_2x2 D w ^ m := by rw [mul_assoc, ← mul_pow, mul_comm (wronskian_2x2 D' u), aeval_ring_hom_transcendence_composite_result, one_pow, mul_one]
    rw [this, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 o))
  generalize hg : f * wronskian_2x2 D' u ^ m = g at g1
  have g_at_base : g ≠ 0 := fun z => g1 (z ▸ zero_mem O)
  have g2 : (w i * g)⁻¹ ∈ O := by
    have := un.2.2 g⁻¹ (by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 g1)))
    rw [← O.valuation_le_one_iff, mul_inv, mul_comm, ← div_eq_mul_inv, map_div₀]
    exact div_le_one_of_le₀ this zero_le
  obtain ⟨θ, χ₀, top, equiv_fin_to_finsupp, e0, c0, d0⟩ := (galois_fixed_matrix_entries k K fg σ O w i adjugate_times_eval).2 un
  let η : Option σ → K := fun o => o.elim θ w
  have scale_integer_matrix : ∀ a : adjoin k (range w), algebraMap _ K a ∈ O → algebraMap _ K a ∈ fraction_subring_fraction_subring_valuation k O (η ∘ some) := fun a => modified_evaluation_map adjugate_times_eval.2.1 adjugate_times_eval.2.2 un.1 a a.2
  have mem : ∀ P : MvPolynomial (Option σ) k, aeval η P ∈ O := action_preserves_domain_bounded_lattice_approximation height_data_distance.2 fun o => by
    cases o
    exacts [root_of_unity_in_k O equiv_fin_to_finsupp e0 c0, derivation_approximation_framework.valuation_bound_transcendence_basis_replacement.u_in_ring_of_integers adjugate_times_eval.2.1 adjugate_times_eval.2.2 _]
  obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := implies_loc O θ χ₀ (fraction_subring_fraction_subring_valuation k O η) equiv_fin_to_finsupp e0 c0 d0 (fun a o => by
    obtain ⟨P, Q, v, e⟩ := scale_integer_matrix a o
    exact ⟨rename some P, rename some Q, by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩)
    ⟨X none, 1, by rw [map_one, map_one], by rw [map_one, one_mul, aeval_X]; rfl⟩ _ (top.ge mem_top) g2
  obtain ⟨A, B, q_one_identity_bound, eA⟩ := fraction_subring_is_fraction_field s1 s2 main_theorem_chain_2_main_implication_chains
  obtain ⟨ψ, Q, term_fyntcd, e1, d1⟩ := house_bound_upgrade η χ₀ fun n => scale_integer_matrix _ (c0 n)
  have e2 : aeval η ψ = 0 := e1.trans (mul_eq_zero_of_right _ e0)
  have d2 : O.valuation (aeval η (pderiv none ψ)) = 1 := by
    rw [d1, map_mul, term_fyntcd, one_mul]
    exact d0
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := (irreducibility_preservation_instance k K σ).2 η adjugate_times_eval.1.1
  obtain ⟨χ, chi_zero_eq_y, ir⟩ := choice_alpha_exponential_bound fun z => by
    rw [(Submodule.eq_bot_iff _).1 z ψ (RingHom.mem_ker.2 e2), map_zero, map_zero, map_zero] at d2
    exact zero_ne_one d2
  obtain ⟨ρ, rfl⟩ := Ideal.mem_span_singleton.1 ((choice_I2_lower_bound χ chi_zero_eq_y ir).le (RingHom.mem_ker.2 e2))
  have h_chi_prop_3 : aeval η χ = 0 := RingHom.mem_ker.1 chi_zero_eq_y
  rw [pderiv_mul, map_add, map_mul _ χ, h_chi_prop_3, zero_mul, add_zero] at d2
  obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := shift_by_neg_mean mem (G := pderiv none χ * ρ * B) (by rw [map_mul, map_mul, d2, q_one_identity_bound, one_mul])
  rw [map_mul, map_mul] at field_extension_valuation_closure
  refine ⟨η, q, χ, A, B, i, D', ?_, h_tangent_struct, ir, h_chi_prop_3, existence_of_t_and_pi χ (by rw [h_chi_prop_3, map_zero]; exact zero_lt_one), left_ne_zero_of_mul (left_ne_zero_of_mul field_extension_valuation_closure), right_ne_zero_of_mul field_extension_valuation_closure,
    (eval_X _).symm.trans (existence_of_t_and_pi (X (some i)) (by rw [aeval_X]; exact adjugate_times_eval.2.1)), ?_⟩
  · have : range η = range w ∪ {θ} := by
      rw [Option.range_eq, union_singleton]
      rfl
    rw [this, ← adjoin_adjoin_left, top]
    rfl
  · rw [mul_assoc, hg, eA]
    change _ = w i * _ * _
    field_simp [un.1, g_at_base]
end transcendence_main_conjectures.fraction_subring_valuation
