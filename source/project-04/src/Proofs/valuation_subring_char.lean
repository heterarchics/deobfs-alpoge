import Proofs.valuation_submodule_constructions
import Proofs.gauss_valuation_polynomial
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.gauss_valuation_construction_2.C
open Polynomial WithZero derivation_approximation_framework transcendence_main_conjectures.C Set

theorem valuation_characterization_via_subrings_gauss_valuation_construction_2 (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (algebraic_integral_closure_valuation_characterization : transcendence_main_conjectures.W.algebraic_integral_closure) : transcendence_main_conjectures.C.valuation_characterization_via_subrings_valuation_submodule_constructions := by
  classical
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E tsum_of_false_is_zero g lift_to_zmod_p_pow μ
  have rr := fun m => ((C_implies_main_result k K tsum_of_false_is_zero.fg σ z D tsum_of_false_is_zero).1 μ m).1
  have sp : ∀ (W : Valuation M ℤᵐ⁰) (γ : ℤᵐ⁰) c, (∀ s, W (algebraMap k M s) ≤ 1) → (∀ a ≤ c, ∀ h ∈ C_valuation_submodule_constructions_2 D μ a, W (algebraMap K M h * y ^ a) ≤ γ) →
      ∀ f ∈ digit_decomposition_quadratic_forms D μ y c, W f ≤ γ := fun W γ c o h f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, l, s, n, rfl⟩ := m; exact h a l s n
    | zero => simp
    | add f f' _ _ a b => exact W.map_add_le a b
    | smul s f _ a => rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (o s)).trans a
  obtain ⟨I, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound⟩ := combine_x g tsum_of_false_is_zero lift_to_zmod_p_pow
  have alg_independent_y : I y = exp 1 := by simpa using choice_lower_bound 1 one_ne_zero 1
  have q := I.isEquiv_valuation_valuationSubring
  have bounded_integrality_implies_subring : ∀ f (c : ℕ), I.valuationSubring.valuation f ≤ I.valuationSubring.valuation y ^ c ↔ I f ≤ exp (c : ℤ) := fun f c => by
    rw [← map_pow, ← q, map_pow, alg_independent_y, ← exp_nsmul, nsmul_one]
  have choice_K_times_bound_choice_cardinality_bounds_2 : I y⁻¹ = exp (-1) := by rw [map_inv₀, alg_independent_y, exp_neg]
  refine ⟨{O | C_valuation_submodule_constructions_5 E (y ^ 2)⁻¹ O ∧ ∀ c, ∀ f ∈ digit_decomposition_quadratic_forms D μ y c, f ∈ O}, I.valuationSubring, forall_mem_insert.2 ⟨choice_I2_lower_bound, fun O h => h.1⟩,
    ⟨inv_ne_zero (y_is_nonzero tsum_of_false_is_zero lift_to_zmod_p_pow), q.lt_one_iff_lt_one.1 (by rw [choice_K_times_bound_choice_cardinality_bounds_2, ← exp_zero, exp_lt_exp]; omega), fun a l => (q _ _).1 ((valuation_lt_one_preserved_valuation_transcendence_basis_3 (q.lt_one_iff_lt_one.2 l)).trans choice_K_times_bound_choice_cardinality_bounds_2.ge)⟩,
    fun c f => ⟨fun m => ⟨fun O h => h.2 c f m, (bounded_integrality_implies_subring f c).2 (sp I _ c choice_I2_lower_bound.1.2 (fun a l s _ => ?_) f m)⟩, fun ⟨h, l⟩ => ?_⟩⟩
  · by_cases n : s = 0
    · simp [n]
    · rw [choice_lower_bound s n, exp_le_exp]
      exact_mod_cast l
  obtain ⟨p, rfl⟩ := fin g tsum_of_false_is_zero lift_to_zmod_p_pow (f := f) fun O a b => h O ⟨a, fun c f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, -, s, -, rfl⟩ := m; exact aeval_monomial (R := K) y ▸ b (monomial a s)
    | zero => exact zero_mem O
    | add f f' _ _ a b => exact add_mem a b
    | smul s f _ e => rw [Algebra.smul_def]; exact mul_mem (a.1.2 s) e⟩
  have monomial_weight : ∀ P (u : σ → K) i, transcendence_basis_special_element k P u i → uniform_random_variable P (u i) → ∀ a π, uniform_random_variable P π → cone_small_valuation D P a (p.coeff a * π ^ (a - a ⌈/⌉ μ P)) 1 := fun P u i d n a π r => by
    obtain ⟨W, period_matrix_col0, period_matrix_col1, weight_vector_root_height_bounds_3_3⟩ := span_set g tsum_of_false_is_zero lift_to_zmod_p_pow lifted_char_poly_eval valuation_extension_property_instance d n (μ P)
    have height_data_distance := (valuation_extension_property_instance k K tsum_of_false_is_zero.fg σ P u i d).1
    have t : ∀ s a π, uniform_random_variable P π → (cone_small_valuation D P a (s * π ^ (a - a ⌈/⌉ μ P)) 1 ↔ W (algebraMap K M s * y ^ a) ≤ 1) := fun s a π r => by
      rw [(height_function_diameter_properties_from_analyticity k K tsum_of_false_is_zero.fg σ z D tsum_of_false_is_zero P height_data_distance).2.1 u i _ _ _ d n, one_mul, ← map_pow, weight_vector_root_height_bounds_3_3 s a π r]
    exact (t _ a π r).2 ((period_matrix_col1 p a).trans (h _ ⟨period_matrix_col0, fun c => sp W 1 c period_matrix_col0.1.2 fun a _ s m => (t s a _ n).1 ((rr a s).1 m P height_data_distance _ n)⟩))
  rw [aeval_as_sum]
  refine sum_mem fun a m => Submodule.subset_span ⟨a, ?_, _, (rr a _).2 fun P d π r => ?_, rfl⟩
  · have := (choice_alpha_exponential_bound p a).trans ((bounded_integrality_implies_subring _ c).1 l)
    rw [choice_lower_bound _ (mem_support_iff.1 m), exp_le_exp] at this
    exact_mod_cast this
  rcases derivation_valuation_dichotomy k K tsum_of_false_is_zero.fg σ z D tsum_of_false_is_zero P d with e | ⟨u, i, e, n⟩
  swap
  · exact monomial_weight P u i e n a π r
  cases a with
  | succ a => simpa [add_comm] using (e (p.coeff (a + 1) * π ^ (a + 1 - (a + 1) ⌈/⌉ μ P))).mul ((e 1).pow a)
  | zero =>
    rw [pred_zero_iff, Nat.zero_sub, pow_zero, mul_one, P.valuation_le_one_iff]
    have ex : ∀ j, ∃ w ∈ P, w = z j ∨ w⁻¹ = z j := fun j => (P.mem_or_inv_mem (z j)).elim (fun a => ⟨_, a, .inl rfl⟩) fun a => ⟨_, a, .inr (inv_inv _)⟩
    choose w period_matrix_col0 period_matrix_col1 using ex
    have le : IntermediateField.adjoin k (range z) ≤ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j => by
      have : w j ∈ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.subset_adjoin k _ (by simp)
      exact (period_matrix_col1 j).elim (· ▸ this) (· ▸ inv_mem this))
    have := tsum_of_false_is_zero.fin
    refine algebraic_integral_closure_valuation_characterization k K tsum_of_false_is_zero.fg σ z D tsum_of_false_is_zero (Finset.univ.image w) ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k (range z)) x).ringHom_of_comp_eq
      (IntermediateField.inclusion le).toRingHom (RingHom.id K) (IntermediateField.inclusion le).injective rfl⟩ _ (fun O ⟨_, u, i, t, _⟩ => ?_) P d.2 (by simpa using period_matrix_col0)
    obtain ⟨-, -, ⟨ϖ, s⟩, b, -⟩ := valuation_extension_property_instance k K tsum_of_false_is_zero.fg σ O u i t
    have := monomial_weight O _ i (b ϖ s) (by rwa [Function.update_self]) 0 ϖ s
    rwa [pred_zero_iff, Nat.zero_sub, pow_zero, mul_one, O.valuation_le_one_iff] at this
end transcendence_main_conjectures.gauss_valuation_construction_2.C
