module
public import Proofs.weighted_sum_sieve_data
public import Proofs.gauss_sum_linear_comb
public import Proofs.reduction_modulo_prime_power
public import Proofs.cone_module_bounds
public import Proofs.entropy_independent_family
public import Proofs.outer_measure_properties

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

namespace field_column_operations

theorem field_swap_commute {ι : Type} [DecidableEq ι] {m : ℕ} (E : ι → product_finite_type → ZMod m) {i j i' j' : ι} (hi'i : i' ≠ i)
    (h_nej : i' ≠ j) (h_j_ne_i : j' ≠ i) (s χ : ZMod m) :
    update_add_multiple_additive_combinatorics_sieve (update_add_multiple_additive_combinatorics_sieve E i' j' χ) i j s = update_add_multiple_additive_combinatorics_sieve (update_add_multiple_additive_combinatorics_sieve E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hi'i.symm, Function.update_of_ne h_nej.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hi'i, Function.update_of_ne h_j_ne_i]
    · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hα, Function.update_of_ne hα']

theorem field_swap_invariant (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} (hb : ∀ i, decreasing_truncated_sequence_prop n (b i)) {i j : ι} (hij : i ≠ j) (h_place_height : b i = b j)
    (χ : ZMod ((P : ℕ) ^ n)) {F : ι → product_finite_type → ZMod ((P : ℕ) ^ n)} (hF : uniform_random_variable fun o α => F α o) :
    w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve F i j χ) = w.cone_module_from_family P n b F := by
  have key := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.invariant_under_update w P h7 hb hij 0 (fun m μ _ => by simp [h_place_height]) 1 χ hF
  convert key using 2
  funext α o
  by_cases h : α = i
  · subst h; simp [update_add_multiple_additive_combinatorics_sieve]
  · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne h]

def foldr_update {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ} (E : Option κ × G → product_finite_type → ZMod m) (j : κ)
    (approximation_step_frobenius_approximation_convergence : G) (c : G → ZMod m) (S : Finset G) : Option κ × G → product_finite_type → ZMod m :=
  fun i o => if i.1 = none ∧ i.2 ∈ S ∧ i.2 ≠ approximation_step_frobenius_approximation_convergence then E i o + c i.2 * E (some j, i.2) o else E i o

variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ}

theorem field_column_add_empty_set (E : Option κ × G → product_finite_type → ZMod m) (j : κ) (approximation_step_frobenius_approximation_convergence : G) (c : G → ZMod m) :
    foldr_update E j approximation_step_frobenius_approximation_convergence c ∅ = E := by
  funext i o
  simp [foldr_update]

theorem field_column_add_skip_pivot (E : Option κ × G → product_finite_type → ZMod m) (j : κ) (approximation_step_frobenius_approximation_convergence : G) (c : G → ZMod m) (S : Finset G) :
    foldr_update E j approximation_step_frobenius_approximation_convergence c (insert approximation_step_frobenius_approximation_convergence S) = foldr_update E j approximation_step_frobenius_approximation_convergence c S := by
  funext i o
  simp only [foldr_update, Finset.mem_insert]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem eval_insert_step (E : Option κ × G → product_finite_type → ZMod m) (j : κ) (approximation_step_frobenius_approximation_convergence : G) (c : G → ZMod m) {S : Finset G} {a : G}
    (ha : a ∉ S) (implies_hecke_eigenvec_and_sl2_triple_3 : a ≠ approximation_step_frobenius_approximation_convergence) :
    foldr_update E j approximation_step_frobenius_approximation_convergence c (insert a S) = update_add_multiple_additive_combinatorics_sieve (foldr_update E j approximation_step_frobenius_approximation_convergence c S) (none, a) (some j, a) (c a) := by
  funext i o
  by_cases hi : i = (none, a)
  · subst hi
    simp [update_add_multiple_additive_combinatorics_sieve, foldr_update, ha, implies_hecke_eigenvec_and_sl2_triple_3]
  · rw [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hi]
    obtain ⟨i_two_ge_one, alpha_plus_three_le_two_pow_i_two⟩ := i
    simp only [ne_eq, Prod.mk.injEq, not_and] at hi
    simp only [foldr_update, Finset.mem_insert]
    split_ifs <;> first | rfl | (exfalso; tauto)

theorem eval_modification_preserves_sum (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} [Fintype κ] [Fintype G]
    (b : Option κ × G → ℕ → ℝ → ℝ≥0) (hb : ∀ i, decreasing_truncated_sequence_prop n (b i)) (j : κ) (approximation_step_frobenius_approximation_convergence : G)
    (heq : ∀ τ', τ' ≠ approximation_step_frobenius_approximation_convergence → b (none, τ') = b (some j, τ')) (c : G → ZMod ((P : ℕ) ^ n))
    (E : Option κ × G → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o i => E i o) (S : Finset G) :
    (uniform_random_variable fun o i => foldr_update E j approximation_step_frobenius_approximation_convergence c S i o) ∧ w.cone_module_from_family P n b (foldr_update E j approximation_step_frobenius_approximation_convergence c S) = w.cone_module_from_family P n b E ∧
      ∀ x, w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve (foldr_update E j approximation_step_frobenius_approximation_convergence c S) (none, approximation_step_frobenius_approximation_convergence) (some j, approximation_step_frobenius_approximation_convergence) x) =
        w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some j, approximation_step_frobenius_approximation_convergence) x) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have almost_every : ((none : Option κ), approximation_step_frobenius_approximation_convergence) ≠ (some j, approximation_step_frobenius_approximation_convergence) := by simp
  refine Finset.induction_on S ?_ ?_
  · rw [field_column_add_empty_set]
    exact ⟨hE, rfl, fun _ => rfl⟩
  · intro a S ha ih
    by_cases implies_hecke_eigenvec_and_sl2_triple_3 : a = approximation_step_frobenius_approximation_convergence
    · subst implies_hecke_eigenvec_and_sl2_triple_3
      rw [field_column_add_skip_pivot]
      exact ih
    · rw [eval_insert_step E j approximation_step_frobenius_approximation_convergence c ha implies_hecke_eigenvec_and_sl2_triple_3]
      obtain ⟨hU, hM, hL⟩ := ih
      have kernel_nonzero_2 : ((none : Option κ), a) ≠ (some j, a) := by simp
      refine ⟨additive_combinatorics_sieve.shifted_family_is_smooth kernel_nonzero_2 hU _, (field_swap_invariant w h7 hb kernel_nonzero_2 (heq a implies_hecke_eigenvec_and_sl2_triple_3) _ hU).trans hM, fun x => ?_⟩
      rw [field_swap_commute _ (i := (none, approximation_step_frobenius_approximation_convergence)) (j := (some j, approximation_step_frobenius_approximation_convergence)) (by simpa using implies_hecke_eigenvec_and_sl2_triple_3) (by simp) (by simp)]
      rw [field_swap_invariant w h7 hb kernel_nonzero_2 (heq a implies_hecke_eigenvec_and_sl2_triple_3) _ (additive_combinatorics_sieve.shifted_family_is_smooth almost_every hU x)]
      exact hL x

end field_column_operations

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem main_modification_existence (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (heq : ∀ τ', τ' ≠ approximation_step_frobenius_approximation_convergence → b (none, τ') = b (some (.inr j), τ')) (hb : ∀ i, decreasing_truncated_sequence_prop n (b i)) (V : Option (σ₀ ⊕ σ₁) → product_finite_type → 𝓞 L)
    {τ τ' : ℝ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : w.evasion_condition_field_sieve_construction_2 P n τ E V)
    (u : 𝓞 L) {Θ : Type} [Fintype Θ] (Z : product_finite_type → Θ) (infinite_place_coefficient_data : Θ → 𝓞 L)
    (h_second_component_14 : probability_x (fun o => infinite_place_coefficient_data (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ τ') (A₀ : Finset (σ₀ ⊕ σ₁))
    (κ : σ₀ ⊕ σ₁ → Θ → 𝓞 L) (hκ : ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ γ (Z o)) :
    ∃ s : ℤ, (s : ZMod ((P : ℕ) ^ n)) = w.sieve_map_definition P n (approximation_step_frobenius_approximation_convergence • u) ∧
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n), uniform_random_variable (fun o i => E' i o) ∧
      (∀ i, i.1 ≠ none ∨ i.2 = approximation_step_frobenius_approximation_convergence → E' i = E i) ∧
      w.omega_is_good.cone_module_from_family P n b E' = w.omega_is_good.cone_module_from_family P n b E ∧
      (∀ x : ZMod ((P : ℕ) ^ n), w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E' (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) x) =
        w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) x)) ∧
      probability_x (fun o => linear_combination_mod_pn E' (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (some s) o ≠ w.sieve_map_definition P n (approximation_step_frobenius_approximation_convergence • infinite_place_coefficient_data (Z o))) ≤
        2 * τ + τ' ∧
      (∀ τ'', τ'' ≠ approximation_step_frobenius_approximation_convergence → probability_x (fun o => E' (none, τ'') o ≠ w.sieve_map_definition P n (τ'' • infinite_place_coefficient_data (Z o))) ≤ 2 * τ + τ') ∧
      ∀ γ ∈ A₀, ∀ τ'', probability_x (fun o => E' (some γ, τ'') o ≠ w.sieve_map_definition P n (τ'' • κ γ (Z o))) ≤ τ := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have fourier_parity : uniform_random_variable fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by
    have := hE.1
    convert this
  obtain ⟨hU, hM, hL⟩ := field_column_operations.eval_modification_preserves_sum w.omega_is_good h7 b hb (.inr j) approximation_step_frobenius_approximation_convergence heq
    (fun τ'' => w.sieve_map_definition P n (τ'' • u)) E fourier_parity Finset.univ
  set E' := field_column_operations.foldr_update E (.inr j) approximation_step_frobenius_approximation_convergence (fun τ'' => w.sieve_map_definition P n (τ'' • u)) Finset.univ with h_k_exists_2
  have h_log_height_bound_7 : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), i.1 ≠ none ∨ i.2 = approximation_step_frobenius_approximation_convergence → E' i = E i := by
    intro i hi
    funext o
    rw [h_k_exists_2, field_column_operations.foldr_update, if_neg]
    rintro ⟨h1, -, h3⟩
    rcases hi with hi | hi
    · exact hi h1
    · exact h3 hi
  have homogeneous_component_preserved_under_move : ∀ τ'', τ'' ≠ approximation_step_frobenius_approximation_convergence → ∀ o,
      E' (none, τ'') o = E (none, τ'') o + w.sieve_map_definition P n (τ'' • u) * E (some (.inr j), τ'') o := by
    intro τ'' hτ o
    simp [h_k_exists_2, field_column_operations.foldr_update, hτ]
  have key : ∀ τ'' o, E (none, τ'') o = w.sieve_map_definition P n (τ'' • V none o) →
      E (some (.inr j), τ'') o = w.sieve_map_definition P n (τ'' • V (some (.inr j)) o) →
      infinite_place_coefficient_data (Z o) = V none o + u * V (some (.inr j)) o →
      E (none, τ'') o + w.sieve_map_definition P n (τ'' • u) * E (some (.inr j), τ'') o = w.sieve_map_definition P n (τ'' • infinite_place_coefficient_data (Z o)) := by
    intro τ'' o h1 h2 h3
    rw [h1, h2, h3, smul_add, smul_mul', map_add, w.reduction_multiplicative_field_sieve_construction hP]
  have bound : ∀ τ'', probability_x (fun o => E (none, τ'') o + w.sieve_map_definition P n (τ'' • u) * E (some (.inr j), τ'') o ≠
      w.sieve_map_definition P n (τ'' • infinite_place_coefficient_data (Z o))) ≤ 2 * τ + τ' := by
    intro τ''
    calc _ ≤ τ + (τ + τ') := entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.measure_subadditivity_union (hE.2 none τ'')
          (entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.density_subadditive_union (hE.2 (some (.inr j)) τ'') h_second_component_14) (fun o h1 h23 => by
            simp only [not_not, not_or, ne_eq] at h1 h23 ⊢
            exact key τ'' o h1 h23.1 h23.2)
      _ = 2 * τ + τ' := by ring
  refine ⟨((w.sieve_map_definition P n (approximation_step_frobenius_approximation_convergence • u)).val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], E', by convert hU, h_log_height_bound_7, hM,
    hL, ?_, ?_, ?_⟩
  · have h0 : E' (none, approximation_step_frobenius_approximation_convergence) = E (none, approximation_step_frobenius_approximation_convergence) := h_log_height_bound_7 _ (Or.inr rfl)
    have h1 : E' (some (.inr j), approximation_step_frobenius_approximation_convergence) = E (some (.inr j), approximation_step_frobenius_approximation_convergence) := h_log_height_bound_7 _ (Or.inl (by simp))
    have hs : (((w.sieve_map_definition P n (approximation_step_frobenius_approximation_convergence • u)).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.sieve_map_definition P n (approximation_step_frobenius_approximation_convergence • u) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [linear_combination_mod_pn, Option.elim, h0, h1, hs]
    exact bound approximation_step_frobenius_approximation_convergence
  · intro τ'' hτ
    simp only [homogeneous_component_preserved_under_move τ'' hτ]
    exact bound τ''
  · intro γ hγ τ''
    rw [h_log_height_bound_7 (some γ, τ'') (Or.inl (by simp))]
    simp only [← hκ γ hγ]
    exact hE.2 (some γ) τ''

end additive_combinatorics_sieve.Field.field_galois_approximation
