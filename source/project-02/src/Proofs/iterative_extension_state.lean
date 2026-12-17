import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity
import Proofs.encoding_approx_entropy

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function transcendence_basis_structure twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.scale_params (canonical_choice)

namespace decomposition_data_entropy_decomposition_determinant

structure partial_rref_form (A : masking_structure) (n : ℕ) (𝒮 : Type) where
  V : Type
  R : Type
  fintype_v : Fintype V
  decidable_eq_val : DecidableEq V
  fintype_ring : Fintype R
  decidable_eq_r : DecidableEq R
  Z : V → integer_valued_function
  z : V → ℝ
  w : R → 𝒮 ⊕ V → A.computable_with_exp_bound
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ
  I : Finset pair_index_type_entropy_decomposition_determinant

attribute [local instance] partial_rref_form.fintype_v partial_rref_form.decidable_eq_val partial_rref_form.fintype_ring partial_rref_form.decidable_eq_r

variable {A : masking_structure} {n : ℕ} {𝒮 : Type} [Fintype 𝒮] [DecidableEq 𝒮]

def valid_extension_condition (K : valuation_system_axioms A n) (Z₀ : 𝒮 → integer_valued_function) (z₀ : 𝒮 → ℝ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (s : partial_rref_form A n 𝒮)
    (p : exists_renaming_subgroup × (s.V → integer_valued_function) × Finset pair_index_type_entropy_decomposition_determinant) : Prop :=
  is_fixed_by_group_element I₀ p.1 ∧ Disjoint I₀ p.2.2 ∧ (∀ α, DependsOn (Sum.elim s.Z p.2.1 α) (p.2.2 : Set pair_index_type_entropy_decomposition_determinant)) ∧
    (∀ P, matrix_nonsingularity_mod_p P fun α => bilinear_extension_sum s.w α ∘ Sum.inr) ∧
    transcendence_basis_structure (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (Sum.elim z₀ (Sum.elim s.z s.z)) 0 ∧
    K.circuit_decomposition_def (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (bilinear_extension_sum s.w) (sum_elim_coeff s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    kernel_induced_distance K.S (sum_elim_coeff s.a s.a) 0 = √2 * kernel_induced_distance K.S s.a 0

open Classical in
def indicator_one (K : valuation_system_axioms A n) (Z₀ : 𝒮 → integer_valued_function) (z₀ : 𝒮 → ℝ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (s : partial_rref_form A n 𝒮) :
    exists_renaming_subgroup × (s.V → integer_valued_function) × Finset pair_index_type_entropy_decomposition_determinant :=
  if h : ∃ p, valid_extension_condition K Z₀ z₀ I₀ s p then h.choose else (1, s.Z, s.I)

theorem choose_extension_satisfies {K : valuation_system_axioms A n} {Z₀ : 𝒮 → integer_valued_function} {z₀ : 𝒮 → ℝ} {I₀ : Finset pair_index_type_entropy_decomposition_determinant}
    {s : partial_rref_form A n 𝒮} (h : ∃ p, valid_extension_condition K Z₀ z₀ I₀ s p) :
    valid_extension_condition K Z₀ z₀ I₀ s (indicator_one K Z₀ z₀ I₀ s) := by
  unfold indicator_one
  split
  · next h' => exact h'.choose_spec
  · contradiction

theorem identity_is_good (I₀ : Finset pair_index_type_entropy_decomposition_determinant) : is_fixed_by_group_element I₀ 1 := by
  unfold is_fixed_by_group_element
  exact probabilistic_independence_bounds.rename_fixes_iff_kernel.mpr (one_mem _)

theorem extension_first_component_satisfies (K : valuation_system_axioms A n) (Z₀ : 𝒮 → integer_valued_function) (z₀ : 𝒮 → ℝ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant)
    (s : partial_rref_form A n 𝒮) : is_fixed_by_group_element I₀ (indicator_one K Z₀ z₀ I₀ s).1 := by
  unfold indicator_one
  split
  · next h => exact h.choose_spec.1
  · exact identity_is_good I₀

def next (K : valuation_system_axioms A n) (Z₀ : 𝒮 → integer_valued_function) (z₀ : 𝒮 → ℝ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (s : partial_rref_form A n 𝒮) :
    partial_rref_form A n 𝒮 where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  fintype_v := inferInstance
  decidable_eq_val := inferInstance
  fintype_ring := inferInstance
  decidable_eq_r := inferInstance
  Z := Sum.elim s.Z (indicator_one K Z₀ z₀ I₀ s).2.1
  z := Sum.elim s.z s.z
  w := bilinear_extension_sum s.w
  a := sum_elim_coeff s.a s.a
  y := s.y ⊞₂ (indicator_one K Z₀ z₀ I₀ s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1
  I := (indicator_one K Z₀ z₀ I₀ s).2.2

def iterate_state (K : valuation_system_axioms A n) (Z₀ : 𝒮 → integer_valued_function) (z₀ : 𝒮 → ℝ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (s₀ : partial_rref_form A n 𝒮) :
    ℕ → partial_rref_form A n 𝒮
  | 0 => s₀
  | l + 1 => next K Z₀ z₀ I₀ (iterate_state K Z₀ z₀ I₀ s₀ l)

structure state_invariant_iterative_extension_state_invariant_3 (K : valuation_system_axioms A n) (Z₀ : 𝒮 → integer_valued_function) (z₀ : 𝒮 → ℝ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (N : ℕ)
    (g : ℝ) (l : ℕ) (s : partial_rref_form A n 𝒮) : Prop where
  indexed_family_indep : transcendence_basis_structure (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 0
  size : ∀ α, K.growth_rate_param ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  disjoint_spans_preserved : Disjoint I₀ s.I
  dep : ∀ α, DependsOn (s.Z α) (s.I : Set pair_index_type_entropy_decomposition_determinant)
  frame : ∀ P, matrix_nonsingularity_mod_p P fun α => s.w α ∘ Sum.inr
  rep : K.circuit_decomposition_def (Sum.elim Z₀ s.Z) s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.scaled_lambda 60 + 1)
  haar_measure_def : s.c + 1 = 2 ^ (l + 1)
  gram : kernel_induced_distance K.S s.a 0 = √2 ^ l * g

theorem two_pow_leq_growth {K : valuation_system_axioms A n} (hK : K.arithmetic_intersection_structure) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem invariant_preserved_one_step {K : valuation_system_axioms A n} (hK : K.arithmetic_intersection_structure) (hD : extension_with_disjoint_dependence) {Z₀ : 𝒮 → integer_valued_function} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset pair_index_type_entropy_decomposition_determinant} (zero_set_exists : ∀ s, DependsOn (Z₀ s) (I₀ : Set pair_index_type_entropy_decomposition_determinant)) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : partial_rref_form A n 𝒮} (hl : l < K.j₀) (I : state_invariant_iterative_extension_state_invariant_3 K Z₀ z₀ I₀ N g l s) :
    state_invariant_iterative_extension_state_invariant_3 K Z₀ z₀ I₀ N g (l + 1) (next K Z₀ z₀ I₀ s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := two_pow_leq_growth hK hl
    have h₂ := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.haar_measure_def]
  obtain ⟨g', Z', I', hk, hdisj, not_indep_x, hframe, h_trans_basis, hrep, gram_det_result⟩ :=
    hD K hK Z₀ s.Z z₀ s.z I₀ s.I s.w s.a s.y s.e 100 s.c I.indexed_family_indep I.disjoint_spans_preserved zero_set_exists I.dep I.frame I.rep hc
  obtain ⟨_, d₁, e₁, f₁, c₁, r₁, g₁⟩ :=
    choose_extension_satisfies ⟨(g', Z', I'), hk, hdisj, not_indep_x, hframe, h_trans_basis, hrep, gram_det_result⟩
  refine ⟨c₁, ?_, ?_, d₁, e₁, f₁, r₁, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.scaled_lambda 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.haar_measure_def]
  · change kernel_induced_distance K.S (sum_elim_coeff s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [g₁, I.gram, pow_succ]
    ring

theorem invariant_holds_all_levels {K : valuation_system_axioms A n} (hK : K.arithmetic_intersection_structure) (hD : extension_with_disjoint_dependence) {Z₀ : 𝒮 → integer_valued_function} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset pair_index_type_entropy_decomposition_determinant} (zero_set_exists : ∀ s, DependsOn (Z₀ s) (I₀ : Set pair_index_type_entropy_decomposition_determinant)) {N : ℕ} {g : ℝ}
    {s₀ : partial_rref_form A n 𝒮} (h₀ : state_invariant_iterative_extension_state_invariant_3 K Z₀ z₀ I₀ N g 0 s₀) :
    ∀ l ≤ K.j₀, state_invariant_iterative_extension_state_invariant_3 K Z₀ z₀ I₀ N g l (iterate_state K Z₀ z₀ I₀ s₀ l)
  | 0, _ => h₀
  | l + 1, hl => invariant_preserved_one_step hK hD zero_set_exists hl (invariant_holds_all_levels hK hD zero_set_exists h₀ l (Nat.le_of_succ_le hl))

theorem final_bound_iterative_extension_state_invariant_3 {K : valuation_system_axioms A n} (hK : K.arithmetic_intersection_structure) (hM : all_kernels_are_good) (hB : exponential_pi_parameter_bounds) (hR : approximation_distance_and_norm_bounds)
    {Z₀ : 𝒮 → integer_valued_function} {z₀ : 𝒮 → ℝ} {I₀ : Finset pair_index_type_entropy_decomposition_determinant} (hz₀ : ∀ s, K.growth_rate_param ≤ z₀ s)
    (hS : Fintype.card 𝒮 ≤ K.Q ^ 15 * 2 ^ K.r) {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ}
    {l : ℕ} {s : partial_rref_form A n 𝒮} (hl : l ≤ K.j₀) (I : state_invariant_iterative_extension_state_invariant_3 K Z₀ z₀ I₀ N g l s) :
    K.good_sequence_condition_witness_weighted_valuation (K.Q ^ 43) s.y ∧ norm_from_origin s.y.shift_by_neg_mean ≤ √2 ^ l * g + 2 ^ l * (2 * K.scaled_lambda 60) := by
  have h₄ := two_pow_leq_growth hK hl
  have h_indep_e4_e3 := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 42) (j := 43) (by norm_num)
  have pow_le_pow_3 := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 42) (j := 59) (by norm_num)
  have h_q_pow_le := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 57) (j := 60) (by norm_num)
  have fiber_count_indexed := I.haar_measure_def
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card (𝒮 ⊕ s.V) ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h_in_span_2 : Fintype.card s.V ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      I.card.trans (Nat.mul_le_mul_left _ hN)
    have house_one_le_one_house_function_and_theta_polynomials : K.Q ^ 15 * 2 ^ K.r ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    calc Fintype.card (𝒮 ⊕ s.V) = Fintype.card 𝒮 + Fintype.card s.V := Fintype.card_sum
      _ ≤ 2 ^ (l + 1) * (K.Q ^ 15 * 2 ^ K.r) := by rw [pow_succ]; nlinarith
      _ ≤ 4 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ h₄
      _ = 4 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r :=
        Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)] : 4 * K.Q ^ 57 ≤ K.Q ^ 60)
  have hsize : ∀ α, K.growth_rate_param ≤ Sum.elim z₀ s.z α := by
    rintro (α | α)
    · exact hz₀ α
    · exact I.size α
  have weighted_monomial_function := ((hB K hK).1 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 10 I.indexed_family_indep hsize hcard
    (by norm_num)).1
  have h_red := (hR K hK (Sum.elim Z₀ s.Z) s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c weighted_monomial_function I.rep
    I.rep (by norm_num) (by norm_num) (by linarith)).2.2.1
  have positive_definite_lattice_reduction_holds := hK.w_ge_one_bounded (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left positive_definite_lattice_reduction_holds h2
  have h_sum_bound_4 := I.err
  rw [I.gram] at h_red
  linarith [(abs_sub_le_iff.1 h_red).1]

section Split
variable {K : valuation_system_axioms A n} {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ]

def split (K : valuation_system_axioms A n) (σ : Type) :
    {l : σ × K.C // l.2 ≠ ∅} ⊕ {l : σ × K.C // ¬l.2 ≠ ∅} ≃ σ × K.C :=
  Equiv.sumCompl fun l : σ × K.C => l.2 ≠ ∅

theorem card_bound_sigma (p : σ × K.C → Prop) [DecidablePred p] :
    Fintype.card {l // p l} ≤ Fintype.card σ * 2 ^ K.r := by
  refine (Fintype.card_subtype_le p).trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_finset]

theorem eval_on_subtype_eq (P : A.pair_type_of_A_F) :
    matrix_nonsingularity_mod_p P fun (α : σ) (x : {l : σ × K.C // ¬l.2 ≠ ∅}) => K.row_at_label σ α x.1 := by
  refine Fintype.linearIndependent_iff.2 fun g hg α => ?_
  have h := congrFun hg ⟨(α, ∅), by simp⟩
  have hr : ∀ β, K.row_at_label σ β (α, ∅) = if α = β then 1 else 0 := fun β => by
    simp only [valuation_system_axioms.row_at_label, valuation_system_axioms.row]
    split_ifs <;> simp_all [K.h_mon_empty_eq_one]
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.of_apply, hr] at h
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)] at h
  simpa using h

theorem iterate_composition_equiv {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) (Z : σ × K.C → integer_valued_function) :
    twisted_all_steps_in_complement (transformed_process 1 Z) (canonical_choice (fun v => v ∘ e.symm) (Z ∘ e)) ((0 : ℕ) * K.π) := by
  have h : ∀ ω, ¬∃ x, transformed_process 1 Z x ω ≠ canonical_choice (fun v => v ∘ e.symm) (Z ∘ e) x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [transformed_process, canonical_choice, probabilistic_independence_bounds.rename_fixes_iff_kernel.mpr (one_mem _), Function.comp_apply,
      Equiv.apply_symm_apply]
    first | rfl | simp
  simp only [twisted_all_steps_in_complement, Nat.cast_zero, zero_mul]
  exact (probabilistic_independence_bounds.independent_family_measure.measure_of_false h).le

theorem equiv_conjugation_identity {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) :
    compatible_weight_transfer (fun v => v ∘ e.symm) (K.row_at_label σ) (fun α => K.row_at_label σ α ∘ e) := by
  refine ⟨⟨fun _ _ => rfl, fun u => ⟨u ∘ e, by funext l; simp⟩⟩, fun α v => ?_⟩
  simp only [submodule_2]
  rw [← Equiv.sum_comp e]
  simp

end Split

end decomposition_data_entropy_decomposition_determinant

open decomposition_data_entropy_decomposition_determinant in
theorem partition_extension_structure_holds : partition_extension_structure := by
  intro hM hRK hB hR hD A n K hK σ _ _ _ Z z I₀ I a y h_trans_basis hcard hdisj h_card_2 not_indep_x hrep
  let e := split K σ
  let Z₀ : {l : σ × K.C // l.2 ≠ ∅} → integer_valued_function := fun s => Z s.1
  let z₀ : {l : σ × K.C // l.2 ≠ ∅} → ℝ := fun s => K.shifted_value z s.1
  let s₀ : partial_rref_form A n {l : σ × K.C // l.2 ≠ ∅} :=
    ⟨{l : σ × K.C // ¬l.2 ≠ ∅}, σ, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => Z x.1, fun x => K.shifted_value z x.1, fun α => K.row_at_label σ α ∘ e, a, y, K.scaled_lambda 60, 1, I⟩
  have h_comap_ker : Sum.elim Z₀ s₀.Z = Z ∘ e := by
    funext x
    cases x <;> rfl
  have h_pos_im : Sum.elim z₀ s₀.z = K.shifted_value z ∘ e := by
    funext x
    cases x <;> rfl
  have h_continuous_bound : Fintype.card σ * 2 ^ K.r ≤ K.Q ^ 15 * 2 ^ K.r := Nat.mul_le_mul_right _ hcard
  have zero_set_exists : ∀ s, DependsOn (Z₀ s) (I₀ : Set pair_index_type_entropy_decomposition_determinant) := by
    rintro ⟨⟨α, c⟩, hc⟩
    exact h_card_2 α c hc
  have approx_sum_combo : transcendence_basis_structure (Sum.elim Z₀ s₀.Z) (Sum.elim z₀ s₀.z) 0 := by
    rw [h_comap_ker, h_pos_im]
    exact bounded_height_framework.E.tree_node_tree_pullback_submodule.restated_encoding_approximation_entropy_2 Z (K.shifted_value z) 0 h_trans_basis e.toEmbedding
  have h_rep_zero : K.circuit_decomposition_def (Sum.elim Z₀ s₀.Z) s₀.w a y (K.scaled_lambda 60) 100 1 := by
    rw [h_comap_ker]
    have h := (hRK K hK Z (K.row_at_label σ)).carry (Z ∘ e) (fun v => v ∘ e.symm)
      (fun α => K.row_at_label σ α ∘ e) 1 a y (K.scaled_lambda 60) 100 0 1 h_trans_basis.1 (iterate_composition_equiv e Z) (equiv_conjugation_identity e)
      (by simpa using hrep)
    simpa using h
  have h₀ : state_invariant_iterative_extension_state_invariant_3 K Z₀ z₀ I₀ (K.Q ^ 15 * 2 ^ K.r) (kernel_induced_distance K.S a 0) 0 s₀ :=
    { indexed_family_indep := approx_sum_combo
      size := fun _ => le_max_left _ _
      card := by
        show Fintype.card {l : σ × K.C // ¬l.2 ≠ ∅} ≤ 2 ^ 0 * (K.Q ^ 15 * 2 ^ K.r)
        rw [_root_.pow_zero, one_mul]
        exact (card_bound_sigma (K := K) (fun l : σ × K.C => ¬l.2 ≠ ∅)).trans h_continuous_bound
      disjoint_spans_preserved := hdisj
      dep := by
        rintro ⟨⟨α, c⟩, hc⟩
        simp only [not_not] at hc
        subst hc
        exact not_indep_x α
      frame := eval_on_subtype_eq
      rep := h_rep_zero
      err := by simp [s₀]
      haar_measure_def := by simp [s₀]
      gram := by simp [s₀] }
  refine ⟨fun l => (iterate_state K Z₀ z₀ I₀ s₀ l).y, fun l => (indicator_one K Z₀ z₀ I₀ (iterate_state K Z₀ z₀ I₀ s₀ l)).1,
    fun l => extension_first_component_satisfies K Z₀ z₀ I₀ _, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact final_bound_iterative_extension_state_invariant_3 hK hM hB hR (fun _ => le_max_left _ _)
    ((card_bound_sigma (K := K) (fun l : σ × K.C => l.2 ≠ ∅)).trans h_continuous_bound) le_rfl hl
    (invariant_holds_all_levels hK hD zero_set_exists h₀ l hl)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
