import Proofs.scheme_height_bounds_conjecture
import Proofs.determinant_valuation_bound_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem valuation_inverse_bound_localization_main_results (convolution_shift_identity_witt_vector_measure : local_determinant_valuation_bound) {k ι J : Type} [Field k] [Fintype ι] [Fintype J] (β : Valuation k ℝ≥0)
    (A : ι → J → k) (B : J → ι → k) (κ : k) (hA : ∀ i j, β (A i j) ≤ 1) (hB : ∀ j i, β (B j i) ≤ 1)
    (h : ∀ i i', β (∑ j, A i j * B j i' - if i = i' then κ else 0) < β κ) :
    ∃ σ : ι → J, Function.Injective σ ∧ ∀ i, β κ ^ Fintype.card ι ≤ β (B (σ i) i) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨isEmptyElim, Function.injective_of_subsingleton _, isEmptyElim⟩
  have ceiling_quotient_formula : 0 < β κ := zero_le.trans_lt (h i₀ i₀)
  have drop_first_var_aeval : κ ≠ 0 := (map_ne_zero _).mp ceiling_quotient_formula.ne'
  have d1 := det_valuation_perturbation_bounds.det_norm_eq_one_perturbation β (κ⁻¹ • (Matrix.of A * Matrix.of B)) fun i i' => by
    have : (κ⁻¹ • (Matrix.of A * Matrix.of B)) i i' - (if i = i' then 1 else 0) =
        (∑ j, A i j * B j i' - if i = i' then κ else 0) / κ := by
      split_ifs <;> simp [Matrix.mul_apply, field]
    rw [this, map_div₀, div_lt_one ceiling_quotient_formula]
    exact h i i'
  rw [Matrix.det_smul, map_mul, map_pow, map_inv₀, inv_pow, inv_mul_eq_one₀ (pow_pos ceiling_quotient_formula _).ne'] at d1
  obtain ⟨σ, s1, s2⟩ := convolution_shift_identity_witt_vector_measure k ι J β (.of A) (.of B) hA ((map_ne_zero β).mp (d1 ▸ (pow_pos ceiling_quotient_formula _).ne'))
  rw [← d1, Matrix.det_apply] at s2
  by_contra hc
  refine s2.not_gt (β.map_sum_lt (pow_pos ceiling_quotient_formula _).ne' fun π _ => ?_)
  obtain ⟨i, hi⟩ := not_forall.mp fun h => hc ⟨σ ∘ π, s1.comp π.injective, h⟩
  have : β (∏ i, B (σ (π i)) i) < β κ ^ Fintype.card ι := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => hB _ _)).trans_lt (not_le.mp hi)
  rcases Int.units_eq_one_or π.sign with e | e <;> simpa [e] using this

section

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)
  {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (E : Finset S.dependent_pair_type)

structure local_data_structure_localization_main_results (l : ℕ → S.dependent_pair_type → F →ₗ[Ω] Ω) (c : S.dependent_pair_type → Ω) (g : ℕ → S.dependent_pair_type → F) : Prop where
  size : ∀ β ∈ E, c β ≠ 0 ∧ b (c β) = M.v (S.H_dominates_image β).1 (M.par β)
  le : ∀ β ∈ E, ∀ n, ∀ φ ∈ bounded_degree_set X b n, b (l n β φ) ≤ 1
  iff : ∀ β ∈ E, ∀ n, ∀ φ ∈ bounded_degree_set X b n, ∀ e, b e ≤ 1 →
    (par_span_condition M β (φ * M.gen X β ^ n - algebraMap Ω F e) ↔ b (l n β φ - e) ≤ b (c β))
  mul : ∀ β ∈ E, ∀ n n', ∀ φ ∈ bounded_degree_set X b n, ∀ ψ ∈ bounded_degree_set X b n', b (l (n + n') β (φ * ψ) - l n β φ * l n' β ψ) ≤ b (c β)
  dual : ∀ β ∈ E, ∀ n ≥ 2, g n β ∈ bounded_degree_set X b n ∧ ∀ β' ∈ E, b (l n β' (g n β) - if β' = β then 1 else 0) ≤ b (c β')

variable {X b M E} {l : ℕ → S.dependent_pair_type → F →ₗ[Ω] Ω} {c : S.dependent_pair_type → Ω} {g : ℕ → S.dependent_pair_type → F}

omit [Algebra L Ω] in
theorem local_data_structure_localization_main_results.split (h : local_data_structure_localization_main_results X b M E l c g) {n : ℕ} (hn : 2 ≤ n) (hb : bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (bounded_degree_set X b n) ⊆ bounded_degree_set X b n)
    {P : Finset S.dependent_pair_type} (hP : P ⊆ E) (e : S.dependent_pair_type → Ω) (he : ∀ β ∈ P, b (e β) ≤ 1) {φ : F} (hφ : φ ∈ bounded_degree_set X b n) :
    φ - ∑ β ∈ P, e β • g n β ∈ bounded_degree_set X b n ∧ ∀ β' ∈ E, b (l n β' φ - if β' ∈ P then e β' else 0) ≤ b (c β') →
      par_span_condition M β' ((φ - ∑ β ∈ P, e β • g n β) * M.gen X β' ^ n) := by
  have m : φ - ∑ β ∈ P, e β • g n β ∈ bounded_degree_set X b n := hb (by
    rw [sub_eq_add_neg, ← neg_one_smul Ω]
    exact construction_additive (element_in_span_localization_main_results hφ) (negative_part_smul (by simp) (weighted_sum_linearity _ _ fun β hβ =>
      negative_part_smul (he β hβ) (element_in_span_localization_main_results (h.dual β (hP hβ) n hn).1))))
  refine ⟨m, fun β' h' h1 => ?_⟩
  have := (h.iff β' h' n _ m 0 (by simp)).mpr (by
    have : l n β' (φ - ∑ β ∈ P, e β • g n β) - 0 = (l n β' φ - if β' ∈ P then e β' else 0) -
        ∑ β ∈ P, e β * (l n β' (g n β) - if β' = β then 1 else 0) := by
      simp [mul_sub]
    rw [this]
    refine b.map_sub_le h1 (b.map_sum_le fun β hβ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left' (he β hβ)).trans ((h.dual β (hP hβ) n hn).2 β' h'))
  simpa using this

end

def local_existence_statement : Prop := frame_valuation_uniform_property fun _ _ _ _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ E, single_map_equivalence_data S E → ∃ l c g, local_data_structure_localization_main_results X b M E l c g

theorem local_existence_main (T : hypotheses) (hb : local_graded_module_axiom) (hI : local_ideal_axiom) (hm : valuation_zero_splitting) (hx : global_zeta_properties) : local_existence_statement := by
  intro L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE
  have hC := T.extended_scheme_structure_instance.def_X
  have interleaved_element_construction := hb L Ω F t₀ hB X b S M hM.pre
  have id := hI L Ω F t₀ hB X b S M hM.pre
  have nd : ∀ β ∈ E, β ∈ S.count_in_N := fun β h => (Finset.mem_filter.mp (hE.1 h)).1
  choose! l l1 q_times_H1_times_exp_le_H1_pi using hm L Ω F t₀ hB X b S M hM.pre
  choose c hc using fun β : S.dependent_pair_type => hM.group (S.H_dominates_image β).1 (M.par β)
  choose! g g1 g2 using fun n hn => hx L Ω F t₀ hB hg X b S M hM hS n hn E hE
  have H1_pi_plus_terms_le_exp_T : ∀ β ∈ E, ∀ e, l β (algebraMap Ω F e) = e := fun β h e => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, l1 β (nd β h), smul_eq_mul, mul_one]
  have cp_log_q_times_H1_pi_le_q_times : ∀ β ∈ E, ∀ a ∈ M.computable_with_exp_bound β, b.1 (l β a) ≤ 1 := fun β hβ a h => by
    simpa using b.1.map_add_le (q_times_H1_times_exp_le_H1_pi β (nd β hβ) a h).1.le (b.b_algebraMap_le_one (M.ev β a))
  have counting_function_upper_bound_choice_cardinality_bounds : ∀ β ∈ E, ∀ a ∈ M.computable_with_exp_bound β, ∀ e, b.1 e ≤ 1 → (par_span_condition M β (a - algebraMap Ω F e) ↔ b.1 (l β a - e) ≤ b.1 (c β)) :=
    fun β hβ a h e he => by
      rw [(q_times_H1_times_exp_le_H1_pi β (nd β hβ) _ ((M.ring hC β).sub_mem h (M.alg_map_mem_valuation_ideal hC hM.tocompatible_valuation_axioms β he))).2, map_sub, H1_pi_plus_terms_le_exp_T β hβ, hc]
  refine ⟨fun n β => l β ∘ₗ LinearMap.mulRight Ω (M.gen X β ^ n), c, g, fun β _ => ⟨fun h => ?_, (hc β).symm⟩,
    fun β h n φ hφ => cp_log_q_times_H1_pi_le_q_times β h _ (((interleaved_element_construction n).1 φ).mp hφ β), fun β h n φ hφ => counting_function_upper_bound_choice_cardinality_bounds β h _ (((interleaved_element_construction n).1 φ).mp hφ β),
    fun β h n n' φ hφ ψ hψ => ?_, fun β h n hn => ⟨g1 n hn β h, fun β' h' => ?_⟩⟩
  · have := hc β
    rw [h, map_zero, map_eq_zero] at this
    simpa [this] using (T.loc.coord L Ω F t₀ hB X b S M hM.pre β).2.2.1
  · have m := ((interleaved_element_construction n).1 φ).mp hφ β
    have m' := ((interleaved_element_construction n').1 ψ).mp hψ β
    refine (counting_function_upper_bound_choice_cardinality_bounds β h _ (((interleaved_element_construction _).1 _).mp ((interleaved_element_construction n).2.2.2 n' ⟨φ, hφ, ψ, hψ, rfl⟩) β) _
      (by simpa using mul_le_one' (cp_log_q_times_H1_pi_le_q_times β h _ m) (cp_log_q_times_H1_pi_le_q_times β h _ m'))).mp ?_
    convert (id β).2.2.1 _ _ ((id β).2.2.2.1 _ m _ ((counting_function_upper_bound_choice_cardinality_bounds β h _ m' _ (cp_log_q_times_H1_pi_le_q_times β h _ m')).mpr (by simp)))
      ((id β).2.2.2.1 _ (M.alg_map_mem_valuation_ideal hC hM.tocompatible_valuation_axioms β (cp_log_q_times_H1_pi_le_q_times β h _ m')) _ ((counting_function_upper_bound_choice_cardinality_bounds β h _ m _ (cp_log_q_times_H1_pi_le_q_times β h _ m)).mpr (by simp)))
      using 1
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, map_mul]
    ring
  · refine (counting_function_upper_bound_choice_cardinality_bounds β' h' _ (((interleaved_element_construction n).1 _).mp (g1 n hn β h) β') _ (by split_ifs <;> simp)).mp ?_
    simpa [apply_ite (algebraMap Ω F)] using g2 n hn β h β' h'

end bounded_height_framework.scheme_height_bounds.Loc
