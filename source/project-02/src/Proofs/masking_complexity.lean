module

public import Proofs.involution_swap_reps
public import Proofs.diophantine_approx_bound
public import Proofs.bounded_rank_factorization_2

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : parameter_tuple_circuit_complexity_encoding}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (indexed_product_type (Bool ⊕ R) w ⊕ Bool × L → F) → nnreal_weighted_index} {c : J → Option (Bool × Fin τ) → F}

structure masking_structure (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (γ : ℝ) (A : Bool → (indexed_product_type (Bool ⊕ R) w ⊕ Bool × L → F) → nnreal_weighted_index) : Prop where
  mask : support_condition_masking_complexity_framework A
  local_factor_ld : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → frame_derivative_formula a ≤ 1
  triangular_map : ∀ y : Bool × Bool × L → F, derivation_on_polynomial_ring D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, is_unit_of_is_unit_submodule (boolean_component_spec a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, is_data_bundle (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * frame_derivative_formula a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def haar_measure_def {T : Type} (y : (J × subexponential_growth (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma unique_preimage_when_weight_le_one {a : Bool ⊕ R → F} (h : frame_derivative_formula a ≤ 1) : ∃ t, ∀ t', boolean_component_spec a t' ↔ t' = t := by
  have two : ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1) := fun ⟨h0, h1⟩ => by
    have : frame_derivative_formula a = 2 := by simp [frame_derivative_formula, wt, card_filter, -sum_boole, h0, h1]
    omega
  rcases field_element_is_zero_or_one (a (.inl false)) with h0 | h0 <;> rcases field_element_is_zero_or_one (a (.inl true)) with h1 | h1
  · exact ⟨none, by rintro (_ | _ | _) <;> simp [boolean_component_spec, h0, h1]⟩
  · exact ⟨some true, by rintro (_ | _ | _) <;> simp [boolean_component_spec, h0, h1]⟩
  · exact ⟨some false, by rintro (_ | _ | _) <;> simp [boolean_component_spec, h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ two

lemma masking_structure.exp (h : masking_structure D i p γ A) : subexponential_growth_ultrafilter_limit_independence D i p 1 0
    (fun y : Bool × Bool × L → F => is_unit_of_is_unit_submodule (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : indexed_product_type (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (subexponential_growth_ultrafilter_limit_independence.multiset_nil h.triangular_map).congr (fun _ => rfl) fun y n => ?_
  simp only [sum_split_sum_type_circuit_complexity_encoding_2 (U := Bool ⊕ R), Sum.elim_inl]
  have swap : ∀ (S : (Bool ⊕ R → F) → nnreal_weighted_index) (I : optional_bool → nnreal_weighted_index),
      ∑ t, I t * ∑ a, is_unit_of_is_unit_submodule (boolean_component_spec a t) * S a = ∑ a, (∑ t, I t * is_unit_of_is_unit_submodule (boolean_component_spec a t)) * S a := fun S I => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (is_unit_of_is_unit_submodule ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t, ht⟩ := unique_preimage_when_weight_le_one (h.local_factor_ld _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht, mul_comm _ (is_unit_of_is_unit_submodule (_ = t)), sum_ite_eq_right]
  simp only [(ht t).2 rfl _, bool_to_field_eq_one_iff_circuit_complexity_encoding_3]

lemma precompose_masking_complexity_framework {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → nnreal_weighted_index} {f' : X → B → nnreal_weighted_index} {n : X → B → Bool → ℕ}
    (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (r : X' → X) :
    subexponential_growth_ultrafilter_limit_independence D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma intro_unit (h : masking_structure D i p γ A) (C : permutation_coding_structure π) (r : J × Bool) : subexponential_growth_ultrafilter_limit_independence D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      is_unit_of_is_unit_submodule (∀ b k, X (cond b (C.swap_pair r) r) (false, k) = X (cond (!b) (C.swap_pair r) r) (true, k)))
    (fun X μ => C.scaled_y0 A X r μ) fun _ μ b => if C.swap_pair r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases n : C.swap_pair r = r
  · refine ((subexponential_growth_ultrafilter_limit_independence.const (m := 0) (f := fun X : J × Bool → Bool × L → F => is_unit_of_is_unit_submodule (∀ k, X r (false, k) = X r (true, k)))
      (fun _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain) fun _ => weight_valuation_le_one _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [permutation_coding_structure.scaled_y0, n, ← mul_sum, card_conj]
  · refine (precompose_masking_complexity_framework h.exp fun X q => X (cond q.1 (C.swap_pair r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [permutation_coding_structure.scaled_y0, n, ite_false, Ne, not_false_eq_true, true_and]

lemma cond_swap_equivalence (C : permutation_coding_structure π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.homogeneous_eval_membership_relation) b k, X (cond b (C.swap_pair r) r) (false, k) = X (cond (!b) (C.swap_pair r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.swap_pair p) (true, k) := by
  refine ⟨fun h p => ?_, fun h r b => ?_⟩
  · rcases C.rep_is_p_or_swap_p p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t, C.swap_involutive_involution_swap_representatives] using h (C.rep p) true
  · cases b
    exacts [h r, by simpa [C.swap_involutive_involution_swap_representatives] using h (C.swap_pair r)]

lemma count_matching_pairs_via_change (hk : card J ≤ 2 ^ k) (C : permutation_coding_structure π) (m : J × Bool → indexed_product_type (Bool ⊕ R) w → F) (b) :
    haar_measure_def (C.lift_to_pair_construction e₁ e₂ e₃ c m) b = #{p : J × Bool | C.first_coord_increases p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [permutation_coding_structure.lift_to_pair_construction, eval_inl_true_case e₁ e₂ e₃ hk, eval_inl_false_equals_hermitian_ratio e₁ e₂ e₃ hk, bool_to_field_eq_one_iff_circuit_complexity_encoding_3, Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.increases_implies_not_fixed t])

lemma count_matching_pairs_sum_form (hk : card J ≤ 2 ^ k) (C : permutation_coding_structure π) (μ : C.homogeneous_eval_membership_relation → indexed_product_type (Bool ⊕ R) w → F) (b) :
    haar_measure_def (C.lift_to_pair_construction e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.homogeneous_eval_membership_relation, if C.swap_pair r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  rw [count_matching_pairs_via_change e₁ e₂ e₃ hk, card_filter, sum_pair C.swap_properties]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_swap_invariant, C.rep_section]
  by_cases n : C.swap_pair r = r
  · simp [n, r.2]
  · have := (C.increases_toggles_under_sigma (mt (C.swap_eq_iff_sigma_eq _).2 n)).2 r.2
    simp only [n, r.2, Ne]
    simp [permutation_coding_structure.swap_pair, this]

theorem main_theorem_masking_complexity_framework_2 (hk : card J ≤ 2 ^ k) (h : masking_structure D i p γ A) (hc : auxiliary_structure_hensel_lift_main_2 c π) :
    subexponential_growth_ultrafilter_limit_independence D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => is_unit_of_is_unit_submodule (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => multivariate_eval e₁ e₂ e₃ A c x y * pair_type_of_A_F y) fun _ y => haar_measure_def y := by
  obtain ⟨C⟩ := nonempty_construction_exists π
  refine (((subexponential_growth_ultrafilter_limit_independence.finprod_2 fun r : C.homogeneous_eval_membership_relation => intro_unit h C r).derivative_region (m' := card J * card L) (fun _ _ => 1) additivity_defect
    (fun _ _ => is_sign_type_value.multiset_nil.poly_range_in_domain) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul, prod_ite_eq_ite_all, cond_swap_equivalence, symmetry_condition_reindexing C]
  · simp only [weighted_sum_reindexing e₁ e₂ e₃ hk h.mask hc C, Fintype.sum_prod_type, one_mul, funext (count_matching_pairs_sum_form e₁ e₂ e₃ hk C _)]

theorem weight_bound_by_count_masking_complexity_framework_2 (hk : card J ≤ 2 ^ k) (h : support_condition_masking_complexity_framework A) (hc : auxiliary_structure_hensel_lift_main_2 c π) {x y}
    (n : multivariate_eval e₁ e₂ e₃ A c x y * pair_type_of_A_F y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * haar_measure_def y b := by
  obtain ⟨C⟩ := nonempty_construction_exists π
  obtain ⟨m, hm, rfl⟩ := nonzero_coefficient_implies_existence e₁ e₂ e₃ hk h hc C n
  rw [count_matching_pairs_via_change e₁ e₂ e₃ hk, two_mul]
  refine (card_le_card (t := _ ∪ image C.swap_pair _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter, mem_univ, true_and, permutation_coding_structure.lift_to_pair_construction, eval_inl_true_case e₁ e₂ e₃ hk, Option.elim] at hr
  have ne : C.σ r.2 r.1 ≠ r.1 := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul_eq_one hr)
  rw [indicator_of_true ne, one_mul] at hr
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
  by_cases t : C.first_coord_increases r.2 r.1
  · exact .inl ⟨t, hr⟩
  · exact .inr ⟨C.swap_pair r, ⟨(C.increases_toggles_under_sigma ne).2 t, by rw [← hm]; exact hr⟩, C.swap_involutive_involution_swap_representatives r⟩

theorem existence_of_rho_masking_complexity_framework (hk : card J ≤ 2 ^ k) (h : support_condition_masking_complexity_framework A) (hc : auxiliary_structure_hensel_lift_main_2 c π) : ∃ ρ : J → Bool → F, ∀ x y,
    multivariate_eval e₁ e₂ e₃ A c x y * pair_type_of_A_F y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := nonempty_construction_exists π
  refine ⟨fun j s => is_unit_of_is_unit_submodule (C.first_coord_increases s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := nonzero_coefficient_implies_existence e₁ e₂ e₃ hk h hc C n
  exact eval_inl_false_equals_hermitian_ratio e₁ e₂ e₃ hk C ..

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.transcendence_height_bounds
