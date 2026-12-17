module
public import Proofs.involution_swap_representatives
public import Proofs.counting_bound_estimates
public import Proofs.bounded_rank_factorization_2

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : parameter_tuple_circuit_complexity_encoding}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (indexed_product_type (Bool ⊕ R) w ⊕ Bool × L → F) → valuation_and_derivative_properties} {c : J → Option (Bool × Fin τ) → F}

structure masking_structure (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (γ : ℝ) (A : Bool → (indexed_product_type (Bool ⊕ R) w ⊕ Bool × L → F) → valuation_and_derivative_properties) : Prop where
  mask : support_condition_masking_complexity_framework A
  local_factor_ld : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → boolean_component_weight a ≤ 1
  partial_unit_update : ∀ y : Bool × Bool × L → F, smoothness_data_structure D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, of_submodule (boolean_component_spec a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, main_sieve_estimate (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * boolean_component_weight a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def min_as_double_indicator_sum {T : Type} (y : (J × subexponential_growth (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma unique_minimizer_exists {a : Bool ⊕ R → F} (h : boolean_component_weight a ≤ 1) : ∃ t, ∀ t', boolean_component_spec a t' ↔ t' = t := by
  rcases binary_field_element_circuit_complexity_encoding_3 (a (.inl true)) with h1 | h1 <;> rcases binary_field_element_circuit_complexity_encoding_3 (a (.inl false)) with h0 | h0
  · exact ⟨none, fun t' => by rcases t' with _ | _ | _ <;> simp [boolean_component_spec, Bool.forall_bool, h0, h1, of_submodule]⟩
  · exact ⟨some false, fun t' => by rcases t' with _ | _ | _ <;> simp [boolean_component_spec, Bool.forall_bool, h0, h1, of_submodule]⟩
  · exact ⟨some true, fun t' => by rcases t' with _ | _ | _ <;> simp [boolean_component_spec, Bool.forall_bool, h0, h1, of_submodule]⟩
  · have e : (Finset.univ.filter fun c : Bool => a (.inl c) = 1) = Finset.univ := by
      ext c; cases c <;> simp [h0, h1]
    simp [boolean_component_weight, wt, e] at h

lemma masking_structure.exp (h : masking_structure D i p γ A) : subexponential_growth_ultrafilter_limit_independence D i p 1 0
    (fun y : Bool × Bool × L → F => of_submodule (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : indexed_product_type (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (subexponential_growth_ultrafilter_limit_independence.stab_one h.partial_unit_update).congr (fun _ => rfl) fun y k => ?_
  rw [sum_split_sum_type_circuit_complexity_encoding_2]
  conv_rhs => enter [2, t]; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hl : boolean_component_weight a ≤ 1
  · obtain ⟨t0, height_of_finite_family_nonneg⟩ := unique_minimizer_exists hl
    have e1 : ∀ t, (of_submodule (boolean_component_spec a t) : valuation_and_derivative_properties) = of_submodule (t = t0) := fun t => prop_to_field_indicator_iff (height_of_finite_family_nonneg t)
    have hn : (fun c => if a (.inl c) = 1 then 1 else 0 : Bool → ℕ) = fun c => if t0 = some c then 1 else 0 := by
      funext c
      have := (height_of_finite_family_nonneg t0).2 rfl c
      rw [this]
      by_cases e : t0 = some c <;> simp [of_submodule, e]
    conv_rhs => rw [Finset.sum_eq_single t0 (fun t _ ht => by simp [e1, negative_eq_zero ht]) (by simp)]
    rw [e1, positive_eq_one rfl, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    exact congrArg (fun f : Bool → ℕ => (of_submodule (f = k) : valuation_and_derivative_properties) * ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) hn
  · have hz : ∀ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q)) = 0 := fun θ =>
      Finset.prod_eq_zero (Finset.mem_univ true) (by
        by_contra kernel_nonzero_2
        exact hl (h.local_factor_ld true a θ _ kernel_nonzero_2))
    simp only [hz, mul_zero, Finset.sum_const_zero]

lemma precompose_box_counting_inequalities {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → valuation_and_derivative_properties} {f' : X → B → valuation_and_derivative_properties} {n : X → B → Bool → ℕ}
    (h : subexponential_growth_ultrafilter_limit_independence D i p u m f f' n) (r : X' → X) :
    subexponential_growth_ultrafilter_limit_independence D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := by
  exact fun x => h (r x)

lemma relation_pointwise_lift (h : masking_structure D i p γ A) (C : permutation_coding_structure π) (r : J × Bool) : subexponential_growth_ultrafilter_limit_independence D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      of_submodule (∀ b k, X (cond b (C.swap_pair r) r) (false, k) = X (cond (!b) (C.swap_pair r) r) (true, k)))
    (fun X μ => C.def_height_bounds_and_constructions_3 A X r μ) fun _ μ b => if C.swap_pair r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases hr : C.swap_pair r = r
  · have hc : subexponential_growth_ultrafilter_limit_independence D i p 0 0 (fun X : J × Bool → Bool × L → F =>
        of_submodule (∀ b k, X (cond b (C.swap_pair r) r) (false, k) = X (cond (!b) (C.swap_pair r) r) (true, k)))
        (fun X (_ : Unit) => of_submodule (∀ b k, X (cond b (C.swap_pair r) r) (false, k) = X (cond (!b) (C.swap_pair r) r) (true, k)))
        fun _ _ _ => 0 :=
      subexponential_growth_ultrafilter_limit_independence.const (fun _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range) fun _ => by simpa using unit_norm_leq_one (D := D) _
    refine (hc.mono zero_le_one le_rfl).congr (fun _ => rfl) fun X k => ?_
    have hw : ∀ μ : indexed_product_type (Bool ⊕ R) w → F,
        C.def_height_bounds_and_constructions_3 A X r μ = of_submodule (μ = 0) * of_submodule (∀ i, X r (false, i) = X r (true, i)) := fun μ => by
      simp only [permutation_coding_structure.def_height_bounds_and_constructions_3, hr, ↓reduceIte, prop_to_field_indicator_mul]
    simp only [hw, hr, ne_eq, not_true_eq_false, false_and, ite_false]
    rw [Finset.sum_eq_single 0 (fun μ _ hμ => by rw [negative_eq_zero hμ]; ring) (by simp)]
    simp
  · refine (precompose_box_counting_inequalities h.exp fun (X : J × Bool → Bool × L → F) (q : Bool × Bool × L) =>
      X (cond q.1 (C.swap_pair r) r) q.2).congr (fun X => rfl) fun X k => ?_
    simp only [permutation_coding_structure.def_height_bounds_and_constructions_3, ne_eq, hr, not_false_eq_true, true_and, ↓reduceIte]

lemma symmetry_equivalence_under_coloring (C : permutation_coding_structure π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.homogeneous_eval_membership_relation) b k, X (cond b (C.swap_pair r) r) (false, k) = X (cond (!b) (C.swap_pair r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.swap_pair p) (true, k) := by
  constructor
  · intro H p k
    rcases C.rep_is_p_or_swap_p p with hp | hp
    · simpa [hp] using H (C.rep p) false k
    · simpa [hp, C.involution_is_involutive_involution_swap_representatives] using H (C.rep p) true k
  · intro H r b k
    cases b
    · exact H r k
    · simpa [C.involution_is_involutive_involution_swap_representatives] using H (C.swap_pair r) k

lemma counting_function_via_coloring (hk : card J ≤ 2 ^ k) (C : permutation_coding_structure π) (m : J × Bool → indexed_product_type (Bool ⊕ R) w → F) (b) :
    min_as_double_indicator_sum (C.coefficient_mod_p e₁ e₂ e₃ c m) b = #{p : J × Bool | C.first_coord_increases p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  unfold min_as_double_indicator_sum
  congr 1
  refine Finset.filter_congr fun q _ => ?_
  simp only [permutation_coding_structure.coefficient_mod_p, inl_true_eval e₁ e₂ e₃ hk, inl_false_eval_masking_complexity_framework e₁ e₂ e₃ hk, Option.elim_some]
  constructor
  · rintro ⟨h1, h2⟩
    have hq : C.first_coord_increases q.2 q.1 := by
      by_contra hq
      simp [negative_eq_zero hq] at h2
    refine ⟨hq, ?_⟩
    simpa [positive_eq_one (C.implies_sigma_moves hq)] using h1
  · rintro ⟨hq, h1⟩
    simp [positive_eq_one hq, positive_eq_one (C.implies_sigma_moves hq), h1]

lemma counting_via_representatives (hk : card J ≤ 2 ^ k) (C : permutation_coding_structure π) (μ : C.homogeneous_eval_membership_relation → indexed_product_type (Bool ⊕ R) w → F) (b) :
    min_as_double_indicator_sum (C.coefficient_mod_p e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.homogeneous_eval_membership_relation, if C.swap_pair r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  have hrep : ∀ q : J × Bool, C.first_coord_increases q.2 q.1 → (C.rep q).1 = C.swap_pair q := fun q hq => by
    simp [permutation_coding_structure.rep, hq]
  have kernel_nonzero_2 : ∀ q : J × Bool, C.first_coord_increases q.2 q.1 → C.swap_pair q ≠ q := fun q hq e =>
    C.implies_sigma_moves hq ((C.involution_fixed_point_characterization q).1 e)
  rw [counting_function_via_coloring e₁ e₂ e₃ hk, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_nbij' C.rep (fun r => C.swap_pair r) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    rw [hrep q hq.1, C.involution_is_involutive_involution_swap_representatives]
    exact ⟨fun e => kernel_nonzero_2 q hq.1 e.symm, hq.2⟩
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    have hs : C.σ r.1.2 r.1.1 ≠ r.1.1 := fun e => hr.1 ((C.involution_fixed_point_characterization r.1).2 e)
    refine ⟨(C.complement_when_moved hs).2 r.2, ?_⟩
    rw [C.rep_invariant_under_involution, C.rep_is_section_of_quotient]
    exact hr.2
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    show C.swap_pair (C.rep q).1 = q
    rw [hrep q hq.1, C.involution_is_involutive_involution_swap_representatives]
  · intro r _
    rw [C.rep_invariant_under_involution, C.rep_is_section_of_quotient]

theorem main_structural_existence (hk : card J ≤ 2 ^ k) (h : masking_structure D i p γ A) (hc : permutation_encoding_structure c π) :
    subexponential_growth_ultrafilter_limit_independence D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => of_submodule (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => multivariate_eval e₁ e₂ e₃ A c x y * well_typed_assignment y) fun _ y => min_as_double_indicator_sum y := by
  obtain ⟨C⟩ := perm_witness_nonempty π
  have H := (subexponential_growth_ultrafilter_limit_independence.prod_finite fun r : C.homogeneous_eval_membership_relation => relation_pointwise_lift h C r.1).derivative_region (fun _ (_ : J × L → F) => (1 : valuation_and_derivative_properties))
    (fun x v => additivity_defect x v) (fun _ _ => is_sign_type_value.stab_one.bounded_complexity_in_range) (m' := card J * card L) fun _ => by
      simp [Fintype.card_prod, ZMod.card]
  refine (H.mono ?_ (by simp)).congr (fun x => ?_) fun x k => ?_
  · have := Fintype.card_le_of_injective (fun r : C.homogeneous_eval_membership_relation => r.1) Subtype.val_injective
    simp only [Fintype.card_prod, Fintype.card_bool] at this
    omega
  · rw [symmetry_condition_reindex C x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [one_mul, indicator_prod_eq_forall, prop_to_field_indicator_iff (symmetry_equivalence_under_coloring C (additivity_defect x v))]
  · rw [sum_product_expansion_main e₁ e₂ e₃ hk h.mask hc C x (fun y => of_submodule (min_as_double_indicator_sum y = k)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [one_mul, show (min_as_double_indicator_sum (C.coefficient_mod_p e₁ e₂ e₃ c fun q => μ (C.rep q)) : Bool → ℕ) = _ from
      funext (counting_via_representatives e₁ e₂ e₃ hk C μ)]

theorem weight_bound_masking_complexity_framework (hk : card J ≤ 2 ^ k) (h : support_condition_masking_complexity_framework A) (hc : permutation_encoding_structure c π) {x y}
    (n : multivariate_eval e₁ e₂ e₃ A c x y * well_typed_assignment y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * min_as_double_indicator_sum y b := by
  obtain ⟨C⟩ := perm_witness_nonempty π
  obtain ⟨m, hm, rfl⟩ := nonzero_coefficient_implies_existence e₁ e₂ e₃ hk h hc C n
  rw [counting_function_via_coloring e₁ e₂ e₃ hk, wt]
  set S : Finset (J × Bool) := {q | C.first_coord_increases q.2 q.1 ∧ m q (.inl (.inl b)) = 1} with hS
  calc _ ≤ #(S ∪ S.image C.swap_pair) := Finset.card_le_card fun r hr => ?_
    _ ≤ #S + #(S.image C.swap_pair) := Finset.card_union_le _ _
    _ ≤ #S + #S := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * #S := by ring
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, permutation_coding_structure.coefficient_mod_p, inl_true_eval e₁ e₂ e₃ hk,
    Option.elim_some] at hr
  have hs : C.σ r.2 r.1 ≠ r.1 := fun e => by simp [e] at hr
  have hm1 : m r (.inl (.inl b)) = 1 := by simpa [positive_eq_one hs] using hr
  rw [Finset.mem_union, Finset.mem_image]
  by_cases hro : C.first_coord_increases r.2 r.1
  · exact Or.inl (by simp [hS, hro, hm1])
  · refine Or.inr ⟨C.swap_pair r, ?_, C.involution_is_involutive_involution_swap_representatives r⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(C.complement_when_moved hs).2 hro, by rw [← hm r]; exact hm1⟩

theorem existence_of_rho_function (hk : card J ≤ 2 ^ k) (h : support_condition_masking_complexity_framework A) (hc : permutation_encoding_structure c π) : ∃ ρ : J → Bool → F, ∀ x y,
    multivariate_eval e₁ e₂ e₃ A c x y * well_typed_assignment y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := perm_witness_nonempty π
  refine ⟨fun j s => of_submodule (C.first_coord_increases s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := nonzero_coefficient_implies_existence e₁ e₂ e₃ hk h hc C n
  exact inl_false_eval_masking_complexity_framework e₁ e₂ e₃ hk C _ j s o

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
