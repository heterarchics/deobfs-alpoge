module

public import Proofs.tree_assignment_transfer

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def project_from_sum (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem extract_left_component_weight_system_pairing (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) :
    project_from_sum p₀ y v = p := by
  simp [project_from_sum, h]

open Classical in
theorem transform_via_indicator (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    weighted_sum_partial_trace y φ S =
      kernel_apply_x (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  simp only [weighted_sum_partial_trace, kernel_apply_x, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  refine sum_congr rfl fun x' _ => ?_
  split_ifs <;> simp

theorem local_condition_transfer_weight_system_pairing (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : weighted_sum_independence_2 y φ)
    (S : (∀ v, X v) → ℚ) :
    structure_dominance_transitive_closure (approximation_data_field_sieve_construction.weighted_sum_const B (weighted_sum_partial_trace y φ S)) (Sum.inl ∘ project_from_sum p₀ y) (approximation_data_field_sieve_construction.weighted_sum_const B S) y := by
  classical
  rw [transform_via_indicator]
  refine structure_dominance_transitive_closure.loc_kernel_induced_relation (T := approximation_data_field_sieve_construction.weighted_sum_const B S) (Loc.mul (Loc.prod_finite univ fun v _ =>
    kernel_well_defined_on_fibers_weight_system_pairing.depends_on (p := y v) fun a a' b b' ha hb => ?_) (Loc.prod_finite univ fun j _ =>
    kernel_well_defined_on_fibers_weight_system_pairing.depends_on (p := .inr j) fun _ _ b b' _ => hφ j b b'))
  rcases boolean_component_weight : y v with p | j
  · simp [boolean_component_weight, ha v (by simp [project_from_sum, boolean_component_weight]), hb v rfl]
  · simp [boolean_component_weight]

theorem factorization_existence_weight_system_pairing (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', weighted_sum_independence_2 y φ ∧ Loc y' (project_from_sum p₀ y) K' ∧ ∀ S, kernel_apply_x K S = kernel_apply_x K' (weighted_sum_partial_trace y φ S) := by
  classical
  obtain ⟨s, k, height_one_spectrum_of_maximal, hk, hK'⟩ := hK.loc_finite_factorization (univ.image Sum.inr)
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    if ∀ v, (y v).isRight → b v = x₀ v then 1 else 0, fun j b b' => hk _ a₀ a₀ b b' fun _ _ => rfl,
    Loc.mul (Loc.prod_finite _ fun p _ => kernel_well_defined_on_fibers_weight_system_pairing.depends_on (p := p) fun a a' b b' ha hb =>
      hk _ a a' b b' (fun u hu => ha u (Sum.inl_injective hu)) fun v boolean_component_weight => hb v (extract_left_component_weight_system_pairing p₀ boolean_component_weight))
    (kernel_well_defined_on_fibers_weight_system_pairing.depends_on (p := p₀) fun a a' b b' _ hb => if_congr (forall_congr' fun v =>
      imp_congr_right fun boolean_component_weight => by
        obtain ⟨j, hj⟩ := Sum.isRight_iff.1 boolean_component_weight; rw [hb v (by simp [project_from_sum, hj])]) rfl rfl),
    fun S => funext fun a => ?_⟩
  simp only [kernel_apply_x, weighted_sum_partial_trace, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ∀ v, X v, ∀ v, b₀ v = if (y v).isLeft then x' v else x₀ v :=
    ⟨_, fun _ => rfl⟩
  rw [Fintype.sum_eq_single b₀ fun b hb => ?_]
  · have hc : ∀ v, (y v).isLeft → x' v = b₀ v := fun v boolean_component_weight => by simp [hb₀, boolean_component_weight]
    have hx : ∀ v, (y v).isRight → b₀ v = x₀ v := fun v boolean_component_weight => by
      simp [hb₀, Sum.not_isLeft.2 boolean_component_weight]
    rw [if_pos hc, if_pos hx, hK' s subset_rfl, prod_sum_eq_prod_toLeft_mul_prod_toRight,
      eq_univ_of_forall fun j => mem_toRight.2 (height_one_spectrum_of_maximal (by simp))]
    simp only [fun p => hk (.inl p) a a b₀ x' (fun _ _ => rfl) fun v boolean_component_weight => by simp [hb₀, boolean_component_weight],
      fun j => hk (.inr j) a₀ a x' x' (fun u hu => by simp at hu) fun _ _ => rfl]
    ring
  beta_reduce
  split_ifs with h₁ h₂ <;> try simp only [mul_zero, zero_mul]
  refine absurd (funext fun v => ?_) hb
  rw [hb₀]; split_ifs with hl
  exacts [(h₂ v hl).symm, h₁ v (by simpa using hl)]

theorem valuation_bound_via_transform (F : valuation_class_entropy_decomposition_determinant_3 P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : approximation_data_field_sieve_construction B Z W V X}
    {y : V → P₀ ⊕ J} (h : structure_dominance_transitive_closure (approximation_data_field_sieve_construction.weighted_sum_const B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, weighted_sum_independence_2 y φ ∧ weighted_sum_partial_trace y φ (T.loc_product_form_transfer u θ) ≠ 0 ∧
      F.val (mk_problem_instance R y') ≤ F.val (mk_problem_instance (weighted_sum_partial_trace y φ (T.loc_product_form_transfer u θ)) (project_from_sum p₀ y)) := by
  obtain ⟨f, κ, c, K, hK, hR⟩ := h.resolve_left (embedding_nonzero_iff.2 h0)
  have hR' := congrFun (congrFun hR 1) 1
  simp only [approximation_data_field_sieve_construction.weighted_sum_const, quotient_ker_map_first, transform_trivial_index] at hR'
  subst hR'
  obtain ⟨a₀, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨x₀, -⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨φ, K', hφ, hK', k_subset_k'⟩ := factorization_existence_weight_system_pairing p₀ hK a₀ x₀
  rw [k_subset_k'] at h0 ⊢
  exact ⟨_, _, φ, hφ, fun h => h0 (by rw [h, apply_kernel_zero]), loc_norm_inequality F hK' _⟩

theorem transform_composition_elim {unit_is_type_valued : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, sum_type_family X' X p) → ℚ}
    (hφ : weighted_sum_independence_2 (Sum.elim (Sum.inl ∘ unit_is_type_valued) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ)
    (S : (∀ v, X v) → ℚ) : weighted_sum_partial_trace (Sum.elim (Sum.inl ∘ unit_is_type_valued) y) φ (equiv_prod U S) =
      equiv_prod U (weighted_sum_partial_trace y (fun j x => φ j (fin_sum_concat a₀ x)) S) := by
  funext x
  simp only [weighted_sum_partial_trace, equiv_prod]
  rw [sum_decomposition_via_pairing, Fintype.sum_eq_single (fun v => x (.inl v)) fun a ha => ?_, mul_sum]
  · refine sum_congr rfl fun b _ => ?_
    have hφ' : ∀ j, φ j (fin_sum_concat (fun v => x (.inl v)) b) = φ j (fin_sum_concat a₀ b) := fun j =>
      hφ j _ _ fun | .inl _, hp => by simp at hp | .inr _, _ => rfl
    split_ifs with h₁ h₂ h₂
    · simp only [inl_2, inr_2, hφ']; ring
    · exact (h₂ fun v => h₁ (.inr v)).elim
    · exact (h₁ fun | .inl _, _ => rfl | .inr v, hp => h₂ v hp).elim
    · simp
  · exact sum_eq_zero fun b _ => if_neg fun h => ha (funext fun v => h (.inl v) rfl)

theorem valuation_additive_on_product_weight_system_pairing_3 (F : valuation_class_entropy_decomposition_determinant_3 P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) :
    F.val (mk_problem_instance (equiv_prod S T) (Sum.elim y y')) = F.val (mk_problem_instance S y) + F.val (mk_problem_instance T y') := by
  exact F.coproduct_entropy_additivity (W := sum_type_family X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem valuation_bound_decomposition (F : valuation_class_entropy_decomposition_determinant_3 P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {unit_is_type_valued : V' → P₀}
    {T : approximation_data_field_sieve_construction B Z W V X} {y : V → P₀ ⊕ J}
    (h : structure_dominance_transitive_closure (approximation_data_field_sieve_construction.weighted_sum_const B R) (Sum.inl ∘ yR) (product_of_structures (approximation_data_field_sieve_construction.weighted_sum_const B U) T) (Sum.elim (Sum.inl ∘ unit_is_type_valued) y))
    (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ structure_dominance_transitive_closure (approximation_data_field_sieve_construction.weighted_sum_const B R') (Sum.inl ∘ project_from_sum p₀ y) T y ∧
      F.val (mk_problem_instance R yR) ≤ F.val (mk_problem_instance U unit_is_type_valued) + F.val (mk_problem_instance R' (project_from_sum p₀ y)) := by
  have h1 := h.trans (structure_dominance_transitive_closure.map_down (T := fun z w => equiv_prod U (T z w)) (Equiv.punitProd Z) Prod.snd
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
  obtain ⟨z, w, x, hx⟩ := nonzero_iff_exists_nonzero_value.1 (h1.equiv_nonzero_T (embedding_nonzero_iff.2 h0))
  have hU : U ≠ 0 := fun hU => hx (by simp [equiv_prod, hU])
  obtain ⟨u, θ, φ, hφ, hE, hle⟩ := valuation_bound_via_transform F p₀ h1 h0
  have hc : approximation_data_field_sieve_construction.loc_product_form_transfer (fun z w => equiv_prod U (T z w)) u θ = equiv_prod U (T.loc_product_form_transfer u θ) := by
    funext x; simp only [approximation_data_field_sieve_construction.loc_product_form_transfer, equiv_prod, mul_sum, mul_left_comm]
  rw [hc, transform_composition_elim hφ (fun v => x (.inl v))] at hE hle
  have hR : weighted_sum_partial_trace y (fun j x' => φ j (fin_sum_concat (fun v => x (.inl v)) x')) (T.loc_product_form_transfer u θ) ≠ 0 :=
    fun h => hE (by rw [h]; funext; simp [equiv_prod])
  refine ⟨_, hR, (local_condition_transfer_weight_system_pairing p₀ (fun j a b hab => hφ j _ _ fun
    | .inl _, _ => rfl | .inr v, hp => hab v hp) _).trans (structure_dominance_transitive_closure.loc_product_form_transfer u θ), ?_⟩
  rw [← valuation_additive_on_product_weight_system_pairing_3 F hU hR]
  convert hle using 3
  ext (_ | _) <;> rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
