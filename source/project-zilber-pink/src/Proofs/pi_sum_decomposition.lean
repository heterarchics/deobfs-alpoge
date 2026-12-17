module

public import Proofs.weighted_sum_functions
public import Proofs.loc_decomposable_kernel

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def lift_concat (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, sum_type_family X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem inl_2 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : lift_concat a b (.inl v) = a v := rfl
@[simp] theorem inr_2 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : lift_concat a b (.inr v) = b v := rfl

def piSigma_equiv_prod (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, sum_type_family X X' p where
  toFun a := lift_concat a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sum_decomposition_via_pairing {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, sum_type_family X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (lift_concat a b) := by
  rw [← (piSigma_equiv_prod X X').sum_comp, Fintype.sum_prod_type]; rfl

def pair_map_from_product (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, sum_type_family X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def product_of_structures (S : compatible_family_truncated_gauge_approximation B Z W V X) (T : compatible_family_truncated_gauge_approximation B Z' W' V' X') : compatible_family_truncated_gauge_approximation B (Z × Z') (W × W') (V ⊕ V')
    (sum_type_family X X') :=
  fun z w => pair_map_from_product (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem nonzero_iff_exists_nonzero_value {T : compatible_family_truncated_gauge_approximation B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [ne_eq, funext_iff, Pi.zero_apply, not_forall]

theorem tensor_product_nonzero_weight_system_pairing_4 {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    pair_map_from_product S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨lift_concat a b, mul_ne_zero ha hb⟩

theorem product_structure_nonzero {S : compatible_family_truncated_gauge_approximation B Z W V X} {T : compatible_family_truncated_gauge_approximation B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) :
    product_of_structures S T ≠ 0 := by
  obtain ⟨z, w, x, h⟩ := nonzero_iff_exists_nonzero_value.1 hS
  obtain ⟨z', w', x', h'⟩ := nonzero_iff_exists_nonzero_value.1 hT
  exact nonzero_iff_exists_nonzero_value.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), lift_concat x x', mul_ne_zero h h'⟩

theorem embedding_nonzero_iff {T : (∀ v, X v) → ℚ} : compatible_family_truncated_gauge_approximation.weighted_sum_const B T ≠ 0 ↔ T ≠ 0 := by
  exact ⟨fun h h0 => h (by subst h0; rfl),
    fun h h0 => h (congrFun (congrFun h0 fun _ => ()) fun _ => ())⟩

theorem tensor_map_zero : compatible_family_truncated_gauge_approximation.weighted_sum_const B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def tensor_reindex (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : compatible_family_truncated_gauge_approximation B Z W V X) :
    compatible_family_truncated_gauge_approximation B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem contraction_satisfies_property (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : compatible_family_truncated_gauge_approximation B Z W V X) :
    (tensor_reindex f κ c T).matrix_reduction_relation T := by
  exact ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem step_membership_below {S : compatible_family_truncated_gauge_approximation B Z'' W' V X} {T : compatible_family_truncated_gauge_approximation B Z W V X} : S.matrix_reduction_relation T ↔ ∃ f κ c, S =
    tensor_reindex f κ c T := by
  refine ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext₃ h⟩, ?_⟩
  rintro ⟨f, κ, c, rfl⟩
  exact contraction_satisfies_property f κ c T

omit [Fintype Z''] in
theorem transform_composition_weight_system_pairing (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ)
    (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : compatible_family_truncated_gauge_approximation B Z W V X) :
    tensor_reindex f' κ' c' (tensor_reindex f κ c T) = tensor_reindex (fun b z => f' b (f b z))
      (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  funext h_inductive_2 w'' x
  have e (p : Prop) [Decidable p] (g : (B → Z) → ℚ) :
      (if p then ∑ z, g z else 0) = ∑ z, if p then g z else 0 := by
    split_ifs <;> simp
  simp only [tensor_reindex, mul_sum, mul_ite, mul_zero, e]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => f b (z b)]
  · simp [prod_mul_distrib, mul_assoc]
  · simp only [ite_eq_right_iff]
    exact fun z' hz _ h => absurd (funext h).symm hz

omit [Fintype Z''] in
theorem transform_equiv_reindex (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : compatible_family_truncated_gauge_approximation B Z W V X) (z w x) :
    tensor_reindex (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  simp only [tensor_reindex]
  rw [Fintype.sum_eq_single fun b => e b (z b)]
  · simp
  · exact fun z₀ h => if_neg fun H => h (funext fun b => (e b).symm_apply_eq.1 (H b))

omit [Fintype Z''] in
theorem transform_additive_weight_system_pairing (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (S T : compatible_family_truncated_gauge_approximation B Z W V X) :
    tensor_reindex f κ c (S + T) = tensor_reindex f κ c S + tensor_reindex f κ c T := by
  funext z' w' x
  simp only [tensor_reindex, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem transform_zero (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    tensor_reindex f κ c (0 : compatible_family_truncated_gauge_approximation B Z W V X) = 0 := by
  funext z w x
  simp [tensor_reindex]

theorem transform_trivial_index (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ)
    (T : compatible_family_truncated_gauge_approximation B Z W V X) :
    tensor_reindex f κ c T = compatible_family_truncated_gauge_approximation.weighted_sum_const B (T.loc_product_form_transfer (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z' w' x
  simp only [tensor_reindex, compatible_family_truncated_gauge_approximation.weighted_sum_const, compatible_family_truncated_gauge_approximation.loc_product_form_transfer]
  exact sum_congr rfl fun z _ => if_pos fun _ => trivial

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X' v)]

def quotient_ker_map_first (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : compatible_family_truncated_gauge_approximation B Z W V X) : compatible_family_truncated_gauge_approximation B Z W V'' X'' := fun z w =>
    kernel_apply_x K (T z w)

omit [Fintype Z''] in
theorem push_forward_commutes_transform (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : compatible_family_truncated_gauge_approximation B Z W V X) :
    tensor_reindex f κ c (quotient_ker_map_first K T) = quotient_ker_map_first K (tensor_reindex f κ c T) := by
  funext z' w' a
  simp only [tensor_reindex, quotient_ker_map_first, kernel_apply_x, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp [mul_left_comm]

def structure_dominance_transitive_closure (S : compatible_family_truncated_gauge_approximation B Z'' W' V'' X'') (y' : V'' → P) (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = quotient_ker_map_first K (tensor_reindex f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem push_forward_zero (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : quotient_ker_map_first K (0 : compatible_family_truncated_gauge_approximation B Z W V X) = 0 := by
  funext z w
  exact apply_kernel_zero K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem push_forward_additive (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : compatible_family_truncated_gauge_approximation B Z W V X) :
    quotient_ker_map_first K (S + T) = quotient_ker_map_first K S + quotient_ker_map_first K T := by
  funext z w
  exact apply_kernel_additive K _ _

omit [Fintype Z''] in
theorem transform_prod_commutes {U : compatible_family_truncated_gauge_approximation B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W)
    (c : B → Z → W' → ℚ)
    (T : compatible_family_truncated_gauge_approximation B Z W V X) : product_of_structures U (tensor_reindex f κ c T) = tensor_reindex (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (product_of_structures U T) := by
  funext twist_unit ww x
  simp only [product_of_structures, pair_map_from_product, tensor_reindex, mul_sum, mul_ite, mul_zero]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') fun _ => Z).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => (twist_unit b).1]
  · congr 1
    · exact propext ⟨fun H b => Prod.ext rfl (H b), fun H b => congrArg Prod.snd (H b)⟩
    · exact mul_left_comm _ _ _
  · exact fun z₁ h => if_neg fun H => h (funext fun b => congrArg Prod.fst (H b))

open Classical in
theorem push_forward_commutes_integral (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    pair_map_from_product U (kernel_apply_x K T) = kernel_apply_x (fun (a : ∀ p, sum_type_family X' X'' p) (b : ∀ p, sum_type_family X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K
        (fun v => a (.inr v)) fun v => b (.inr v))
      (pair_map_from_product U T) := by
  funext a
  simp only [pair_map_from_product, kernel_apply_x, mul_sum]
  rw [sum_decomposition_via_pairing, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single fun v => a (.inl v)]
  · simp only [inl_2, inr_2, eq_self_iff_true, if_true, one_mul]
    ring
  · exact fun a' h => mul_eq_zero_of_left (mul_eq_zero_of_left
      (if_neg fun H => h (funext fun v => congrFun H v)) _) _

namespace structure_dominance_transitive_closure
variable {S : compatible_family_truncated_gauge_approximation B Z'' W'' V'' X''} {T : compatible_family_truncated_gauge_approximation B Z W V X} {U : compatible_family_truncated_gauge_approximation B Z' W' V' X'} {y'' : V'' → P}
    {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem integrable_zero_2 : structure_dominance_transitive_closure (0 : compatible_family_truncated_gauge_approximation B Z'' W'' V'' X'') y'' T y := by
  exact Or.inl rfl

theorem equiv_nonzero_T (h : structure_dominance_transitive_closure S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨f, κ, c, K, -, rfl⟩
  exacts [h0 h, h0 (by rw [transform_zero, push_forward_zero])]

theorem trans (h : structure_dominance_transitive_closure S y'' T y) (h' : structure_dominance_transitive_closure T y U y') : structure_dominance_transitive_closure S y'' U y' := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact integrable_zero_2
  obtain rfl | hT := eq_or_ne T 0
  · exact Or.inl (by rw [transform_zero, push_forward_zero])
  obtain ⟨-, -, x₀, -⟩ := nonzero_iff_exists_nonzero_value.1 hT
  rcases h' with rfl | ⟨f', κ', c', K', hK', rfl⟩
  · exact absurd rfl hT
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, by
    rw [push_forward_commutes_transform, transform_composition_weight_system_pairing]; exact funext₂ fun z w => apply_kernel_compose K K' _⟩

theorem loc_equiv_product_factorization (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      kernel_apply_x K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : structure_dominance_transitive_closure S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, funext₃ fun z w x => ?_⟩
  simp only [h, quotient_ker_map_first, kernel_apply_x, transform_equiv_reindex, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem map_down (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : Val_valid_encoding_pair y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : structure_dominance_transitive_closure S y'' T y := by
  exact loc_equiv_product_factorization (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => by
    simp [h, kernel_apply_x]

theorem loc_kernel_induced_relation {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : structure_dominance_transitive_closure (quotient_ker_map_first K T) y'' T y :=
    by
  exact loc_equiv_product_factorization (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) hK fun z w x => by
    simp [quotient_ker_map_first]

theorem of_step_eq {S : compatible_family_truncated_gauge_approximation B Z'' W'' V X} (h : S.matrix_reduction_relation T) : structure_dominance_transitive_closure S y T y := by
  obtain ⟨f, κ, c, rfl⟩ := step_membership_below.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v a a' H => H v rfl, funext₃ fun z w x => ?_⟩
  simp [quotient_ker_map_first, kernel_apply_x]

theorem existence_from_fintype_bound {Y : V → Type} {S : compatible_family_truncated_gauge_approximation B Z W V Y} (h : S.approximation_data_structure_inner_product_convergence T) : structure_dominance_transitive_closure S y T y := by
  obtain ⟨L, hL⟩ := h
  exact loc_equiv_product_factorization (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) (Loc.exists_assignment_with_strategy y L)
    fun z w x => by simp [hL, kernel_apply_x, entropy_decomposition_determinant.factor_sum_product]

theorem loc_marginal_transfer {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : entropy_decomposition_determinant.approximation_data_structure_inner_product_convergence S T) :
    structure_dominance_transitive_closure (compatible_family_truncated_gauge_approximation.weighted_sum_const B S) y (compatible_family_truncated_gauge_approximation.weighted_sum_const B T) y := by
  exact existence_from_fintype_bound (h.imp fun A hA _ _ => hA)

theorem loc_product_form_transfer (u : B → Z → W) (θ : B → Z → ℚ) : structure_dominance_transitive_closure (compatible_family_truncated_gauge_approximation.weighted_sum_const B (T.loc_product_form_transfer u θ)) y T y := by
  have := of_step_eq (y := y) (contraction_satisfies_property (fun _ _ => ()) (fun b z (_ : Unit) => u b z)
    (fun b z (_ : Unit) => θ b z) T)
  rwa [transform_trivial_index] at this

theorem loc_sum_decomposition {T' : compatible_family_truncated_gauge_approximation B Z W V X} (h : structure_dominance_transitive_closure S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ structure_dominance_transitive_closure R y'' T y ∧ structure_dominance_transitive_closure R' y'' T' y := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, 0, (add_zero 0).symm, integrable_zero_2, integrable_zero_2⟩
  exact ⟨_, _, by rw [transform_additive_weight_system_pairing, push_forward_additive], Or.inr ⟨f, κ, c, K, hK, rfl⟩,
    Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem split_algebra_map_by_predicate {ι : Type} (s : Finset ι) {T : ι → compatible_family_truncated_gauge_approximation B Z W V X}
    (h : structure_dominance_transitive_closure S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → compatible_family_truncated_gauge_approximation B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, structure_dominance_transitive_closure (R i) y'' (T i) y := by
  classical
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, by simp, fun _ => integrable_zero_2⟩
  refine ⟨fun i => quotient_ker_map_first K (tensor_reindex f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, transform_zero, push_forward_zero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, transform_additive_weight_system_pairing, push_forward_additive, ih]

theorem loc_sum_type_inclusion (h : structure_dominance_transitive_closure S y'' T y) : structure_dominance_transitive_closure (product_of_structures U S) (Sum.elim y' y'') (product_of_structures U T)
    (Sum.elim y' y) := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact Or.inl (by funext z w x; simp [product_of_structures, pair_map_from_product])
  rw [show product_of_structures U (quotient_ker_map_first K (tensor_reindex f κ c T)) = quotient_ker_map_first _ (product_of_structures U (tensor_reindex f κ c T)) from
    funext₂ fun z w => push_forward_commutes_integral _ K _, transform_prod_commutes]
  exact Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v a a' H => H v rfl).loc_compose_subst
    (fun v a a' H => H (.inl v) rfl) (fun v a a' H => H (.inl v) rfl)).mul
    (hK.loc_compose_subst (fun v a a' H => H (.inr v) rfl) fun v a a' H => H (.inr v) rfl), rfl⟩

theorem loc_sum_type_symmetry : structure_dominance_transitive_closure (product_of_structures T U) (Sum.elim y y') (product_of_structures U T) (Sum.elim y' y) := by
  exact map_down (Equiv.prodComm _ _) Prod.swap
    (g := fun x => lift_concat (fun v => x (.inr v)) fun v => x (.inl v))
    (by rintro (v | v) a a' H; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm _ _

theorem loc_sum_type_fintype_inclusion [Fintype W'] (h : structure_dominance_transitive_closure S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : structure_dominance_transitive_closure (product_of_structures S U) (Sum.elim y'' y') (product_of_structures T U) (Sum.elim y y') := by
  exact structure_dominance_transitive_closure.trans loc_sum_type_symmetry (structure_dominance_transitive_closure.trans (loc_sum_type_inclusion h) loc_sum_type_symmetry)

end structure_dominance_transitive_closure

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
