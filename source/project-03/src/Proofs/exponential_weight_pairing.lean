module

public import Proofs.quadratic_form_ordering
public import Proofs.marginal_valuation_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def pair_shift (B J : Type) (R : valuation_data_entropy_decomposition_determinant_3 P₀) : equivariant_module (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B R.T, Sum.inl ∘ R.y⟩

structure weak_weight_structure (F : valuation_class_entropy_decomposition_determinant_2 P₀) (𝒲 : Set (equivariant_module (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : valuation_data_entropy_decomposition_determinant_3 P₀, R.T ≠ 0 → (pair_shift B J R).Le w.1 → F.val R ≤ w.2

def fiber_snd_image (F : valuation_class_entropy_decomposition_determinant_2 P₀) (G : ℝ) (𝒲 : Set (equivariant_module (P₀ ⊕ J) B × ℝ)) (U : equivariant_module (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : valuation_data_entropy_decomposition_determinant_3 P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (pair_shift B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def sup_exponential_weight (F : valuation_class_entropy_decomposition_determinant_2 P₀) (G : ℝ) (𝒲 : Set (equivariant_module (P₀ ⊕ J) B × ℝ)) (U : equivariant_module (P₀ ⊕ J) B) : ℝ := sSup (fiber_snd_image F G 𝒲 U)

theorem trivial_fiber_decomposition {V : Type} {X : V → Type} (T : good_tuple_structure_truncated_gauge_approximation B Unit Unit V X) : T = good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl

theorem pairing_distributes_over_finset_sum {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → good_tuple_structure_truncated_gauge_approximation B Z W V X) (U : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X') : wittPair_on_direct_sum (∑ i ∈ s, T i) U = ∑ i ∈ s, wittPair_on_direct_sum (T i) U := by
  funext z w x; simp only [wittPair_on_direct_sum, rel_prod_x, Finset.sum_apply, sum_mul]

theorem pairing_additive_weight_system_pairing {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : good_tuple_structure_truncated_gauge_approximation B Z W V X)
    (U : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X') : wittPair_on_direct_sum (S + T) U = wittPair_on_direct_sum S U + wittPair_on_direct_sum T U := by
  funext z w x; simp only [wittPair_on_direct_sum, rel_prod_x, Pi.add_apply, add_mul]

variable {F : valuation_class_entropy_decomposition_determinant_2 P₀} {𝒲 : Set (equivariant_module (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (h_min_spec : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (h_7 : weak_weight_structure F 𝒲)

theorem sup_weight_nonneg (U : equivariant_module (P₀ ⊕ J) B) : 0 ≤ sup_exponential_weight F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem sup_weight_upper_bound {U : equivariant_module (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : valuation_data_entropy_decomposition_determinant_3 P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (pair_shift B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) : sup_exponential_weight F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha

include p₀ h_min_spec hG h_7

theorem exponential_weight_set_bdd_above (U : equivariant_module (P₀ ⊕ J) B) : BddAbove (fiber_snd_image F G 𝒲 U) := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : structure_dominance_transitive_closure (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B R.T) (Sum.inl ∘ R.y) (wittPair_on_direct_sum U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [map_decomposition_into_indicators U.T, pairing_distributes_over_finset_sum] at H'
  obtain ⟨S, hS, H'⟩ := H'.dyadic_reindexing_split
  have hR : R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.norm_finset_sum_le_padic_norm_bounds_and_embeddings (fun i => S i default default) R.y (s := w.2) (fun i hi => h_7.bound w hw
    (mk_valuation_data_entropy_decomposition_determinant (S i default default) R.y) hi (equivariant_module.Le.trans (T := U.replace_form (indicator_map i _) * w.1) (by
      have := H' i
      rwa [trivial_fiber_decomposition (S i)] at this) (((U.diagonal_entry_le_one i _).le_mul_right_mono _).trans w.1.one_mul_le_self_quadratic_form_ordering))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ h_min_spec]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e : F.val R ≤ w.2 + F.g R.y * Real.log U.size := key
  linarith

theorem each_weight_below_sup {U : equivariant_module (P₀ ⊕ J) B} (R : valuation_data_entropy_decomposition_determinant_3 P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (pair_shift B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ sup_exponential_weight F G 𝒲 U :=
  le_csSup (exponential_weight_set_bdd_above p₀ h_min_spec hG h_7 U) ⟨R, w, hw, h0, H, rfl⟩

theorem sup_weight_is_nonneg_instance : subadditive_monotone_function_weight_system_pairing_2 (sup_exponential_weight F G 𝒲) where
  nonneg := sup_weight_nonneg
  mono S T h := sup_weight_upper_bound (sup_weight_nonneg T) fun R w hw h0 H => each_weight_below_sup p₀ h_min_spec hG h_7 R hw h0 (H.trans (h.le_mul_right_mono _))
  add S T T' := by
    refine sup_weight_upper_bound (add_nonneg (sup_weight_nonneg _) (sup_weight_nonneg _)) fun R w hw h0 H => ?_
    have H' : structure_dominance_transitive_closure (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B R.T) (Sum.inl ∘ R.y) (wittPair_on_direct_sum (T + T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [pairing_additive_weight_system_pairing] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.equivalence_add_decompose
    rw [trivial_fiber_decomposition R₁] at H₁
    rw [trivial_fiber_decomposition R₂] at H₂
    have hR' : R.T = R₁ default default + R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => each_weight_below_sup p₀ h_min_spec hG h_7 (U := S.replace_form T) (mk_valuation_data_entropy_decomposition_determinant (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => each_weight_below_sup p₀ h_min_spec hG h_7 (U := S.replace_form T') (mk_valuation_data_entropy_decomposition_determinant (R₂ default default) R.y) hw h H₂
    have e : F.val R = F.val (mk_valuation_data_entropy_decomposition_determinant (R₁ default default + R₂ default default) R.y) :=
      congrArg (fun T => F.val (mk_valuation_data_entropy_decomposition_determinant T R.y)) hR'
    rw [e]
    by_cases h₁ : R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (sup_weight_nonneg _) (b₂ (hR' ▸ h0))
    by_cases h₂ : R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (sup_weight_nonneg _)
    have := mul_le_mul_of_nonneg_right (F.exp_val_sum_triangle_ineq _ _ R.y (hG _ _) h_min_spec h₁ h₂) (Real.exp_pos (-w.2 / G)).le
    linarith [b₁ h₁, b₂ h₂]

theorem sup_weight_at_one_eq_one : sup_exponential_weight F G 𝒲 1 = 1 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (sup_weight_upper_bound zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [h_7.bound w hw R h0 (H.trans w.1.one_mul_le_self_quadratic_form_ordering)]) h_min_spec.le
  · obtain ⟨w, hw, h0, hs⟩ := h_7.one
    have H := (equivariant_module.lam_ge_1 h0).trans w.1.self_le_one_mul
    refine le_trans ?_ (each_weight_below_sup p₀ h_min_spec hG h_7 (mk_valuation_data_entropy_decomposition_determinant (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (structure_dominance_transitive_closure.trans
        (structure_dominance_transitive_closure.pullback_finite (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.nonneg_s _) h_min_spec.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) h_min_spec.le))

theorem sup_weight_mul_upper_bound (A : valuation_data_entropy_decomposition_determinant_3 P₀) (U : equivariant_module (P₀ ⊕ J) B) :
    sup_exponential_weight F G 𝒲 (pair_shift B J A * U) ≤ Real.exp (F.val A / G) * sup_exponential_weight F G 𝒲 U := by
  refine sup_weight_upper_bound (mul_nonneg (Real.exp_pos _).le (sup_weight_nonneg _)) fun R w hw h0 H => ?_
  obtain ⟨R', k_nonneg, H', hle⟩ := valuation_bound_nested_marginal F p₀ (H.trans (equivariant_module.le_mul_assoc_fwd ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (each_weight_below_sup p₀ h_min_spec hG h_7 (mk_valuation_data_entropy_decomposition_determinant R' _) hw k_nonneg H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A / G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle h_min_spec.le)) (Real.exp_pos _).le

theorem sup_weight_mul_lower_bound (A : valuation_data_entropy_decomposition_determinant_3 P₀) (hA : A.T ≠ 0) (U : equivariant_module (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * sup_exponential_weight F G 𝒲 U ≤ sup_exponential_weight F G 𝒲 (pair_shift B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine sup_weight_upper_bound (div_nonneg (sup_weight_nonneg _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H' : (pair_shift B J (mk_valuation_data_entropy_decomposition_determinant (rel_prod_x A.T R.T) (Sum.elim A.y R.y))).Le (pair_shift B J A * pair_shift B J R) :=
    structure_dominance_transitive_closure.pullback_finite (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := each_weight_below_sup p₀ h_min_spec hG h_7 _ hw (tensor_product_nonzero_weight_system_pairing_2 hA h0) (H'.trans ((H.le_mul_left_mono _).trans (equivariant_module.le_mul_assoc_bwd ..)))
  rwa [valuation_additive_on_product_weight_system_pairing_2 F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this

theorem scaled_bound_inequality_weight_system_pairing {w} (hw : w ∈ 𝒲) (U : equivariant_module (P₀ ⊕ J) B) :
    sup_exponential_weight F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * sup_exponential_weight F G 𝒲 U := by
  refine sup_weight_upper_bound (mul_nonneg (Real.exp_pos _).le (sup_weight_nonneg _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := h_7.mul w hw w' hw'
  have := each_weight_below_sup p₀ h_min_spec hG h_7 R hw'' h0
    (H.trans ((equivariant_module.le_mul_assoc_fwd ..).trans ((equivariant_module.le_mul_swap ..).trans (H'.le_mul_left_mono U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2 / G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) h_min_spec.le))
    (Real.exp_pos _).le

theorem existence_bounded_section : ∃ ψ : entropy_function_axioms (P₀ ⊕ J) B G, ψ.formal_smoothness F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := sup_weight_is_nonneg_instance p₀ h_min_spec hG h_7
  have h1 : ∀ U, sup_exponential_weight F G 𝒲 (1 * U) = sup_exponential_weight F G 𝒲 U := fun U => hm.congr U.one_mul_le_self_quadratic_form_ordering U.self_le_one_mul
  let R : Set (ℝ × equivariant_module (P₀ ⊕ J) B × ℝ × equivariant_module (P₀ ⊕ J) B) := {r |
    (∃ A : valuation_data_entropy_decomposition_determinant_3 P₀, r = (1, pair_shift B J A, Real.exp (F.val A / G), 1)) ∨
    (∃ A : valuation_data_entropy_decomposition_determinant_3 P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, pair_shift B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, germ_coe_ring_hom_etale_algebra_analytic_topology⟩ := (size_plus_one_cone_is_closed.step_indicator_diff_orthogonal_pair_lattice_steps R).summand_weight (f := sup_exponential_weight F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [sup_weight_mul_upper_bound p₀ h_min_spec hG h_7 A U, sup_weight_mul_lower_bound p₀ h_min_spec hG h_7 A hA U, scaled_bound_inequality_weight_system_pairing p₀ h_min_spec hG h_7 hw U]⟩
    (sup_weight_at_one_eq_one p₀ h_min_spec hG h_7)
  obtain ⟨ψ, hψ⟩ := multiplicative_function_log_representation h_min_spec hg g1 germ_coe_ring_hom_etale_algebra_analytic_topology
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0 : T = 0
    · rw [h0, tensor_map_zero, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨mk_valuation_data_entropy_decomposition_determinant T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨mk_valuation_data_entropy_decomposition_determinant T y, h0, rfl⟩)) 1
    simp only [germ_coe_ring_hom_etale_algebra_analytic_topology, g1, one_mul, mul_one] at a b
    refine (hψ (pair_shift B J (mk_valuation_data_entropy_decomposition_determinant T y)) (tensor_map_nonzero_iff.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ h_min_spec.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [germ_coe_ring_hom_etale_algebra_analytic_topology, g1, one_mul, mul_one] at a
    have hp : 0 < g w.1 := zero_lt_one.trans_le (g1 ▸ subadditive_monotone_function_weight_system_pairing_2.mono hg _ _ (equivariant_module.lam_ge_1 h0))
    rw [hψ _ h0, ← le_div_iff₀' h_min_spec, Real.log_le_iff_le_exp hp]
    exact a

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
