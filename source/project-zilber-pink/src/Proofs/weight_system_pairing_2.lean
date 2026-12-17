module

public import Proofs.quadratic_form_ordering
public import Proofs.weight_system_pairing

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def pair_shift (B J : Type) (R : valuation_data_entropy_decomposition_determinant_3 P₀) : equivariant_module (P₀ ⊕ J) B :=
  ⟨Unit, Unit, R.V, R.X, compatible_family_truncated_gauge_approximation.weighted_sum_const B R.T, Sum.inl ∘ R.y⟩

structure weak_weight_structure (F : valuation_class_entropy_decomposition_determinant_3 P₀) (𝒲 : Set (equivariant_module (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : valuation_data_entropy_decomposition_determinant_3 P₀, R.T ≠ 0 → (pair_shift B J R).Le w.1 → F.val R ≤ w.2

def fiber_image_set_finite_branch_covering (F : valuation_class_entropy_decomposition_determinant_3 P₀) (G : ℝ) (𝒲 : Set (equivariant_module (P₀ ⊕ J) B × ℝ)) (U : equivariant_module (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : valuation_data_entropy_decomposition_determinant_3 P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (pair_shift B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def def_sup_weighted_function (F : valuation_class_entropy_decomposition_determinant_3 P₀) (G : ℝ) (𝒲 : Set (equivariant_module (P₀ ⊕ J) B × ℝ)) (U : equivariant_module (P₀ ⊕ J) B) : ℝ :=
  sSup (fiber_image_set_finite_branch_covering F G 𝒲 U)

theorem bifunctor_map_id_identity {V : Type} {X : V → Type} (T : compatible_family_truncated_gauge_approximation B Unit Unit V X) :
    T = compatible_family_truncated_gauge_approximation.weighted_sum_const B (T default default) := by
  funext z w
  rw [Subsingleton.elim z default, Subsingleton.elim w default]
  rfl

theorem bifunctor_map_sum_distributes {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → compatible_family_truncated_gauge_approximation B Z W V X) (U : compatible_family_truncated_gauge_approximation B Z' W' V' X') :
    product_of_structures (∑ i ∈ s, T i) U = ∑ i ∈ s, product_of_structures (T i) U := by
  funext z w x; simp only [product_of_structures, pair_map_from_product, Finset.sum_apply, sum_mul]

theorem pairing_additive_weight_system_pairing {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : compatible_family_truncated_gauge_approximation B Z W V X)
    (U : compatible_family_truncated_gauge_approximation B Z' W' V' X') : product_of_structures (S + T) U = product_of_structures S U + product_of_structures T U := by
  funext z w x; simp only [product_of_structures, pair_map_from_product, Pi.add_apply, add_mul]

variable {F : valuation_class_entropy_decomposition_determinant_3 P₀} {𝒲 : Set (equivariant_module (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (h_min_spec : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (h_10 : weak_weight_structure F 𝒲)

theorem sup_weight_nonneg (U : equivariant_module (P₀ ⊕ J) B) : 0 ≤ def_sup_weighted_function F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem sup_exp_bound_upper_bound {U : equivariant_module (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : valuation_data_entropy_decomposition_determinant_3 P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (pair_shift B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) :
    def_sup_weighted_function F G 𝒲 U ≤ a :=
  Real.sSup_le (by rintro _ ⟨R, w, hw, h0, H, rfl⟩; exact h R w hw h0 H) ha

include p₀ h_min_spec hG h_10

theorem exp_sup_bdd_above (U : equivariant_module (P₀ ⊕ J) B) : BddAbove (fiber_image_set_finite_branch_covering F G 𝒲 U) := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : structure_dominance_transitive_closure (compatible_family_truncated_gauge_approximation.weighted_sum_const B R.T) (Sum.inl ∘ R.y) (product_of_structures U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [map_decomposition_into_indicators U.T, bifunctor_map_sum_distributes] at H'
  obtain ⟨R', hR, hR'⟩ := structure_dominance_transitive_closure.split_algebra_map_by_predicate _ H'
  have hs : R.T = ∑ i, R' i default default := by
    simpa only [compatible_family_truncated_gauge_approximation.weighted_sum_const, Finset.sum_apply] using congrFun (congrFun hR default) default
  have key := F.sum_beta_bound (fun i => R' i default default) R.y (s := w.2) (fun i hi => by
      have h := hR' i
      rw [bifunctor_map_id_identity (R' i)] at h
      exact h_10.bound w hw _ hi
        ((show (pair_shift B J (approx_of_leq_R _ R.y)).Le (U.replace_form (indicator_map i _) * w.1) from h).trans
        (((U.diagonal_entry_le_one i _).Z_mul_right _).trans (equivariant_module.one_mul_le _)))) (hs ▸ h0)
  rw [← hs] at key
  have hl := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ h_min_spec]
  change F.val R ≤ w.2 + F.g R.y * Real.log U.size at key
  linarith

theorem exp_term_le_sup {U : equivariant_module (P₀ ⊕ J) B} (R : valuation_data_entropy_decomposition_determinant_3 P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0)
    (H : (pair_shift B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ def_sup_weighted_function F G 𝒲 U :=
  le_csSup (exp_sup_bdd_above p₀ h_min_spec hG h_10 U) ⟨R, w, hw, h0, H, rfl⟩

theorem exp_sup_nonneg : subadditive_monotone_function_weight_system_pairing_3 (def_sup_weighted_function F G 𝒲) where
  nonneg := sup_weight_nonneg
  mono S T h := sup_exp_bound_upper_bound (sup_weight_nonneg _) fun R w hw h0 H =>
    exp_term_le_sup p₀ h_min_spec hG h_10 R hw h0 (H.trans (h.Z_mul_right w.1))
  add S T T' := sup_exp_bound_upper_bound (add_nonneg (sup_weight_nonneg _) (sup_weight_nonneg _)) fun R w hw h0 H => by
    have H' : structure_dominance_transitive_closure (compatible_family_truncated_gauge_approximation.weighted_sum_const B R.T) (Sum.inl ∘ R.y) (product_of_structures T w.1.T + product_of_structures T' w.1.T)
        (Sum.elim S.y w.1.y) := by rw [← pairing_additive_weight_system_pairing]; exact H
    obtain ⟨R₁, R₂, hR, h₁, h₂⟩ := structure_dominance_transitive_closure.loc_sum_decomposition H'
    rw [bifunctor_map_id_identity R₁] at h₁; rw [bifunctor_map_id_identity R₂] at h₂
    have hs : R.T = R₁ default default + R₂ default default :=
      congrFun (congrFun hR default) default
    rcases eq_or_ne (R₁ default default) 0 with e₁ | e₁
    · rw [e₁, zero_add] at hs; rw [← hs] at h₂
      exact (exp_term_le_sup p₀ h_min_spec hG h_10 (U := S.replace_form T') R hw h0 h₂).trans
        (le_add_of_nonneg_left (sup_weight_nonneg _))
    rcases eq_or_ne (R₂ default default) 0 with e₂ | e₂
    · rw [e₂, add_zero] at hs; rw [← hs] at h₁
      exact (exp_term_le_sup p₀ h_min_spec hG h_10 (U := S.replace_form T) R hw h0 h₁).trans
        (le_add_of_nonneg_right (sup_weight_nonneg _))
    have h := F.exp_sum_valuation_subadditivity _ _ R.y (hG _ R.y) h_min_spec e₁ e₂
    rw [← hs] at h
    exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-w.2 / G))).trans
      ((add_mul ..).le.trans (add_le_add (exp_term_le_sup p₀ h_min_spec hG h_10 (U := S.replace_form T) (approx_of_leq_R _ R.y) hw e₁ h₁)
      (exp_term_le_sup p₀ h_min_spec hG h_10 (U := S.replace_form T') (approx_of_leq_R _ R.y) hw e₂ h₂)))

theorem exp_sup_one_eq_one : def_sup_weighted_function F G 𝒲 1 = 1 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (sup_exp_bound_upper_bound zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div, div_le_iff₀ h_min_spec, zero_mul]
    linarith [h_10.bound w hw R h0 (H.trans (equivariant_module.one_mul_le _))]
  obtain ⟨w, hw, h0, h2⟩ := h_10.one
  let R := approx_of_leq_R (fun _ : (∀ _ : Empty, Unit) => (1 : ℚ)) (Empty.elim : Empty → P₀)
  have H : (pair_shift B J R).Le (1 * w.1) :=
    (show (pair_shift B J R).Le 1 from morphism_from_empty_indexed (eval2_U_j_scaling B 1) Empty.elim _ default default
      fun e => e.elim).trans ((equivariant_module.lam_ge_1 h0).trans (equivariant_module.le_one_mul w.1))
  refine le_trans ?_
    (exp_term_le_sup p₀ h_min_spec hG h_10 R hw (fun h => one_ne_zero (congrFun h fun e => e.elim)) H)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.s_nonneg _) h_min_spec.le))
    (Real.one_le_exp (div_nonneg (by linarith) h_min_spec.le))

theorem exp_sup_mul_le (A : valuation_data_entropy_decomposition_determinant_3 P₀) (U : equivariant_module (P₀ ⊕ J) B) :
    def_sup_weighted_function F G 𝒲 (pair_shift B J A * U) ≤ Real.exp (F.val A / G) * def_sup_weighted_function F G 𝒲 U :=
  sup_exp_bound_upper_bound (mul_nonneg (Real.exp_nonneg _) (sup_weight_nonneg _)) fun R w hw h0 H => by
    obtain ⟨R', k_nonneg, hR', hle⟩ := valuation_bound_decomposition F p₀ (H.trans (equivariant_module.mul_assoc_le_right _ _ _)) h0
    have e := Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle h_min_spec.le)
    rw [add_div, Real.exp_add] at e
    exact (mul_le_mul_of_nonneg_right e (Real.exp_nonneg _)).trans ((mul_assoc ..).le.trans
      (mul_le_mul_of_nonneg_left (exp_term_le_sup p₀ h_min_spec hG h_10 (U := U) _ hw k_nonneg hR') (Real.exp_nonneg _)))

theorem exp_sup_mul_ge (A : valuation_data_entropy_decomposition_determinant_3 P₀) (hA : A.T ≠ 0) (U : equivariant_module (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * def_sup_weighted_function F G 𝒲 U ≤ def_sup_weighted_function F G 𝒲 (pair_shift B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine sup_exp_bound_upper_bound (div_nonneg (sup_weight_nonneg _) (Real.exp_nonneg _)) fun R w hw h0 H => ?_
  rw [le_div_iff₀' (Real.exp_pos _)]
  have pair_shift_le_product : (pair_shift B J (approx_of_leq_R (pair_map_from_product A.T R.T) (Sum.elim A.y R.y))).Le (pair_shift B J A * pair_shift B J R) :=
    structure_dominance_transitive_closure.map_down (Equiv.punitProd _).symm (fun _ => ((), ())) (g := id)
      (fun v _ _ h => h v (by cases v <;> rfl)) fun _ _ _ => rfl
  have h := exp_term_le_sup p₀ h_min_spec hG h_10 (U := pair_shift B J A * U) _ hw (tensor_product_nonzero_weight_system_pairing_4 hA h0)
    (pair_shift_le_product.trans ((H.le_mul_left_mono _).trans (equivariant_module.mul_assoc_le_left _ _ _)))
  rwa [valuation_additive_on_product_weight_system_pairing_3 F hA h0, add_div, Real.exp_add, mul_assoc] at h

theorem exp_sup_w_mul_le {w} (hw : w ∈ 𝒲) (U : equivariant_module (P₀ ⊕ J) B) :
    def_sup_weighted_function F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * def_sup_weighted_function F G 𝒲 U :=
  sup_exp_bound_upper_bound (mul_nonneg (Real.exp_nonneg _) (sup_weight_nonneg _)) fun R w' hw' h0 H => by
    obtain ⟨w'', hw'', hle, h2⟩ := h_10.mul w hw w' hw'
    have h := exp_term_le_sup p₀ h_min_spec hG h_10 R hw'' h0
      (((H.trans (equivariant_module.mul_assoc_le_right _ _ _)).trans (equivariant_module.mul_comm_le _ _ _)).trans (hle.le_mul_left_mono U))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _))
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := div_le_div_of_nonneg_right (show -w'.2 ≤ w.2 + -w''.2 by linarith) h_min_spec.le
    rw [add_div] at this
    linarith

theorem rep_ratfunc_extension : ∃ ψ : entropy_function_axioms (P₀ ⊕ J) B G, ψ.entropy_compatibility F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := exp_sup_nonneg p₀ h_min_spec hG h_10
  obtain ⟨g, ⟨hg, hR⟩, g1, gl_int_to_matrix_R⟩ := (cone_subadditive_monotone.predicate_monotone_in_radius_v2 {r |
      (∃ A : valuation_data_entropy_decomposition_determinant_3 P₀, r = (1, pair_shift B J A, Real.exp (F.val A / G), 1)) ∨
      (∃ A : valuation_data_entropy_decomposition_determinant_3 P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, pair_shift B J A)) ∨
      ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}).summand_weight (f := def_sup_weighted_function F G 𝒲) ⟨hm, by
    rintro r (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;>
      simp only [one_mul, hm.congr (equivariant_module.one_mul_le _) (equivariant_module.le_one_mul _)]
    exacts [exp_sup_mul_le p₀ h_min_spec hG h_10 A U, exp_sup_mul_ge p₀ h_min_spec hG h_10 A hA U,
      exp_sup_w_mul_le p₀ h_min_spec hG h_10 hw U]⟩ (exp_sup_one_eq_one p₀ h_min_spec hG h_10)
  obtain ⟨ψ, hψ⟩ := log_multiplicative_existence h_min_spec hg g1 gl_int_to_matrix_R
  refine ⟨ψ, fun T y => ?_, fun w hw hT => ?_⟩
  · rcases eq_or_ne T 0 with rfl | hT
    · rw [tensor_map_zero, ψ.zero, F.zero]
    have bound_monotone_exponent := hR _ (Or.inl ⟨approx_of_leq_R T y, rfl⟩) 1
    have hlo := hR _ (Or.inr (Or.inl ⟨approx_of_leq_R T y, hT, rfl⟩)) 1
    simp only [gl_int_to_matrix_R, g1, one_mul, mul_one] at bound_monotone_exponent hlo
    refine (hψ (pair_shift B J (approx_of_leq_R T y)) (embedding_nonzero_iff.2 hT)).trans ?_
    rw [le_antisymm bound_monotone_exponent hlo, Real.log_exp, mul_div_cancel₀ _ h_min_spec.ne']
    rfl
  · have h := hR _ (Or.inr (Or.inr ⟨w, hw, rfl⟩)) 1
    simp only [gl_int_to_matrix_R, g1, one_mul, mul_one] at h
    rw [hψ w.1 hT, ← le_div_iff₀' h_min_spec, Real.log_le_iff_le_exp
      (zero_lt_one.trans_le (g1 ▸ hg.mono _ _ (equivariant_module.lam_ge_1 hT)))]
    exact h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
