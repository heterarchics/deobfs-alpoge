module
public import Proofs.valuation_ring_hom_properties_2
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity
open diophantine_approximation_height_bounds NumberField MvPolynomial Module Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2

theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : has_small_degree_annihilator e t) (he : e ≤ e') :
    has_small_degree_annihilator e' t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, integrality_degree_monotone_polynomial_homogenization_lift hb he, hz⟩

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hg

theorem bounded_monotone_params {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : height_bound_exists_diophantine_approximation_framework_2 e r t) (he : e ≤ e') (hr : r ≤ r') : height_bound_exists_diophantine_approximation_framework_2 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem monotone_finite_field_bound {τ K : Type} [Field K] {g g' : ℕ} {y : τ → K} {S : Finset K} (h : bounded_family_operations g y S) (hg : g ≤ g') :
    bounded_family_operations g' y S :=
  ⟨h.1.trans hg, fun x hx => approximation_monotone_in_degree_approximation_ring_operations (h.2 x hx) hg⟩

theorem interpolation_degree_monotone {τ K F : Type} [Field K] [Field F] {e e' : ℕ} {y : τ → K} {z : valuation_data_diophantine_approximation_framework_2 K F}
    (h : exponent_bound_membership e y z) (he : e' ≤ e) : exponent_bound_membership e' y z :=
  fun f hf => h f (approximation_monotone_in_degree_approximation_ring_operations hf he)

namespace filtration_data_structure_submodule_filtration_floor_decomposition
variable (X : filtration_data_structure_submodule_filtration_floor_decomposition)

theorem structure_degree_bound_monotone {g g' : ℕ} (h : X.size_bound_class g) (hg : g ≤ g') : X.size_bound_class g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg,
    ⟨fun j => approximation_monotone_in_degree_approximation_ring_operations (h.size.1 j) hg, fun l => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.1 l) hg,
      fun i => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.2 i) hg⟩⟩

theorem implies_nonneg_J {N : ℕ} {J : ℝ} (h : X.height_bound_algebraic_independence N J) : 0 ≤ J :=
  (Nat.cast_nonneg N).trans h.1

theorem property_monotone_nullstellensatz_lift_framework_4 {g g' : ℕ} {J : ℝ} (h : X.height_bound_embedding_conditions_and_enumeration g J) (hg : g ≤ g') (left_kernel_of_one_minus_eps : 0 ≤ J) : X.height_bound_embedding_conditions_and_enumeration g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) left_kernel_of_one_minus_eps
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

theorem antitone_in_N_height_bound_descent_and_lift {N N' : ℕ} {J : ℝ} (h : X.height_bound_algebraic_independence N J) (hN : N' ≤ N) : X.height_bound_algebraic_independence N' J := by
  refine ⟨(Nat.cast_le.mpr hN).trans h.1, fun k => le_trans ?_ (h.2 k)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (height_nonneg_height_reduction_main_theorem _)

theorem mono_exponent_x {g g' e e' : ℕ} {J : ℝ} (h : X.valuation_compatibility_state_machine_expansion g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.valuation_compatibility_state_machine_expansion g' e' J :=
  ⟨structure_degree_bound_monotone X h.1 hg, property_monotone_nullstellensatz_lift_framework_4 X h.2.1 hg (implies_nonneg_J X h.2.2.1), antitone_in_N_height_bound_descent_and_lift X h.2.2.1 he,
    interpolation_degree_monotone h.2.2.2 he⟩

theorem finset_property_monotone {g g' : ℕ} {Φ : Finset X.K} (h : X.fiber_data_structure g Φ) (hg : g ≤ g') : X.fiber_data_structure g' Φ :=
  ⟨monotone_finite_field_bound h.1 hg, h.2⟩

theorem has_derivatives_monotone {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : X.vertical_independent g v) (hg : g ≤ g') :
    X.vertical_independent g' v :=
  ⟨h.1, h.2.1, fun a i => approximation_monotone_in_degree_approximation_ring_operations (h.2.2 a i) hg⟩

theorem monotone_in_degree_monotonicity_of_valuation_and_height_conditions_6 {g g' r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (h : X.lie_closed g v)
    (hg : g ≤ g') : X.lie_closed g' v :=
  ⟨has_derivatives_monotone X h.1 hg, h.2⟩

theorem combined_monotone_in_degree_and_bound {e e' : ℕ} {r r' : ℝ} (h : X.local_approximation e r) (he : e ≤ e') (hr : r ≤ r') : X.local_approximation e' r' :=
  h.imp (fun h => eval_vanishes_monotone h he) fun h => bounded_monotone_params h he hr

theorem bound_monotone_in_Lambda {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w with
  | none => exact Real.exp_le_exp.mpr h
  | some q => exact le_rfl

theorem monotone_in_Lambda {E : Finset Nat.Primes} {Φ : Finset X.K} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    {Λ Λ' : ℝ} (h : X.invertible_bounded E Φ v Λ) (hΛ : Λ ≤ Λ') : X.invertible_bounded E Φ v Λ' := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun w f hf ha a => (hb w f hf ha a).trans (bound_monotone_in_Lambda hΛ w)⟩

theorem iterate_bound_transfer (mono : bound_transfer_lemma) {G G' : ℕ → ℕ} (values : ultrafilter_limit_field_axioms G) (hG : good_function_structure_probabilistic_independence_bounds G) {g g₁ k : ℕ}
    {J : ℝ} (hg₁ : g ≤ g₁) (hk : g₁ ≤ G^[k] g) (hG' : ∀ b ≥ g, G^[k + 1 + 3] b ≤ G' b) (h : X.existence_condition_embedding_conditions_and_enumeration G' g J) :
    X.valuation_compatibility_state_machine_expansion g₁ (G g₁) J := by
  have hle : g₁ ≤ G g₁ := (good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG g₁).le
  have hk' : G g₁ ≤ G^[k + 1] g := by
    rw [Function.iterate_succ_apply']; exact hG.1 hk
  have hd := mono G G' X g (G g₁) (k + 1) J hG (hg₁.trans hle) hk' hG' h
  have hr := (values X (G g₁) J).1 hd
  exact ⟨structure_degree_bound_monotone X h.1 hg₁, property_monotone_nullstellensatz_lift_framework_4 X h.2.1 hg₁ (implies_nonneg_J X hr.2.2.1), hr.2.2.1, hr.2.2.2⟩

def mk_indep_data (hy : AlgebraicIndependent ℚ X.y) : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hy⟩

def mk_setup_from {g : ℕ} (h : X.size_bound_class g) : alg_indep_data_algebraic_independence_bounding := mk_indep_data X h.indep

end filtration_data_structure_submodule_filtration_floor_decomposition
end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity
