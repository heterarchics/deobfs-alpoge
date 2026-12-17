module
public import Proofs.derivation_span_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.determinant_height_bound
open Filter Matrix bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois

theorem determinant_bound_by_hadamard {r : ℕ} (w : AbsoluteValue ℚ ℝ) (N : Matrix (Fin r) (Fin r) ℚ) {B : ℝ}
    (hB : ∀ b c, w (N b c) ≤ B) : w N.det ≤ defect_quantity w (r.factorial : ℝ) * B ^ r := by
  have log_height_bound : ∀ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) ≤ B ^ r := by
    intro σ
    have h1 : w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) = w (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, map_prod]
    calc ∏ i, w (N (σ i) i) ≤ ∏ _i : Fin r, B :=
          Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
      _ = B ^ r := by simp
  rw [Matrix.det_apply]
  unfold defect_quantity
  split_ifs with hna
  · have kernel_nonzero : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty := Finset.univ_nonempty
    rw [one_mul]
    exact (hna.apply_sum_le_sup kernel_nonzero).trans (Finset.sup'_le kernel_nonzero _ fun σ _ => log_height_bound σ)
  · calc w (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, N (σ i) i)
        ≤ ∑ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) := w.sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := Finset.sum_le_sum fun σ _ => log_height_bound σ
      _ = (r.factorial : ℝ) * B ^ r := by simp [Fintype.card_perm]

theorem abs_val_nonneg (w : AbsoluteValue ℚ ℝ) (r : ℕ) : 0 ≤ defect_quantity w (r.factorial : ℝ) := by
  unfold defect_quantity
  split_ifs <;> positivity

theorem low_rank_decomp_key_ineq (𝒮 : setup_data) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 ≤ bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_nonneg]

theorem det_valuation_bound_determinant_height_bound (option_eval_helper : product_formula_axiom) {𝒮 : setup_data} (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes)
    (det_bound_divisibility : 𝒮.𝔸.val i e.det = (e.map (𝒮.𝔸.val i)).det)
    (hmul : ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.log_derivatives v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.log_derivatives v f a))
    (h_rho_short : ∀ f ∈ Φ, X.valid_row_add_condition i w f → ∀ c, weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i ((e *ᵥ X.log_derivatives v f) c)) ≤ bound 𝒮 (-μ) i w) :
    weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i e.det) * max_det_abs (choose_witness w) (prodLift_x X Φ (derivation_log_map X v) i w) ≤
      defect_quantity (choose_witness w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r * 1 := by
  have hw : ∀ x, weighted_norm_adelic_transcendence_setup w x = choose_witness w x := fun x => (option_eval_helper.1 w x).symm
  have hB0 := low_rank_decomp_key_ineq 𝒮 (-μ) i w
  have hR : 0 ≤ defect_quantity (choose_witness w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r :=
    mul_nonneg (abs_val_nonneg _ r) (pow_nonneg hB0 r)
  rw [mul_one, det_bound_divisibility, hw, max_det_abs, Real.mul_iSup_of_nonneg ((choose_witness w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ b, X.valid_row_add_condition i w (f b).1
  · have hM : (Matrix.of fun b a => prodLift_x X Φ (derivation_log_map X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose =
        Matrix.of fun b c => 𝒮.𝔸.val i ((e *ᵥ X.log_derivatives v (f b).1) c) := by
      ext b c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply, prodLift_x,
        cubic_diophantine_bound_for_helper_fn b, ↓reduceIte]
      rw [hmul _ (f b).2 c]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← map_mul, show (e.map (𝒮.𝔸.val i)).det * (Matrix.of fun b a => prodLift_x X Φ (derivation_log_map X v) i w (f b) a).det =
        ((Matrix.of fun b a => prodLift_x X Φ (derivation_log_map X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose).det by
      rw [Matrix.det_mul, Matrix.det_transpose, mul_comm], hM]
    refine determinant_bound_by_hadamard (choose_witness w) _ fun b c => ?_
    rw [Matrix.of_apply, ← hw]
    exact h_rho_short _ (f b).2 (cubic_diophantine_bound_for_helper_fn b) c
  · obtain ⟨b, hb⟩ := not_forall.1 cubic_diophantine_bound_for_helper_fn
    have hz : (Matrix.of fun b a => prodLift_x X Φ (derivation_log_map X v) i w (f b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [prodLift_x, hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem lower_bound_on_limit (values : ultrafilter_limit_field_axioms) (option_eval_helper : product_formula_axiom) (prop_lift_pres_b : derivation_height_limit_existence) (sum : bound_log_inequality) {𝒮 : setup_data}
    (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) (hΦ : X.fiber_data_structure Φ)
    (boolean_component_weight : X.vertical_independent v) (hs : X.invertible_bounded Φ v μ) : X.atom_2 Φ (X.log_derivatives v) ≤ r * μ := by
  obtain ⟨e, he, h_rho_short⟩ := hs
  obtain ⟨-, -, -, -, -, hsum, -, det_bound_divisibility⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨cone_satisfaction, hlim⟩ := prop_lift_pres_b 𝒮 X Φ (Fin r) v r v hΦ boolean_component_weight boolean_component_weight rfl
  have hmul : ∀ᶠ i in 𝒮.U, ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.log_derivatives v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.log_derivatives v f a) := by
    refine (Filter.eventually_all_finset Φ).2 fun f _ => Filter.eventually_all.2 fun c => ?_
    filter_upwards [hsum (Fin r) Finset.univ (fun a => e c a * X.log_derivatives v f a),
      Filter.eventually_all.2 fun a => 𝒮.𝔸.val_mul (e c a) (X.log_derivatives v f a)] with i h1 h2
    rw [show (e *ᵥ X.log_derivatives v f) c = ∑ a ∈ Finset.univ, e c a * X.log_derivatives v f a from rfl, h1.1]
    exact Finset.sum_congr rfl fun a _ => h2 a
  have h_approx_cond_2 := Filter.eventually_all.2 h_rho_short
  have key : X.atom_2 Φ (X.log_derivatives v) + (r : ℝ) * (-μ) ≤ 0 := by
    refine sum 𝒮 (fun i w => max_det_abs (choose_witness w) (prodLift_x X Φ (derivation_log_map X v) i w)) (fun _ _ => 1)
      (X.atom_2 Φ (X.log_derivatives v)) 0 (-μ) (r.factorial : ℝ) r e.det he ?_ hlim ?_
    · filter_upwards [cone_satisfaction, hmul, h_approx_cond_2, det_bound_divisibility (Fin r) e] with i hg hm hs hd
      refine ⟨hg.2, by simp, fun w => ⟨hg.1 w, one_pos, ?_⟩⟩
      refine det_valuation_bound_determinant_height_bound option_eval_helper X Φ v e μ i w hd hm fun f hf ha c => ?_
      have hb : bound 𝒮 (-μ) i w = w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1 := by
        cases w <;> simp [bound]
      rw [hb]
      exact hs c w f hf ha
    · simp
  linarith

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.determinant_height_bound

namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance

theorem stationary_condition_implication_chain : stationary_condition_implication := by
  intro values option_eval_helper prop_lift_pres_b sum 𝒮 X Φ r v μ hΦ boolean_component_weight h_rho_short η hη
  let V : Set ℝ := {x | ∃ Φ', X.fiber_data_structure Φ' ∧ Φ ⊆ Φ' ∧ X.atom_2 Φ' (X.log_derivatives v) = x}
  have kernel_nonzero : V.Nonempty := ⟨_, Φ, hΦ, subset_rfl, rfl⟩
  have hbdd : BddAbove V := ⟨r * μ, by
    rintro _ ⟨Φ', h1, h2, rfl⟩
    exact determinant_height_bound.lower_bound_on_limit values option_eval_helper prop_lift_pres_b sum X Φ' v μ h1 boolean_component_weight (h_rho_short Φ' h1 h2)⟩
  obtain ⟨_, ⟨Φ₁, h1, h2, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup kernel_nonzero (sub_lt_self (sSup V) hη)
  refine ⟨Φ₁, h1, h2, fun Φ' h_coeff_eq_4 h2' => ?_⟩
  have : X.atom_2 Φ' (X.log_derivatives v) ≤ sSup V := le_csSup hbdd ⟨Φ', h_coeff_eq_4, h2.trans h2', rfl⟩
  linarith

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance
