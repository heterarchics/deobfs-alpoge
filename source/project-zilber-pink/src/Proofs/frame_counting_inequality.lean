module

public import Proofs.box_parameter_encoding
public import Proofs.box_counting_divisor_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.matrix_reduction_relation
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma counting_bound_with_symmetry {integral_matrix Λ A seminorm_structure : Type} [Fintype integral_matrix] [Fintype A] [Fintype seminorm_structure] {sd : Λ → Bool} (G : (Λ → F) → A → p_adic_condition)
    (nm : (Λ → F) → A → seminorm_structure → F) (b : (seminorm_structure → F) → ℝ)
    (hb : ∀ ν, involutive_structure sd (b ν) fun z => ∑ a, lift_equiv (nm z a = ν) * G z a) (P : (integral_matrix → Λ → F) → (integral_matrix → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    involutive_structure (fun p : integral_matrix × Λ => sd p.2) (B + (card integral_matrix * card seminorm_structure : ℕ)) fun z =>
      ∑ a : integral_matrix → A, lift_equiv (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let vanishing_support_condition : (integral_matrix → seminorm_structure → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, involutive_structure (fun p : integral_matrix × Λ => sd p.2) B fun z => lift_equiv (vanishing_support_condition ν) *
      ∏ t, ∑ a, lift_equiv (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : vanishing_support_condition ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((involutive_structure.height_prod_le fun t => (hb (ν t)).project_all (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [positive_eq_one hν, one_mul]
      simpa only [e] using hB z a p g
    · exact involutive_structure.integrable_zero_2.congr fun _ => by rw [negative_eq_zero hν, zero_mul]
  refine (involutive_structure.sum_finite_index (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum_prod_distrib_finite, mul_sum, prod_mul_distrib, indicator_prod_eq_forall, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (lift_equiv (vanishing_support_condition _)), indicator_delta_left]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (prop_to_field_indicator_iff ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def pair_shift (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
def conditional_split (x : bool_vec T → Q × Λ ⊕ Bool × Q × S → F) (t : bool_vec T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (pair_shift t.2 v)

lemma parity_split_bound [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((bool_vec T × Q) × (Λ ⊕ Bool × S) → F) → p_adic_condition} (c : Bool)
    (H : involutive_structure (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    tensor_rank (card (bool_vec T → Q × S → F) / 2 ^ Δ) (fun (q : (bool_vec T → Q × Λ → F) × (bool_vec T → Q × S → F)) b =>
      Φ fun p => conditional_split (min_add_x q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((tensor_rank.comp H (fun q p => conditional_split (min_add_x q.1 q.2 q.2) p.1 p.2) fun b p => conditional_split (min_add_x 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_function_type_box_counting_inequalities_3, card_function_type_box_counting_inequalities_3]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

lemma frame_counting_inequality [Fintype Q] [Fintype Λ] [Fintype S] {A seminorm_structure : Type} [Fintype A] [Fintype seminorm_structure] {period_domain_seminorm_axiom_bundle : Frame}
    {h i c m m' : ℕ} (hF : period_domain_seminorm_axiom_bundle.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → p_adic_condition)
    (nm : (Λ ⊕ Bool × S → F) → A → seminorm_structure → F) (b : (seminorm_structure → F) → Bool → ℝ)
    (hG : ∀ z a, central_idempotent_structure 0 i (G z a) ∧ p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (bool_vec T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, involutive_structure (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, lift_equiv (nm z a = ν) * G z a)
    (shift_le_out hypothesis_structure_nonzero_weights : (bool_vec T × Q → Λ ⊕ Bool × S → F) → (bool_vec T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (shift_le_out z a → shift_le_out z' a') ∧ (hypothesis_structure_nonzero_weights z' a' → hypothesis_structure_nonzero_weights z a))
    (hB : ∀ z a, shift_le_out z a → ¬ hypothesis_structure_nonzero_weights z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - period_domain_seminorm_axiom_bundle.Δ - (card (bool_vec T × Q) * card seminorm_structure : ℕ))) :
    is_morphism_data period_domain_seminorm_axiom_bundle h i 1 c
      (fun z a a' => ∑ y, lift_equiv (shift_le_out (conditional_split (min_add_x z a a')) y) * ∏ t, G (conditional_split (min_add_x z a a') t) (y t))
      fun z a a' => ∑ y, lift_equiv (shift_le_out (conditional_split (min_add_x z a a')) y ∧ hypothesis_structure_nonzero_weights (conditional_split (min_add_x z a a')) y) *
        ∏ t, G (conditional_split (min_add_x z a a') t) (y t) := by
  let sd : (bool_vec T × Q → Λ ⊕ Bool × S → F) → (bool_vec T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => shift_le_out z a ∧ ¬ hypothesis_structure_nonzero_weights z a ∧ sd z a = c
  have cut := fun c => parity_split_bound (Δ := period_domain_seminorm_axiom_bundle.Δ) c (counting_bound_with_symmetry G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - period_domain_seminorm_axiom_bundle.Δ - (card (bool_vec T × Q) * card seminorm_structure : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have term_soudpy : ∀ (R : (bool_vec T × Q → A) → Prop) (z : bool_vec T × Q → _), central_idempotent_structure 0 i (∑ y, lift_equiv (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun _ _ => (is_sign_type_value.lift_equiv _).term_soudpy.mul (central_idempotent_structure.height_prod_le fun _ _ => (hG _ _).1)
  have fiber_norm_scaling : ∀ (R : (bool_vec T × Q → A) → Prop) (z : bool_vec T × Q → _),
      p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (∑ y, lift_equiv (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (bool_vec T × Q) * (m' + m)) := fun R z => by
    refine (norm_finset_sum_le_circuit_complexity_encoding _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (bool_vec T × Q)) fun y _ => ?_).trans ?_)
    · refine norm_mul_le_circuit_complexity_encoding.trans ((mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_3 _ _) (unit_norm_leq_one _)).trans ?_)
      refine (norm_finset_prod_le_circuit_complexity_encoding _ _).trans ((prod_le_prod₀ (fun _ _ => norm_nonneg_normed_cone_structure_3 _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card_function_type_box_counting_inequalities_3, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine is_morphism_data.drop (schmidt_subspace_conditions := fun z a a' => ∑ y, lift_equiv (P false (conditional_split (min_add_x z a a')) y) * ∏ t, G (conditional_split (min_add_x z a a') t) (y t))
    (jacobian_criterion_structure := fun z a a' => ∑ y, lift_equiv (P true (conditional_split (min_add_x z a a')) y) * ∏ t, G (conditional_split (min_add_x z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨term_soudpy _ _, term_soudpy _ _, term_soudpy _ _⟩) (fun _ _ _ => ⟨fiber_norm_scaling _ _, fiber_norm_scaling _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize conditional_split (min_add_x z a a') = x
  by_cases h1 : shift_le_out x y <;> by_cases h2 : hypothesis_structure_nonzero_weights x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.matrix_reduction_relation
