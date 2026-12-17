module

public import Proofs.weighted_valuation_bound
public import Proofs.weighted_entropy_extension

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weighted_sum_splitting
open main_implication_framework

theorem sum_restrict_to_predicate {ι M : Type} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j :=
  (sum_filter_of_ne fun j _ => h j).symm.trans (sum_subtype _ (fun j => by simp) f)

structure mirror_pair_structure (P Z Ω : Type) [Fintype Ω] where
  O : growth_class_entropy_decomposition_determinant_3
  F : valuation_class_entropy_decomposition_determinant_3 P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.cell_lifting_data O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace mirror_pair_structure
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : mirror_pair_structure P Z Ω) {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (approx_of_leq_R B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else
  Real.exp (step_mean D.F D.w D.σ (approx_of_leq_R T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem denominator_positive_valuation_approximation_2 : 0 < D.G :=
  add_pos_of_nonneg_of_pos (D.F.g_is_nonneg _) one_pos

omit [Fintype Z] [DecidableEq Z] in
theorem phi_positive (B : (∀ p, X p) → ℚ) : 0 < D.φ B :=
  Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem phi_multiplicative_valuation_approximation_2 {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (proj_second_component B B') = D.φ B * D.φ B' := by
  simp only [φ, D.F.mul _ _ _ h h', add_div, Real.exp_add]

theorem transfer_u_zero : D.u (0 : (∀ v, Y v) → ℚ) = 0 :=
  if_pos rfl

theorem u_nonzero_formula {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) :
    D.u T = Real.exp (step_mean D.F D.w D.σ (approx_of_leq_R T id) / D.G) :=
  if_neg h

theorem u_nonneg_valuation_approximation_2_3 (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u; split_ifs <;> positivity

theorem u_monotone_valuation_approximation_2_3 {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : approximation_data_structure_inner_product_convergence S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.transfer_u_zero.trans_le (D.u_nonneg_valuation_approximation_2_3 T)
  rw [D.u_nonzero_formula hS, D.u_nonzero_formula (h.equiv_nonzero_T hS), Real.exp_le_exp, div_le_div_iff_of_pos_right D.denominator_positive_valuation_approximation_2]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((D.F.preimage_2 _).lift_zmod_equidistribution_approximation h id) (D.nonneg ω)

theorem u_multiplicative (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (proj_second_component S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [show proj_second_component (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, transfer_u_zero]
  rcases eq_or_ne T 0 with rfl | hT
  · simp [show proj_second_component S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, transfer_u_zero]
  rw [D.u_nonzero_formula (mul_ne_zero_2 hS hT), D.u_nonzero_formula hS, D.u_nonzero_formula hT, additive_weighted_entropy_extension _ _ hS hT, add_div,
    Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem integral_identity_equals_valuation (x : valuation_data_entropy_decomposition_determinant_3 P) : step_mean D.F D.w D.σ (approx_of_leq_R x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  show ∑ ω, D.w ω * D.F.val x = _
  rw [← sum_mul, D.total, one_mul]

theorem u_push_eq_phi_valuation_approximation_2_3 {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.u_nonzero_formula (push_nonzero_2 h _)]
  exact congrArg (fun a => Real.exp (a / D.G))
    ((push_invariance_of D.F D.σ (approx_of_leq_R B Sum.inl)).trans (D.integral_identity_equals_valuation (approx_of_leq_R B id)))

def has_integral_bound (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧
    (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem has_integral_bound.self (h : Integral T) : D.has_integral_bound T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem has_integral_bound.mono (h : D.has_integral_bound T r) (hr : r ≤ r') : D.has_integral_bound T r' := by
  obtain ⟨ι, _, S, e, hi, hs⟩ := h
  exact ⟨ι, _, S, e, hi, hs.trans hr⟩

theorem has_integral_bound.s_nonneg (h : D.has_integral_bound T r) : 0 ≤ r := by
  obtain ⟨_, _, _, -, -, hs⟩ := h
  exact (sum_nonneg fun _ _ => D.u_nonneg_valuation_approximation_2_3 _).trans hs

theorem has_integral_bound.filtration_element_integral (h : D.has_integral_bound T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hi, -⟩ := h
  choose n hn using hi
  exact fun x => ⟨∑ j, n j x, by simp [hn]⟩

theorem has_integral_bound.add (h : D.has_integral_bound T r) (h' : D.has_integral_bound T' r') : D.has_integral_bound (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨ι', _, S', rfl, hi', hs'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp [Fintype.sum_sum_type], Sum.rec hi hi',
    by simpa [Fintype.sum_sum_type] using add_le_add hs hs'⟩

theorem has_integral_bound.has_integral_bound_dom (h : D.has_integral_bound T r) (hW : integer_factorizable W T) : D.has_integral_bound W r := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨A, hA⟩ := hW
  refine ⟨ι, inferInstance, fun j => factor_sum_product (fun v a b => (A v a b : ℚ)) (S j), ?_,
    fun j => integer_factorizable.filtration_element_integral ⟨A, fun _ => rfl⟩ (hi j),
    (sum_le_sum fun j _ => D.u_monotone_valuation_approximation_2_3 ⟨_, fun _ => rfl⟩).trans hs⟩
  funext x
  rw [hA x, contraction_finset_sum]

protected theorem has_integral_bound.proj_second_component (h : D.has_integral_bound T r) (hW : Integral W) :
    D.has_integral_bound (proj_second_component T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  refine ⟨ι, inferInstance, fun j => proj_second_component (S j) W, funext fun z => ?_, fun j => (hi j).proj_second_component hW, ?_⟩
  · simp [proj_second_component, sum_mul]
  · simpa [u_multiplicative, ← sum_mul] using mul_le_mul_of_nonneg_right hs (D.u_nonneg_valuation_approximation_2_3 W)

variable [Nonempty P]

theorem has_integral_bound.le {B : (∀ p, X p) → ℚ} (h : D.has_integral_bound T r) (hB : B ≠ 0)
    (hle : sign_type_approximation_property D.O (push Sum.inl B) T) : D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  rw [sum_restrict_to_predicate _ fun j (hj : S j ≠ 0) => hj] at hle
  rw [sum_restrict_to_predicate (fun j => S j ≠ 0) (f := fun j => D.u (S j))
    fun j hj h0 => hj (h0 ▸ D.transfer_u_zero)] at hs
  refine (exp_valuation_inequality (σ := D.σ) D.mod D.nonneg D.total hB
    (fun j : {j // S j ≠ 0} => ⟨hi j, j.2⟩) hle
    (lt_add_one _).le D.denominator_positive_valuation_approximation_2).trans (Eq.trans_le ?_ hs)
  exact sum_congr rfl fun j _ => (D.u_nonzero_formula j.2).symm

theorem has_integral_bound.exists_sum_bound {S S' : (∀ v, Y'' v) → ℚ} (h : D.has_integral_bound T r) (h' : D.has_integral_bound W r')
    (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : sign_type_approximation_property D.O S T) (hS' : sign_type_approximation_property D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, sign_type_approximation_property D.O (S + S') U ∧ D.has_integral_bound U (r + r') := by
  classical
  obtain ⟨t₀, -⟩ := Function.ne_iff.1 hT
  obtain ⟨w₀, -⟩ := Function.ne_iff.1 hW
  obtain ⟨T₁, hT₁, h_sum_cube_bound⟩ : ∃ T₁ : (∀ v, Y v × Y' v) → ℚ, integer_factorizable T₁ T ∧ approximation_data_structure_inner_product_convergence T T₁ :=
    ⟨_, integer_factorizable.sub_2 (fun v z => if z.2 = w₀ v then 1 else 0) (fun _ => Prod.fst) fun _ => rfl,
      (integer_factorizable.sub' (fun v y => (y, w₀ v)) fun y => by simp).lift_zmod_equidistribution_approximation⟩
  obtain ⟨W₁, hW₁, action_on_decomposition⟩ : ∃ W₁ : (∀ v, Y v × Y' v) → ℚ, integer_factorizable W₁ W ∧ approximation_data_structure_inner_product_convergence W W₁ :=
    ⟨_, integer_factorizable.sub_2 (fun v z => if z.1 = t₀ v then 1 else 0) (fun _ => Prod.snd) fun _ => rfl,
      (integer_factorizable.sub' (fun v y => (t₀ v, y)) fun y => by simp).lift_zmod_equidistribution_approximation⟩
  have t_injective := hT₁.filtration_element_integral h.filtration_element_integral
  have ring_homomorphism_composition_special_vectors_and_weights := hW₁.filtration_element_integral h'.filtration_element_integral
  obtain ⟨R, hR, h_witness_20⟩ := exists_decomposition_entropy_decomposition_determinant fun b => cond b T₁ W₁
  refine ⟨singletons_iInf fun b => cond b T₁ W₁, ?_, ?_⟩
  · simpa using sign_type_approximation_property.div_rel_sum (S := fun b => cond b S S') (T := fun b => cond b T₁ W₁)
      (Bool.forall_bool.2 ⟨⟨ring_homomorphism_composition_special_vectors_and_weights, action_on_decomposition.equiv_nonzero_T hW⟩, t_injective, h_sum_cube_bound.equiv_nonzero_T hT⟩)
      (Bool.forall_bool.2 ⟨hS'.relation_via_integral_equivalence_reverse ring_homomorphism_composition_special_vectors_and_weights action_on_decomposition, hS.relation_via_integral_equivalence_reverse t_injective h_sum_cube_bound⟩)
  · rw [hR, Fintype.sum_bool]
    exact (h.has_integral_bound_dom ((h_witness_20 true).trans hT₁)).add (h'.has_integral_bound_dom ((h_witness_20 false).trans hW₁))

end mirror_pair_structure

end entropy_decomposition_determinant.weighted_sum_splitting
