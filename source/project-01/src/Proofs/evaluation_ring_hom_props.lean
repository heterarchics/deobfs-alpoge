import Proofs.conjugate_norm_height
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Height
namespace ideal_saturation_main_theorems.D.lie_adjoint_and_bilinear_forms

section set_indicator_representation
variable {E K F ι : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Field F] {B : Subalgebra ℚ K} {ev : K → F}

theorem ring_hom_extension_evaluation_ring_homomorphism_properties (h1 : ev 1 = 1) (ha : ∀ a ∈ B, ∀ b ∈ B, ev (a + b) = ev a + ev b) (hm : ∀ a ∈ B, ∀ b ∈ B, ev (a * b) = ev a * ev b) :
    ∃ φ : B →+* F, ∀ u : B, ev u = φ u := by
  have h0 : ev 0 = 0 := by
    have := ha 0 B.zero_mem 0 B.zero_mem
    rw [add_zero] at this
    exact left_eq_add.1 this
  exact ⟨{ toFun := fun u => ev u, map_one' := h1, map_zero' := h0, map_mul' := fun a b => hm a a.2 b b.2,
           map_add' := fun a b => ha a a.2 b b.2 }, fun _ => rfl⟩

variable (h : ∃ φ : B →+* F, ∀ u : B, ev u = φ u)
include h

theorem ev_preserves_one : ev 1 = 1 := by
  obtain ⟨φ, h⟩ := h
  exact (h 1).trans φ.map_one
theorem ev_preserves_zero : ev 0 = 0 := by
  obtain ⟨φ, h⟩ := h
  exact (h 0).trans φ.map_zero
theorem ev_add_tree_pullback_submodule {a b : K} (p : a ∈ B) (q : b ∈ B) : ev (a + b) = ev a + ev b := by
  obtain ⟨φ, h⟩ := h
  rw [h ⟨a, p⟩, h ⟨b, q⟩, ← map_add]
  exact h (⟨a, p⟩ + ⟨b, q⟩)
theorem ev_multiplicative {a b : K} (p : a ∈ B) (q : b ∈ B) : ev (a * b) = ev a * ev b := by
  obtain ⟨φ, h⟩ := h
  rw [h ⟨a, p⟩, h ⟨b, q⟩, ← map_mul]
  exact h (⟨a, p⟩ * ⟨b, q⟩)
theorem ev_negation {a : K} (p : a ∈ B) : ev (-a) = -ev a := by
  obtain ⟨φ, h⟩ := h
  rw [h ⟨a, p⟩, ← map_neg]
  exact h (-⟨a, p⟩)
theorem ev_inv {a : K} (p : a ∈ B) (q : a⁻¹ ∈ B) : ev a⁻¹ = (ev a)⁻¹ := by
  by_cases z : a = 0
  · rw [z, inv_zero, ev_preserves_zero h, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← ev_multiplicative h p q, mul_inv_cancel₀ z, ev_preserves_one h])
theorem ev_nonzero {a : K} (p : a ∈ B) (q : a⁻¹ ∈ B) (z : a ≠ 0) : ev a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← ev_multiplicative h p q, mul_inv_cancel₀ z, ev_preserves_one h])
theorem ev_rational_map [CharZero F] (c : ℚ) : ev (algebraMap ℚ K c) = algebraMap ℚ F c := by
  obtain ⟨φ, h⟩ := h
  exact (h (algebraMap ℚ B c)).trans (RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℚ B)) (algebraMap ℚ F)) c)
theorem ev_multivariate_polynomial [CharZero F] {y : ι → K} (m : ∀ i, y i ∈ B) (P : MvPolynomial ι ℚ) :
    aeval y P ∈ B ∧ ev (aeval y P) = aeval (ev ∘ y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact ⟨B.algebraMap_mem c, ev_rational_map h c⟩
  | add p q hp hq => rw [map_add, map_add, ev_add_tree_pullback_submodule h hp.1 hq.1, hp.2, hq.2]; exact ⟨B.add_mem hp.1 hq.1, rfl⟩
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, ev_multiplicative h hp.1 (m i), hp.2]; exact ⟨B.mul_mem hp.1 (m i), rfl⟩

theorem comp {A : Subalgebra ℚ E} {e : E → K} (k : ∃ φ : A →+* K, ∀ u : A, e u = φ u) : ∃ A' : Subalgebra ℚ E,
    (∀ g, g ∈ A' ↔ g ∈ A ∧ e g ∈ B) ∧ ∃ φ : A' →+* F, ∀ u : A', (ev ∘ e) u = φ u := by
  refine ⟨{ carrier := {g | g ∈ A ∧ e g ∈ B}
            mul_mem' := fun p q => ⟨A.mul_mem p.1 q.1, by rw [ev_multiplicative k p.1 q.1]; exact B.mul_mem p.2 q.2⟩
            add_mem' := fun p q => ⟨A.add_mem p.1 q.1, by rw [ev_add_tree_pullback_submodule k p.1 q.1]; exact B.add_mem p.2 q.2⟩
            algebraMap_mem' := fun c => ⟨A.algebraMap_mem c, by rw [ev_rational_map k]; exact B.algebraMap_mem c⟩ }, fun _ => Iff.rfl,
    ring_hom_extension_evaluation_ring_homomorphism_properties ?_ (fun a p b q => ?_) fun a p b q => ?_⟩
  · rw [Function.comp_apply, ev_preserves_one k, ev_preserves_one h]
  · rw [Function.comp_apply, ev_add_tree_pullback_submodule k p.1 q.1, ev_add_tree_pullback_submodule h p.2 q.2]; rfl
  · rw [Function.comp_apply, ev_multiplicative k p.1 q.1, ev_multiplicative h p.2 q.2]; rfl

theorem ring [NumberField F] (d : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0) (w : FinitePlace F) : ∃ O : ValuationSubring K,
    (∀ a, a ∈ O ↔ a ∈ B ∧ w (ev a) ≤ 1) ∧ ∀ a, O.valuation a = 1 → w (ev a) = 1 := by
  let O : ValuationSubring K :=
    { carrier := {a | a ∈ B ∧ w (ev a) ≤ 1}
      mul_mem' := fun p q => ⟨B.mul_mem p.1 q.1, by
        rw [ev_multiplicative h p.1 q.1, map_mul]; exact mul_le_one₀ p.2 (apply_nonneg _ _) q.2⟩
      one_mem' := ⟨B.one_mem, by rw [ev_preserves_one h, map_one]⟩
      add_mem' := fun p q => ⟨B.add_mem p.1 q.1, by rw [ev_add_tree_pullback_submodule h p.1 q.1]; exact (w.add_le _ _).trans (max_le p.2 q.2)⟩
      zero_mem' := ⟨B.zero_mem, by rw [ev_preserves_zero h, map_zero]; exact zero_le_one⟩
      neg_mem' := fun p => ⟨B.neg_mem p.1, by rw [ev_negation h p.1, map_neg_eq_map]; exact p.2⟩
      mem_or_inv_mem' := fun a => by
        rcases d a with p | p
        · rcases d a⁻¹ with q | q
          · exact (le_total (w (ev a)) 1).imp (fun l => ⟨p, l⟩) fun l => ⟨q, by
              rw [ev_inv h p q, map_inv₀]; exact inv_le_one_of_one_le₀ l⟩
          · rw [inv_inv] at q
            exact .inl ⟨p, by rw [q.2, map_zero]; exact zero_le_one⟩
        · exact .inr ⟨p.1, by rw [p.2, map_zero]; exact zero_le_one⟩ }
  refine ⟨O, fun _ => Iff.rfl, fun a e => ?_⟩
  have z : a ≠ 0 := by rintro rfl; simp at e
  have p : a ∈ O := (O.valuation_le_one_iff a).1 e.le
  have q : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])
  have existence_of_t_and_pi : w (ev a⁻¹) ≤ 1 := q.2
  rw [ev_inv h p.1 q.1, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 (ev_nonzero h p.1 q.1 z))] at existence_of_t_and_pi
  exact le_antisymm p.2 existence_of_t_and_pi

end set_indicator_representation

variable {F α : Type} [Field F] [NumberField F]

theorem norm_embedding_le_one (w : FinitePlace F) {a : F} (h : IsIntegral ℤ a) : w a ≤ 1 := by
  have := FinitePlace.norm_le_one F w.maximalIdeal ⟨a, h⟩
  rwa [w.norm_embedding_eq] at this

theorem absval_nat_le_self (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := norm_embedding_le_one w (by
  rw [← map_natCast (algebraMap ℤ F)]; exact isIntegral_algebraMap)

theorem den (S : Finset α) (f : α → F) : ∃ M : ℕ, 0 < M ∧ Real.log M ≤ ∑ t ∈ S, logHeight₁ (f t) ∧
    ∀ w : FinitePlace F, w (M : F) = 1 → ∀ t ∈ S, w (f t) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp, fun _ _ _ m => absurd m (Finset.notMem_empty _)⟩
  | insert a S n ih =>
    obtain ⟨M, M0, l, hM⟩ := ih
    obtain ⟨b, index_three, lb, i⟩ := (derivation_frame_existence.height_bound_properties_theorem F (f a)).1.1
    have h_eq2 : (0 : ℝ) < b := Nat.cast_pos.2 index_three
    refine ⟨b * M, Nat.mul_pos index_three M0, ?_, fun w e t m => ?_⟩
    · rw [Finset.sum_insert n, Nat.cast_mul, Real.log_mul h_eq2.ne' (Nat.cast_pos.2 M0).ne']
      exact add_le_add ((Real.log_le_iff_le_exp h_eq2).2 lb) l
    · rw [Nat.cast_mul, map_mul] at e
      have p := absval_nat_le_self w b
      have q := absval_nat_le_self w M
      rcases Finset.mem_insert.1 m with rfl | m
      · have := norm_embedding_le_one w i
        rwa [map_mul, p.antisymm (e.ge.trans (mul_le_of_le_one_right (apply_nonneg _ _) q)), one_mul] at this
      · exact hM w (q.antisymm (e.ge.trans (mul_le_of_le_one_left (apply_nonneg _ _) p))) t m

theorem field_sum_sq_bound : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem real_inequality_cds {c d r D S : ℝ} (c0 : 0 ≤ c) (poly_f : 0 ≤ r) (height_data_distance : d ≤ r) (norm_quotient_bound : 0 ≤ D) (S0 : 0 ≤ S) :
    c * (d + S) ≤ c * (r + 1) * (1 + D + S) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg poly_f norm_quotient_bound, mul_nonneg poly_f S0]) c0

theorem real_inequality_cLDS {c L a D S : ℝ} (h_zero_smul : 0 ≤ L) (norm_quotient_bound : 0 ≤ D) (S0 : 0 ≤ S) (l : L ≤ a * (1 + D + S)) :
    c * (1 + L + D) ≤ |c| * (1 + a) * (1 + D + S) := by
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith) (by linarith) (abs_nonneg c)

theorem real_inequality_cdrbDSU {c d r b D S U : ℝ} (c0 : 0 ≤ c) (poly_f : 0 ≤ r) (height_data_distance : d ≤ r) (norm_quotient_bound : 0 ≤ D) (S0 : 0 ≤ S) (l : U ≤ b * (1 + D + S)) :
    c * (d + U) ≤ c * (r + b) * (1 + D + S) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg poly_f norm_quotient_bound, mul_nonneg poly_f S0]) c0

end ideal_saturation_main_theorems.D.lie_adjoint_and_bilinear_forms
