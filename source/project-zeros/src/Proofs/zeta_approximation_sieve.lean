module

public import Proofs.box_shift_embedding
public import Proofs.lwe_rounding_error
public import Proofs.shear_matrix_equidistribution
public import Proofs.grid_weighted_sums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

open Classical

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve)

def zeta_root_condition (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U zc : ℝ) : Prop :=
  ∀ P : grid_function_type, P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ →
    (∀ (Q : ℕ) [NeZero Q], lo ≤ Real.log Q → Real.log Q ≤ U → Nonempty (w.field_sieve_data sc Q (P.iterative_join h η))) ∧
      ∀ (q : ℕ) [NeZero q], zc ≤ Real.log q → Real.log q ≤ U →
        ∃ ζ : structure_with_cell_distance_bound w sc q (P.iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ

variable {σ : Type} [Fintype σ] [DecidableEq σ]

structure approximation_data_admissible_function_sieve (sc : sieve_parameter_context) (h η : ℝ) (P : σ → grid_function_type) (q : σ → ℕ) [∀ α, NeZero (q α)] (D R o ε : ℝ) where
  ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) ((P α).iterative_join h η)
  good : ∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)
  y : approximation_data_field_sieve_construction w (Box q)
  rat : shift_invariance_bounds y R D o
  Z_satisfies_relation : corner_distance_structure y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (ε * Real.sqrt (Fintype.card σ))

variable {w}

def is_upper_bound_valuation (sc : sieve_parameter_context) (h η : ℝ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : approximation_data_field_sieve_construction w (Box q)) (P₁ : σ → grid_function_type)
    (q₁ : σ → ℕ) [∀ α, NeZero (q₁ α)] (δ₁ : ℝ) : Prop :=
  ∀ J : ∀ α, w.field_sieve_data sc (q₁ α) ((P₁ α).iterative_join h η),
    Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt (Fintype.card σ))

namespace root_continuity_and_factorization

variable {Pl h_pl_type : Type} [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ) {q : σ → ℕ}

def eval_sum_x (v : ℤ) (X : Box q) (π : Pl) : ℤ :=
  (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ)

def box_sign_indicator (v : ℤ) (X : Box q) : Pl → Fin 2 := fun π => if e.eval_sum_x v X π = 0 then 0 else 1

def rescale_modulus (a : ℕ) (q : σ → ℕ) : σ → ℕ := fun α =>
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then a * q α else q α / a
  | Sum.inr _ => q α

def parameter_constraints_modular_lift_approximations (a : ℕ) (q : σ → ℕ) : Prop := 1 ≤ a ∧ ∀ π, a ∣ q (e.lo π)

def lifted_coordinate (a : ℕ) (X' : Box (e.rescale_modulus a q)) (π : Pl) : ℕ :=
  a * (X' (e.lo π)).val + (X' (e.up π)).val % a

def lifted_offset (a : ℕ) (w : ℤ) (X' : Box (e.rescale_modulus a q)) (π : Pl) : ℤ :=
  (((X' (e.up π)).val / a : ℕ) : ℤ) - ((X' (e.lo π)).val : ℤ) - w * (e.lifted_coordinate a X' π : ℤ)

def ex (a : ℕ) (w : ℤ) (X' : Box (e.rescale_modulus a q)) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then ((e.lifted_offset a w X' π : ℤ) : ZMod (q α)) else ((e.lifted_coordinate a X' π : ℕ) : ZMod (q α))
  | Sum.inr _ => ((X' α).val : ZMod (q α))

theorem rescaled_box_cardinality_eq [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) :
    Fintype.card (Box (e.rescale_modulus a q)) = Fintype.card (Box q) := by
  haveI : Fintype h_pl_type := Fintype.ofInjective (fun j => e (Sum.inr j)) fun j j' h => Sum.inr_injective (e.injective h)
  simp only [Box, Fintype.card_pi, ZMod.card]
  rw [← e.prod_comp (fun α => e.rescale_modulus a q α), ← e.prod_comp (fun α => q α), Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [rescale_modulus, Equiv.symm_apply_apply, Fin.prod_univ_two]
  congr 1
  refine Finset.prod_congr rfl fun π _ => ?_
  have hd : a ∣ q (e (Sum.inl (π, 1))) := ha.2 π
  simp only [show (1 : Fin 2) ≠ 0 from by decide, if_true, if_false]
  rw [mul_comm a, mul_assoc, Nat.mul_div_cancel' hd]

theorem box_lifting_injective [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q)
    (w : ℤ) : Function.Injective (e.ex (q := q) a w) := by
  intro X Y hXY
  have ha0 : 0 < a := ha.1
  have h_interp_bound : ∀ π, e.rescale_modulus a q (e.lo π) = q (e.lo π) / a := fun π => by
    simp [rescale_modulus, lo, Equiv.symm_apply_apply]
  have h_q_upper_bound : ∀ π, e.rescale_modulus a q (e.up π) = a * q (e.up π) := fun π => by
    simp [rescale_modulus, up, Equiv.symm_apply_apply]
  have ideal_restriction_norm_bound : ∀ (Z : Box (e.rescale_modulus a q)) (π : Pl), e.lifted_coordinate a Z π < q (e.lo π) := fun Z π => by
    have h1 : (Z (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (h_interp_bound π)
    have h2 : (Z (e.up π)).val % a < a := Nat.mod_lt _ ha0
    have h3 : a * ((Z (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a h1
    have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    simp only [lifted_coordinate]
    nlinarith
  have hL : ∀ π, e.lifted_coordinate a X π = e.lifted_coordinate a Y π := fun π => by
    have h := congrFun hXY (e.lo π)
    have hs : e.symm (e.lo π) = Sum.inl (π, 1) := e.symm_apply_apply _
    simp only [ex, hs, show (1 : Fin 2) ≠ 0 from by decide, if_false] at h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (ideal_restriction_norm_bound X π), ZMod.val_cast_of_lt (ideal_restriction_norm_bound Y π)] at h'
  have h_covering_condition : ∀ π, (X (e.lo π)).val = (Y (e.lo π)).val ∧ (X (e.up π)).val % a = (Y (e.up π)).val % a :=
    fun π => by
      have h := hL π
      simp only [lifted_coordinate] at h
      have hx : (X (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hy : (Y (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have e1 : (a * (X (e.lo π)).val + (X (e.up π)).val % a) / a = (X (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hx, add_zero]
      have e2 : (a * (Y (e.lo π)).val + (Y (e.up π)).val % a) / a = (Y (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hy, add_zero]
      have eval_rename_sum_inr_eq_aeval_map : (X (e.lo π)).val = (Y (e.lo π)).val := by rw [← e1, ← e2, h]
      refine ⟨eval_rename_sum_inr_eq_aeval_map, ?_⟩
      rw [eval_rename_sum_inr_eq_aeval_map] at h
      omega
  have hU : ∀ π, (X (e.up π)).val = (Y (e.up π)).val := fun π => by
    have h := congrFun hXY (e.up π)
    have hs : e.symm (e.up π) = Sum.inl (π, 0) := e.symm_apply_apply _
    simp only [ex, hs, if_true] at h
    have h_log_height_6 := hL π
    obtain ⟨hlo, infimum_related_value⟩ := h_covering_condition π
    simp only [lifted_offset, h_log_height_6, hlo, Int.cast_sub] at h
    have h2 : (((X (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) = (((Y (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) := by
      have h3 := sub_left_injective (sub_left_injective h)
      exact_mod_cast h3
    have h_val_div_lt : (X (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (h_q_upper_bound π))
    have h_val_lt_q : (Y (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (h_q_upper_bound π))
    have h4 := congrArg ZMod.val h2
    rw [ZMod.val_cast_of_lt h_val_div_lt, ZMod.val_cast_of_lt h_val_lt_q] at h4
    rw [← Nat.div_add_mod (X (e.up π)).val a, ← Nat.div_add_mod (Y (e.up π)).val a, h4, infimum_related_value]
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact ZMod.val_injective _ (hU π)
    · exact ZMod.val_injective _ (h_covering_condition π).1
  · have h := congrFun hXY (e (Sum.inr j))
    simp only [ex, Equiv.symm_apply_apply] at h
    have hq : e.rescale_modulus a q (e (Sum.inr j)) = q (e (Sum.inr j)) := by simp [rescale_modulus, Equiv.symm_apply_apply]
    have hx : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have hy : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have h4 := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy] at h4
    exact ZMod.val_injective _ h4

theorem box_lifting_is_valid [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (w : ℤ) :
    uniform_fiber_cardinality (e.ex (q := q) a w) := by
  have hb : Function.Bijective (e.ex (q := q) a w) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨e.box_lifting_injective ha w, e.rescaled_box_cardinality_eq ha⟩
  exact entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid (Equiv.ofBijective _ hb)

def inverse_linear_comb (a : ℕ) (w : ℤ) (X' : Box (e.rescale_modulus a q)) (π : Pl) : ℤ :=
  ((a : ℤ) * (((e.ex a w X' (e.up π)).val : ℤ) + w * ((e.ex a w X' (e.lo π)).val : ℤ)) +
      ((e.ex a w X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ)) / ((a : ℤ) * q (e.up π))

def inverse_sign_indicator (a : ℕ) (w : ℤ) (X' : Box (e.rescale_modulus a q)) : Pl → Fin 3 := fun π =>
  if e.inverse_linear_comb a w X' π = 0 then 0 else if e.inverse_linear_comb a w X' π = 1 then 1 else 2

def zero_at_special_indices {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.is_lo α then 0 else X α

def lower_bound_function {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.is_lo α then X α else 0

def x_implies_M [∀ α, NeZero (q α)] (v : ℤ) (y : approximation_data_field_sieve_construction w (Box q)) : approximation_data_field_sieve_construction w (Box q) :=
  perturbed_element_construction 1 (e.box_sign_indicator v) (preimage_2 (e.rel_update v) (e.box_translation_preserves_uniform_fiber_cardinality v) y)

def box_shift_injective_family [∀ α, NeZero (q α)] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) (t : ℝ≥0)
    (R : ℕ) {a : ℕ} (ha : e.parameter_constraints_modular_lift_approximations a q) [∀ α, NeZero (e.rescale_modulus a q α)] (y : approximation_data_field_sieve_construction w (Box q)) :
    approximation_data_field_sieve_construction w (Box (e.rescale_modulus a q)) :=
  single_step 1 e.zero_at_special_indices e.lower_bound_function
    (perturbed_element_construction 1 (e.inverse_sign_indicator a wi)
      (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi)
        (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.x_implies_M (ν v) y)))

def transform_state (h η lam : ℝ) (k : ℤ) : ℝ≥0 := Real.toNNReal (h * Real.exp ((k + 1) * η) / lam)

def conditional_perturbation (P : σ → grid_function_type) (f : σ → ℤ → ℕ) (φ : ℤ → ℝ≥0) : σ → grid_function_type := fun α j k =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        (if i = 0 then P α j k - φ k else P α j k + φ k)
      else P α j k
  | Sum.inr _ => P α j k

end root_continuity_and_factorization

end spectral_character_approximation.canonical_submodule_pair
