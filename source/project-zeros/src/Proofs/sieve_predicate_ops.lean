module

public import Proofs.zeta_approximation_sieve
import Proofs.fiber_cardinality_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

open Classical

def o₁ (sc : sieve_parameter_context) : ℝ := zmod_equidistribution_main.sieve_decay_power sc 5

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def approx_bound_fn (h η : ℝ) (P : σ → grid_function_type) : σ → ℕ → ℝ → ℝ≥0 := fun α => (P α).iterative_join h η

def subtract_threshold_admissible_function_sieve (θ : ℝ≥0) (P : σ → grid_function_type) : σ → grid_function_type := fun α j k => P α j k - θ

def cap_threshold (θ : ℝ≥0) (P : σ → grid_function_type) : σ → grid_function_type := fun α j k => min (P α j k) θ

def scale_predicate (c : ℝ≥0) (P : σ → grid_function_type) : σ → grid_function_type := fun α j k => c * P α j k

def is_zero_predicate (P : σ → grid_function_type) (α : σ) : Prop := ∀ j k, P α j k = 0

def conditional_modulus (P : σ → grid_function_type) (q q₂ : σ → ℕ) : σ → ℕ := fun α => if is_zero_predicate P α then q₂ α else q α

def conditional_projection (P : σ → grid_function_type) {q q₂ : σ → ℕ} (V : Box (conditional_modulus P q q₂) × Box q) : Box q := fun α =>
  if is_zero_predicate P α then V.2 α else ((V.1 α).val : ZMod (q α))

namespace support_and_threshold_properties

theorem injective_equiv_comp {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (e : A ≃ B) {f : B → C}
    (hf : uniform_fiber_cardinality f) : uniform_fiber_cardinality fun a => f (e a) := by
  intro c
  rw [Nat.card_congr (e.subtypeEquiv (p := fun a => f (e a) = c) (q := fun b => f b = c) fun _ => Iff.rfl),
    Fintype.card_congr e]
  exact hf c

theorem injective_bijective_comp {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} {h : B → C}
    (hh : Function.Bijective h) (hf : uniform_fiber_cardinality f) : uniform_fiber_cardinality fun a => h (f a) := by
  intro c
  obtain ⟨b, rfl⟩ := hh.2 c
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun a => hh.1.eq_iff), ← Fintype.card_of_bijective hh]
  exact hf b

def conditional_zmod_map (P : σ → grid_function_type) (q q₂ : σ → ℕ) (α : σ) : ZMod (conditional_modulus P q q₂ α) × ZMod (q α) → ZMod (q α) :=
  fun index_map_fin2_to_fin7 => if is_zero_predicate P α then index_map_fin2_to_fin7.2 else ((index_map_fin2_to_fin7.1.val : ℕ) : ZMod (q α))

theorem pointwise_box_is_valid (P : σ → grid_function_type) (q q₂ : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (conditional_modulus P q q₂ α)] (α : σ) : uniform_fiber_cardinality (conditional_zmod_map P q q₂ α) := by
  by_cases h : is_zero_predicate P α
  · have e : conditional_zmod_map P q q₂ α = Prod.snd := by
      funext index_map_fin2_to_fin7
      simp only [conditional_zmod_map, if_pos h]
    rw [e]
    exact matrix_word_data.prod_snd_is_valid
  · have hq : conditional_modulus P q q₂ α = q α := if_neg h
    have e : conditional_zmod_map P q q₂ α = fun index_map_fin2_to_fin7 => ((index_map_fin2_to_fin7.1.val : ℕ) : ZMod (q α)) := by
      funext index_map_fin2_to_fin7
      simp only [conditional_zmod_map, if_neg h]
    have hb : Function.Bijective fun a : ZMod (conditional_modulus P q q₂ α) => ((a.val : ℕ) : ZMod (q α)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => ?_, by simp only [ZMod.card, hq]⟩
      apply ZMod.val_injective
      have := congrArg ZMod.val hab
      simp only at this
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt a).trans_eq hq),
        Nat.mod_eq_of_lt ((ZMod.val_lt b).trans_eq hq)] at this
    rw [e]
    exact injective_bijective_comp (f := Prod.fst) hb matrix_word_data.prod_fst_is_valid

end support_and_threshold_properties

theorem box_construction_is_valid (P : σ → grid_function_type) {q q₂ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₂ α)]
    [∀ α, NeZero (conditional_modulus P q q₂ α)] : uniform_fiber_cardinality (conditional_projection (q := q) (q₂ := q₂) P) :=
  support_and_threshold_properties.injective_equiv_comp
    (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (conditional_modulus P q q₂ α)) fun α => ZMod (q α)).symm
    (pi_map_surjective (f := fun α => support_and_threshold_properties.conditional_zmod_map P q q₂ α) fun α => support_and_threshold_properties.pointwise_box_is_valid P q q₂ α)

def map_box_crt {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (P : σ → grid_function_type) {q : σ → ℕ} (q₂ : σ → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (conditional_modulus P q q₂ α)] (y : approximation_data_field_sieve_construction w (Box q)) :
    approximation_data_field_sieve_construction w (Box (conditional_modulus P q q₂)) :=
  push (preimage_2 (conditional_projection P) (box_construction_is_valid P) y)

def box_sum_decompose {σ' σ'' : Type} (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ}
    (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b)))) : Box q :=
  fun α =>
    match d.symm α with
    | Sum.inl a => ((V.1 a).val : ZMod (q α))
    | Sum.inr b => ((V.2 b).val : ZMod (q α))

theorem box_sum_decompose_is_valid {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] : uniform_fiber_cardinality (box_sum_decompose d (q := q)) := by
  have hi : Function.Injective (box_sum_decompose d (q := q)) := by
    intro V V' h
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · have := congrFun h (d (Sum.inl a))
      simp only [box_sum_decompose, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
    · have := congrFun h (d (Sum.inr b))
      simp only [box_sum_decompose, Equiv.symm_apply_apply, ZMod.natCast_zmod_val] at this
      exact this
  have hs : Function.Surjective (box_sum_decompose d (q := q)) := by
    intro Z
    refine ⟨(fun a => Z (d (Sum.inl a)), fun b => Z (d (Sum.inr b))), funext fun α => ?_⟩
    obtain ⟨s, rfl⟩ := d.surjective α
    cases s with
    | inl a => simp only [box_sum_decompose, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
    | inr b => simp only [box_sum_decompose, Equiv.symm_apply_apply, ZMod.natCast_zmod_val]
  exact matrix_word_data.equiv_is_valid (Equiv.ofBijective _ ⟨hi, hs⟩)

def map_box_to_summand {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ'']
    (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : approximation_data_field_sieve_construction w (Box q)) :
    approximation_data_field_sieve_construction w (Box fun a : σ' => q (d (Sum.inl a))) :=
  push (preimage_2 (box_sum_decompose d) (box_sum_decompose_is_valid d) y)

def box_finite_product_slice (N : ℕ) {q : σ → ℕ} (X : Box fun p : Fin N × σ => q p.2) : Fin N → Box q :=
  fun i α => X (i, α)

theorem box_finite_product_slice_is_valid (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] : uniform_fiber_cardinality (box_finite_product_slice N (q := q)) := by
  have hi : Function.Injective (box_finite_product_slice N (q := q)) := fun X X' h => funext fun p => congrFun (congrFun h p.1) p.2
  have hs : Function.Surjective (box_finite_product_slice N (q := q)) := fun Y => ⟨fun p => Y p.1 p.2, rfl⟩
  exact matrix_word_data.equiv_is_valid (Equiv.ofBijective _ ⟨hi, hs⟩)

def lift_box_to_sum {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (N : ℕ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : approximation_data_field_sieve_construction w (Box q)) :
    approximation_data_field_sieve_construction w (Box fun p : Fin N × σ => q p.2) :=
  preimage_2 (box_finite_product_slice N) (box_finite_product_slice_is_valid N) (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => y)

end spectral_character_approximation.canonical_submodule_pair
