module
public import Proofs.divided_power_coefficient

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open valuation_height_bounds_4.heights_valuations_kahler Finset

namespace kernel_map_identity_prop

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P)

theorem pd_of_algebraMap_is_zero (l : ι) (j : 𝓑.witt_polynomial_data_index_type) (f : K) :
    Y.pd (.inr l) (algebraMap P.L Y.E (P.x (.inl j) f)) = 0 := by
  rw [Y.pd_commutes_algebra_map, P.pd_diagonal]
  simp

theorem pd_of_kernel_is_zero (l : ι) (j : 𝓑.witt_polynomial_data_index_type) : Y.pd (.inr l) (Y.kernel (.inl j)) = 0 := by
  have hnum : Y.pd (.inr l) (∑ l', P.x (.inl j) (𝓑.dual l') • Y.y (𝓑.ω l')) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [Algebra.smul_def, Derivation.leibniz, Y.pd_vanishes, pd_of_algebraMap_is_zero, smul_zero, smul_zero, add_zero]
  have hden : Y.pd (.inr l) (Y.uniformizer_x (.inl j)) = 0 := by
    rw [ramification_data_heights_valuations_kahler.uniformizer_x, map_sub, Y.pd_vanishes, pd_of_algebraMap_is_zero, sub_zero]
  rw [ramification_data_heights_valuations_kahler.kernel, Derivation.leibniz_div, hnum, hden, smul_zero, smul_zero, sub_zero, smul_zero]

theorem pd_levitz_rule (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (c : P.L) (f : Y.E) :
    Y.pd p (c • f) = c • Y.pd p f + P.pd p c • f := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.pd_commutes_algebra_map]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

theorem iterated_pd_kernel_levitz (l : ι) (j : 𝓑.witt_polynomial_data_index_type) (n : ℕ) (c : P.L) :
    (Y.pd (.inr l))^[n] (c • Y.kernel (.inl j)) = (P.pd (.inr l))^[n] c • Y.kernel (.inl j) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pd_levitz_rule, pd_of_kernel_is_zero, smul_zero, zero_add, ih]

theorem iterate_add_monoid_hom_finset_sum {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) {α : Type} (s : Finset α) (f : α → A) :
    (⇑g)^[n] (∑ a ∈ s, f a) = ∑ a ∈ s, (⇑g)^[n] (f a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sum, ih]

theorem iterate_add_monoid_hom_sub {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) (a b : A) :
    (⇑g)^[n] (a - b) = (⇑g)^[n] a - (⇑g)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

theorem formula_partial_derivative_ramification (l : ι) (n : ℕ) : Y.derivative_element l n = ((n.factorial : ℚ)⁻¹) •
    ((Y.pd (.inr l))^[n] (Y.kernel (.inr l)) -
      ∑ j, (P.pd (.inr l))^[n] (transition_coefficient_heights_valuations_kahler P l j) • Y.kernel (.inl j)) := by
  have h := iterate_add_monoid_hom_sub (Y.pd (.inr l)) n (Y.kernel (.inr l))
    (∑ j, transition_coefficient_heights_valuations_kahler P l j • Y.kernel (.inl j))
  have hs := iterate_add_monoid_hom_finset_sum (Y.pd (.inr l)) n Finset.univ
    (fun j => transition_coefficient_heights_valuations_kahler P l j • Y.kernel (.inl j))
  rw [ramification_data_heights_valuations_kahler.derivative_element, h, hs]
  simp only [iterated_pd_kernel_levitz]

variable {Y} {e : ℕ} (Φ : matrix_filtration_data Y e)

theorem eq_mat_on_O {f : Y.E} (hf : f ∈ Φ.O) : Φ.matrix_of_element f = Φ.mat ⟨f, hf⟩ := by
  simp [matrix_filtration_data.matrix_of_element, hf]

theorem D_iterate_mem (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) : (Y.pd p)^[n] f ∈ Φ.O := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (Φ.upper_range_set_is_closed p f hf)

theorem commutes_with_iterated_pd (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) :
    Φ.matrix_of_element ((Y.pd p)^[n] f) = (Φ.matrix_of_element f).map (P.pd p)^[n] := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : Φ.mat ⟨Y.pd p f, Φ.upper_range_set_is_closed p f hf⟩ = (Φ.mat ⟨f, hf⟩).map (P.pd p) := Φ.mat_map_eq p ⟨f, hf⟩
    rw [Function.iterate_succ_apply, ih (Φ.upper_range_set_is_closed p f hf), eq_mat_on_O Φ (Φ.upper_range_set_is_closed p f hf), eq_mat_on_O Φ hf, h,
      Matrix.map_map]
    rfl

theorem additive_partial_derivative_ramification {f g : Y.E} (hf : f ∈ Φ.O) (hg : g ∈ Φ.O) : Φ.matrix_of_element (f - g) = Φ.matrix_of_element f - Φ.matrix_of_element g := by
  rw [eq_mat_on_O Φ (sub_mem hf hg), eq_mat_on_O Φ hf, eq_mat_on_O Φ hg, ← map_sub]
  rfl

theorem smul_linear_partial_derivative_ramification (c : P.L) {f : Y.E} (hf : f ∈ Φ.O) : Φ.matrix_of_element (c • f) = c • Φ.matrix_of_element f := by
  rw [eq_mat_on_O Φ (Subalgebra.smul_mem _ hf c), eq_mat_on_O Φ hf, ← map_smul]
  rfl

theorem val_additive_on_finite_sum {α : Type} (s : Finset α) (f : α → Y.E) (hf : ∀ a, f a ∈ Φ.O) :
    Φ.matrix_of_element (∑ a ∈ s, f a) = ∑ a ∈ s, Φ.matrix_of_element (f a) := by
  have h : (⟨∑ a ∈ s, f a, Subalgebra.sum_mem _ fun a _ => hf a⟩ : Φ.O) = ∑ a ∈ s, ⟨f a, hf a⟩ := by
    ext
    simp
  rw [eq_mat_on_O Φ (Subalgebra.sum_mem _ fun a _ => hf a), h, map_sum]
  simp only [eq_mat_on_O Φ (hf _)]

end kernel_map_identity_prop

open kernel_map_identity_prop in
theorem alias_of_additive_on_finite_sum : kernel_map_identity_prop := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e Φ l n
  have hK := Φ.kernel_in_filtration
  have hsum : ∀ j, (P.pd (.inr l))^[n] (transition_coefficient_heights_valuations_kahler P l j) • Y.kernel (.inl j) ∈ Φ.O :=
    fun j => Subalgebra.smul_mem _ (hK _) _
  rw [formula_partial_derivative_ramification, ← Rat.cast_smul_eq_qsmul P.L, ← Rat.cast_smul_eq_qsmul P.L,
    smul_linear_partial_derivative_ramification Φ _ (sub_mem (D_iterate_mem Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j)),
    additive_partial_derivative_ramification Φ (D_iterate_mem Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j),
    commutes_with_iterated_pd Φ _ n (hK _), val_additive_on_finite_sum Φ _ _ hsum]
  simp only [smul_linear_partial_derivative_ramification Φ _ (hK _)]

end bounded_height_framework.valuation_transcendence_main
