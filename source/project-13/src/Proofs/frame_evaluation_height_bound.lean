import Proofs.aux_data_witt_evaluation
import Proofs.witt_congruence_induction

section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds Height
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open bounded_height_framework.height_bound_implications.subalgebra_extension_existence (standard_basis_data)

structure combinatorial_data_structure (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev tower_data_probabilistic_independence_bounds (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace combinatorial_data_structure
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) (κ : combinatorial_data_structure Φ B s)

def dense_subring_structure_construction {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : tower_data_probabilistic_independence_bounds Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def power_param (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.lattice_elem_from_scalars κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def witt_vector_height_bounds (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)
    (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : tower_data_probabilistic_independence_bounds Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : tree_lift_data p (Fin s) S) (Θ : WittVector p S)
      (v : tree_lift_data p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g =>
                                          WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
    IsUnit (eval_split_vars_hom c' T 𝓜.dl) → poly_eval_via_split_hom c' T Θ 𝓜.W = 0 →
    (∀ f, eval_split_vars_hom c' T 𝓜.dl * v f = poly_eval_via_split_hom c' T Θ (𝓜.el f)) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T Q =
      (κ.power_param 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (κ.dense_subring_structure_construction 𝓜 v u) R
end combinatorial_data_structure

def height_bound_via_place_decomposition_height_bound_assembly : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F,
        Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def finite_place_valuation_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def auxiliary_element_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def height_of_integer_bound_height_bound_assembly_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

end bounded_height_framework.V.height_bound_assembly

end

end

section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open NumberField Height

theorem finite_support_pos_log_number_field {F : Type} [Field F] [NumberField F] (x : F) :
    (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine Set.Finite.subset (s := Function.mulSupport fun w : FinitePlace F => w x)
      (FinitePlace.hasFiniteMulSupport hx) fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by rw [h1, Real.posLog_one])

theorem pos_log_le_sum {Φ : Type} [Fintype Φ] (r : Φ → ℝ) (f : Φ) :
    Real.posLog (r f) ≤ ∑ g, Real.posLog (r g) :=
  Finset.single_le_sum (fun _ _ => Real.posLog_nonneg) (Finset.mem_univ f)

theorem height_bound_proved : height_bound_via_place_decomposition_height_bound_assembly := by
  intro F _ _ Φ _ v a b
  classical
  have hfin : ∀ f, (Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    fun f => finite_support_pos_log_number_field (v f)
  have hTfin : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    Set.finite_iUnion hfin
  have hsub : (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))) ⊆
      ⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f)) :=
    fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have hs : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))) ⊆
      (hTfin.toFinset : Set (FinitePlace F)) := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hTfin.subset hsub, ?_⟩
  have hh : ∀ f, logHeight₁ (v f) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v f)) +
      ∑ w ∈ hTfin.toFinset, Real.posLog (w (v f)) := by
    intro f
    rw [NumberField.logHeight₁_eq, finsum_eq_finsetSum_of_support_subset _
      ((Set.subset_iUnion (fun f => Function.support fun w : FinitePlace F => Real.posLog (w (v f)))
          f).trans hs)]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub.trans hs), Finset.sum_congr rfl fun f _ => hh f,
    Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (pos_log_le_sum (fun g => w (v g)) (a w))
        (Nat.cast_nonneg _)
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => pos_log_le_sum (fun g => w (v g)) (b w)

end bounded_height_framework.V.height_bound_assembly

end

end

section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open NumberField Module

theorem logHeight_of_nat_bound (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    Height.logHeight₁ (m : F) ≤ finrank ℚ F * Real.log m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace F, Real.posLog (w (m : F)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w)
      (fun x y => map_add_le_max w x y)
  have hinf : ∀ w : InfinitePlace F, Real.posLog (w (m : F)) = Real.log m := fun w => by
    rw [InfinitePlace.map_natCast, Real.posLog_eq_log (by rwa [abs_of_nonneg (Nat.cast_nonneg m)])]
  simp only [hinf, hfin, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem height_of_integer_bound_height_bound_assembly_4 : height_of_integer_bound_height_bound_assembly_2 := by
  intro F _ _ m hm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight_of_nat_bound F m hm
  refine ⟨?_, ?_⟩ <;> simp only [diophantine_approximation_height_bounds.ht, Height.logHeight₁_inv] <;> rw [div_le_iff₀ hd] <;>
      linarith

end bounded_height_framework.V.height_bound_assembly

end

end
