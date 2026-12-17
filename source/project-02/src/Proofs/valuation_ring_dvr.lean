import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

namespace main_theorem_5

variable {F : Type} [Field F] [NumberField F]

abbrev computable_with_exp_bound (l : FinitePlace F) : Subalgebra (𝓞 F) F :=
  Localization.subalgebra.ofField F l.maximalIdeal.asIdeal.primeCompl
    l.maximalIdeal.asIdeal.primeCompl_le_nonZeroDivisors

theorem entry_le_one (l : FinitePlace F) (a : computable_with_exp_bound l) : l (a : F) ≤ 1 := by
  obtain ⟨b, s, hs, h⟩ := a.2
  rw [h, map_mul, map_inv₀, ← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    (FinitePlace.norm_eq_one_iff_notMem F _ s).2 hs, inv_one, mul_one]
  exact FinitePlace.norm_le_one F _ b

instance localization_is_dvr_localization_dvr (l : FinitePlace F) : IsDiscreteValuationRing (computable_with_exp_bound l) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F)
    l.maximalIdeal.ne_bot (computable_with_exp_bound l)

end main_theorem_5

theorem main_theorem_5 : alias_Flat := by
  intro F _ _ _ v l hA ι _ x hx
  obtain ⟨hna, t, ht, frame_derivative_formula⟩ := hA
  have hO : ∀ a : main_theorem_5.computable_with_exp_bound l, v (up (a : F)) ≤ 1 := fun a => by
    rw [frame_derivative_formula]; exact Real.rpow_le_one (by positivity) (main_theorem_5.entry_le_one l a) ht.le
  have : Module.IsTorsionFree (main_theorem_5.computable_with_exp_bound l) dual_algebraic_closure_Q := .trans_faithfulSMul (main_theorem_5.computable_with_exp_bound l) F dual_algebraic_closure_Q
  let M : Submodule (main_theorem_5.computable_with_exp_bound l) dual_algebraic_closure_Q := Submodule.span (main_theorem_5.computable_with_exp_bound l) (Set.range x)
  have : Module.Finite (main_theorem_5.computable_with_exp_bound l) M := Module.Finite.span_of_finite _ (Set.finite_range x)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := main_theorem_5.computable_with_exp_bound l) (M := M)
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (a : main_theorem_5.computable_with_exp_bound l) (y : dual_algebraic_closure_Q), a • y = up (a : F) * y := fun a y => by
    rw [Algebra.smul_def]; rfl
  have hM : ∀ y ∈ M, v y ≤ 1 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
    | zero => simp
    | add a b _ _ ha hb => exact (hna a b).trans (max_le ha hb)
    | smul a y _ hy =>
      rw [aeval_scaling_homogeneous_norm_and_integral_dependence, map_mul]
      exact (mul_le_mul (hO a) hy (by positivity) zero_le_one).trans_eq (one_mul 1)
  refine ⟨n, fun j => (b j : dual_algebraic_closure_Q),
    fun j i => (b.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ j : F), ?_, ?_, ?_⟩
  · have h1 : LinearIndependent (main_theorem_5.computable_with_exp_bound l) (fun j => (b j : dual_algebraic_closure_Q)) :=
      b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact (LinearIndependent.iff_fractionRing (main_theorem_5.computable_with_exp_bound l) F).1 h1
  · exact fun j => ⟨hM _ (b j).2, fun i => main_theorem_5.entry_le_one l _⟩
  · intro i
    have h := congrArg (fun y : M => (y : dual_algebraic_closure_Q))
      (b.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence, mul_comm]

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
