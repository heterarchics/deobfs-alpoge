import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

private theorem iterate_preserves_submodule {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) {B : Submodule k V} (hB : ∀ v ∈ B, φ v ∈ B) (N : ℕ) :
    ∀ v ∈ B, (φ ^ N) v ∈ B := by
  induction N with
  | zero => exact fun v frame_derivative_formula => by simpa using frame_derivative_formula
  | succ N ih =>
    intro v frame_derivative_formula
    rw [pow_succ', Module.End.mul_apply]
    exact hB _ (ih v frame_derivative_formula)

private theorem trace_equality_nested_invariant_submodules {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) {A B : Submodule k V} [FiniteDimensional k A] (hBA : B ≤ A)
    (hA : ∀ v ∈ A, φ v ∈ A) (hB : ∀ v ∈ B, φ v ∈ B) (hAB : ∀ v ∈ A, φ v ∈ B) :
    LinearMap.trace k B (φ.restrict hB) = LinearMap.trace k A (φ.restrict hA) := by
  have : FiniteDimensional k B := Submodule.finiteDimensional_of_le hBA
  have hf : ∀ x : A, φ.restrict hA x ∈ B.comap A.subtype := fun x => hAB x x.2
  rw [← LinearMap.trace_restrict_eq_of_forall_mem _ (φ.restrict hA) hf,
    ← LinearMap.trace_conj' _ (Submodule.comapSubtypeEquivOfLe hBA)]
  congr 1

private theorem trace_equality_via_iterate {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] (φ : V →ₗ[k] V) (N : ℕ) :
    ∀ {A B : Submodule k V} [FiniteDimensional k A], B ≤ A →
      ∀ (hA : ∀ v ∈ A, φ v ∈ A) (hB : ∀ v ∈ B, φ v ∈ B), (∀ v ∈ A, (φ ^ N) v ∈ B) →
      LinearMap.trace k B (φ.restrict hB) = LinearMap.trace k A (φ.restrict hA) := by
  induction N with
  | zero =>
    intro A B _ hBA hA hB hAB
    have hAB' : A = B := le_antisymm (fun v frame_derivative_formula => by simpa using hAB v frame_derivative_formula) hBA
    subst hAB'
    rfl
  | succ N ih =>
    intro A B _ hBA hA hB hAB
    let C : Submodule k V := B ⊔ A.map φ
    have hCA : C ≤ A := sup_le hBA (by
      rintro _ ⟨v, frame_derivative_formula, rfl⟩
      exact hA v frame_derivative_formula)
    have hBC : B ≤ C := le_sup_left
    have hC : ∀ v ∈ C, φ v ∈ C := fun v frame_derivative_formula => Submodule.mem_sup_right ⟨v, hCA frame_derivative_formula, rfl⟩
    have hAC : ∀ v ∈ A, φ v ∈ C := fun v frame_derivative_formula => Submodule.mem_sup_right ⟨v, frame_derivative_formula, rfl⟩
    have : FiniteDimensional k C := Submodule.finiteDimensional_of_le hCA
    have hCB : ∀ v ∈ C, (φ ^ N) v ∈ B := by
      intro v frame_derivative_formula
      obtain ⟨b, hb, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.mp frame_derivative_formula
      rw [map_add]
      refine B.add_mem (iterate_preserves_submodule φ hB N b hb) ?_
      rw [← Module.End.mul_apply, ← pow_succ]
      exact hAB a ha
    rw [ih hBC hC hB hCB, trace_equality_nested_invariant_submodules φ hCA hA hC hAC]

theorem main_order_prop_12_result : order_prop_12_reduced_basis_valuation := by
  intro k V _ _ _ φ W n h hW hn
  have hR : ∀ m, ∀ v ∈ LinearMap.range (φ ^ m), φ v ∈ LinearMap.range (φ ^ m) := by
    rintro m _ ⟨y, rfl⟩
    exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩
  have h_intro_var_34 : LinearMap.range (φ ^ n) ≤ W := by
    rintro _ ⟨y, rfl⟩
    exact hn y
  have hfin : eventually_finite_rank_endomorphism φ := ⟨n, Submodule.finiteDimensional_of_le h_intro_var_34⟩
  refine ⟨hfin, ?_⟩
  simp only [stable_trace, hfin, ↓reduceDIte]
  have : FiniteDimensional k (LinearMap.range (φ ^ Nat.find hfin)) := Nat.find_spec hfin
  have hB : ∀ v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin),
      φ v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) :=
    fun v frame_derivative_formula => ⟨h v frame_derivative_formula.1, hR _ v frame_derivative_formula.2⟩
  have h_dep_2 : ∀ v ∈ LinearMap.range (φ ^ Nat.find hfin),
      (φ ^ n) v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨hn _, (φ ^ n) y, ?_⟩
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm]
  have coeff_sum_bounded : ∀ v ∈ W, (φ ^ Nat.find hfin) v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) :=
    fun v frame_derivative_formula => ⟨iterate_preserves_submodule φ h _ v frame_derivative_formula, v, rfl⟩
  rw [← trace_equality_via_iterate φ n inf_le_right (hR _) hB h_dep_2,
    trace_equality_via_iterate φ _ inf_le_left h hB coeff_sum_bounded]

end bounded_height_framework.reduced_basis_valuation
