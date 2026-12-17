module
public import Proofs.modular_form_slash_action

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace slash_operator_modular

noncomputable def sl2_algebra_algebra_map (γ : SL(2, ℤ)) : (ℍ × ℂ → ℂ) →ₐ[ℂ] (ℍ × ℂ → ℂ) where
  toFun := slash_action γ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem slash_operator_commutation (γ : SL(2, ℤ)) (k : ℕ) (f : ℍ → ℂ) :
    slash_action γ (slash_weight_k k f) = slash_weight_k k (f ∣[(k : ℤ)] γ) := by
  funext x
  have hd : denom γ x.1 ≠ 0 := denom_ne_zero _ _
  simp only [slash_action, slash_weight_k, ModularForm.SL_slash_apply, _root_.zpow_neg, zpow_natCast, div_pow,
    ← ModularGroup.denom_apply]
  field_simp

theorem slash_operator_additive (k : ℕ) (f f' : ℍ → ℂ) : slash_weight_k k (f + f') = slash_weight_k k f + slash_weight_k k f' := by
  funext x; simp [slash_weight_k, mul_add]

theorem slash_operator_smul (k : ℕ) (c : ℂ) (f : ℍ → ℂ) : slash_weight_k k (c • f) = c • slash_weight_k k f := by
  funext x; simp [slash_weight_k]; ring

theorem span_element_in_weight_span {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (i : ι) {f : ℍ → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) :
    slash_weight_k (k i) f ∈ adjoin_generators_subalgebra k g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    rw [← hj]
    exact Algebra.subset_adjoin ⟨Sum.inl j, rfl⟩
  | zero =>
    have h0 : slash_weight_k (k i) 0 = 0 := by funext x; simp [slash_weight_k]
    rw [h0]; exact zero_mem _
  | add f f' _ _ hf hf' => rw [slash_operator_additive]; exact add_mem hf hf'
  | smul c f _ hf => rw [slash_operator_smul]; exact Subalgebra.smul_mem _ hf c

theorem e4_sl2_invariant (γ : SL(2, ℤ)) : (ModularForm.E₄ : ℍ → ℂ) ∣[((4 : ℕ) : ℤ)] γ = ModularForm.E₄ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩

theorem e6_sl2_invariant (γ : SL(2, ℤ)) : (ModularForm.E₆ : ℍ → ℂ) ∣[((6 : ℕ) : ℤ)] γ = ModularForm.E₆ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₆ _ ⟨γ, rfl⟩

theorem gamma_N_modular_form_invariant {N : ℕ} {k : ℕ} (f : ModularForm (Gamma N) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    (f : ℍ → ℂ) ∣[(k : ℤ)] γ = f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)

end slash_operator_modular

open slash_operator_modular in
theorem modular_forms_main_theorem : slash_operator_modular := by
  intro N ι _ k g _ h_deformation F hF γ
  set A := adjoin_generators_subalgebra k (fun i => g i)
  have hgen : ∀ j, slash_action γ (generators_with_eisenstein k (fun i => g i) j) ∈ A ∧
      (γ ∈ Gamma N → slash_action γ (generators_with_eisenstein k (fun i => g i) j) = generators_with_eisenstein k (fun i => g i) j) := by
    rintro (i | j)
    · simp only [generators_with_eisenstein, Sum.elim_inl, slash_operator_commutation]
      exact ⟨span_element_in_weight_span k _ i (h_deformation i γ), fun hγ => by rw [gamma_N_modular_form_invariant _ hγ]⟩
    · fin_cases j
      · have h : generators_with_eisenstein k (fun i => g i) (.inr 0) = slash_weight_k 4 ModularForm.E₄ := rfl
        simp only [Fin.zero_eta, h]
        rw [slash_operator_commutation, e4_sl2_invariant]
        exact ⟨Algebra.subset_adjoin ⟨.inr 0, h⟩, fun _ => rfl⟩
      · have h : generators_with_eisenstein k (fun i => g i) (.inr 1) = slash_weight_k 6 ModularForm.E₆ := rfl
        simp only [Fin.mk_one, h]
        rw [slash_operator_commutation, e6_sl2_invariant]
        exact ⟨Algebra.subset_adjoin ⟨.inr 1, h⟩, fun _ => rfl⟩
  refine ⟨?_, fun hγ => ?_⟩
  · have hle : A ≤ A.comap (sl2_algebra_algebra_map γ) := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).1)
    exact hle hF
  · have hle : A ≤ AlgHom.equalizer (sl2_algebra_algebra_map γ) (AlgHom.id ℂ _) :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).2 hγ)
    exact hle hF

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
