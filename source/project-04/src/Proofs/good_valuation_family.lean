import Proofs.p_basis_jacobian_trace
import Proofs.diophantine_transcendence_data
set_option autoImplicit false

namespace transcendence_bounded_freeness.char_zero_reduction_valuation
open IntermediateField Filter reduction_valuation_roth Submodule
open dual_pair_separation hiding good_ring def_bounded_approximation_arrays_2 GoodValuationFamily exists_reduction_family uniform_over_all_families reduction_preserves_module_structure reduction_preserves_trace_and_derivatives existence_of_bounding_finset good_function_structure_probabilistic_independence_bounds is_special_valuation_point uniform_inductive_bound finite_net_property valuation_ring_axiom fg_intersection_closed valuation_bound_on_basis reduction_main_inequality main_theorem_implication_chain_foundations corollary_implication_foundations
noncomputable section
variable (k : Type) [Field k]
class good_ring (K : Type) [Field K] [Algebra k K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField k K).FG
  reg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)
abbrev def_bounded_approximation_arrays_2 := ∀ (K : Type) [Field K] [Algebra k K], ℕ → ValuationSubring K
variable {k} in
structure GoodValuationFamily (W : def_bounded_approximation_arrays_2 k) : Prop where
  main_product_construction : ∀ᶠ p in approximation_transfer_3, (W k p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [Algebra k K] [good_ring k K] (a : K), ∀ᶠ p in approximation_transfer_3, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [good_ring k K] [Algebra k K'] [good_ring k K'] (α : K →ₐ[k] K'),
    ∀ᶠ p in approximation_transfer_3, (W K' p).comap (α : K →+* K') = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [Algebra k K] [good_ring k K] [Algebra k K'] [good_ring k K'] [Algebra K K'] [IsScalarTower k K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], LinearIndependent (residue_field_of_W (W K p)) (reduction_mod_W (W K' p) ∘ g)
  reduction_map_adjoin_preserved : ∀ (K ι : Type) [Field K] [Algebra k K] [good_ring k K] [Finite ι] (z : ι → K), AlgebraicIndependent k z →
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W k p) (W K p)], AlgebraicIndependent (residue_field_of_W (W k p)) (reduction_mod_W (W K p) ∘ z)
def exists_reduction_family : Prop := ∃ W : def_bounded_approximation_arrays_2 k, GoodValuationFamily W
def uniform_over_all_families (P : ∀ (_ : def_bounded_approximation_arrays_2 k) (K K' : Type) [Field K] [Field K'] [Algebra k K] [good_ring k K] [Algebra k K'] [good_ring k K'] [Algebra K K'] [IsScalarTower k K K'], Prop) : Prop :=
  ∀ W : def_bounded_approximation_arrays_2 k, GoodValuationFamily W → ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [good_ring k K] [Algebra k K'] [good_ring k K'] [Algebra K K'] [IsScalarTower k K K'], P W K K'
def reduction_preserves_module_structure : Prop := uniform_over_all_families k fun W K K' _ _ _ _ _ _ _ _ => (∀ᶠ p in approximation_transfer_3, Nonempty (CompatibleResidueMapClass (W K p) (W K' p)) ∧ CharP (residue_field_of_W (W K p)) p ∧ PerfectField (residue_field_of_W (W k p))) ∧
  (∀ p [CompatibleResidueMapClass (W K p) (W K' p)] U a, a ∈ map_stab (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ reduction_mod_W _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], map_stab (W K p) (W K' p) (span K s) = span _ (reduction_mod_W _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (residue_field_of_W (W K p)) (reduction_mod_W (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], map_stab (W K p) (W K' p) (U * U') = map_stab _ _ U * map_stab _ _ U' ∧
    map_stab (W K p) (W K' p) (U ⊔ U') = map_stab _ _ U ⊔ map_stab _ _ U' ∧ (map_stab (W K p) (W K' p) U ≤ map_stab _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in approximation_transfer_3, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (reduction_mod_W (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ reduction_mod_W (W K' p) g' = reduction_mod_W _ g)
def reduction_preserves_trace_and_derivatives : Prop := uniform_over_all_families k fun W K K' _ _ _ _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)],
    Module.finrank (residue_field_of_W (W K p)) (residue_field_of_W (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (residue_field_of_W (W K p)) _ (reduction_mod_W (W K' p) a) = reduction_mod_W _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, dual_pair_separation (k := k) z D → ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W k p) (W K p)],
    ∃ D', dual_pair_separation (k := residue_field_of_W (W k p)) (reduction_mod_W (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (reduction_mod_W _ a) = reduction_mod_W _ (D i a)
def existence_of_bounding_finset : Prop := ∀ W : def_bounded_approximation_arrays_2 k, GoodValuationFamily W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [good_ring k Ω] [Algebra k Y] [good_ring k Y] [Algebra k R] [good_ring k R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : construction_data_foundations ν Ω Y R), S.valid_encoding_structure_conditional_midpoint_protocol k → S.normalization_structure a n e → ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] [CompatibleResidueMapClass (W Ω p) (W Y p)] [CompatibleResidueMapClass (W Y p) (W R p)]
    [CompatibleResidueMapClass (W k p) (W Ω p)] [CompatibleResidueMapClass (W k p) (W Y p)] [CompatibleResidueMapClass (W k p) (W R p)], ∃ S' : construction_data_foundations ν (residue_field_of_W (W Ω p)) (residue_field_of_W (W Y p)) (residue_field_of_W (W R p)),
      S'.valid_encoding_structure_conditional_midpoint_protocol (residue_field_of_W (W k p)) ∧ S'.normalization_structure a n e ∧ S'.t = reduction_mod_W _ ∘ S.t ∧ S'.y = reduction_mod_W _ ∘ S.y ∧ S'.x = reduction_mod_W _ ∘ S.x ∧ S'.E n a = map_stab _ _ (S.E n a)

section
variable {k} {L σ : Type} [Field L] [Algebra k L] [good_ring k L] [Fintype σ] [DecidableEq σ]
def good_function_structure_probabilistic_independence_bounds (W : def_bounded_approximation_arrays_2 k) (z : σ → L) (s : ℕ) (G : Submodule k L) (I : Finset ℕ) (H : ℕ → Submodule k L) (U : Set L) : Prop :=
  ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W k p) (W L p)] C, p_basis_structure p (reduction_mod_W (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ map_stab (W k p) (W L p) G ^ j * map_stab _ _ (H r), C g ∈ reduction_mod_W (W L p) '' U
variable (k) in
def is_special_valuation_point {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over k O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def uniform_inductive_bound (P : ∀ {L σ : Type} [Field L] [Algebra k L] [good_ring k L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule k L → Finset ℕ → (ℕ → Submodule k L) →
    (Set L → Prop) → Prop) : Prop := ∀ W : def_bounded_approximation_arrays_2 k, GoodValuationFamily W → ∀ (L σ : Type) [Field L] [Algebra k L] [good_ring k L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  dual_pair_separation (k := k) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (good_function_structure_probabilistic_independence_bounds W z s G I H)
def finite_net_property : Prop := uniform_inductive_bound k fun {L _ _ _ _ _ _} _ _ _ _ _ full_diophantine_data => ∃ M : Submodule k L, M.FG ∧ full_diophantine_data M
def valuation_ring_axiom : Prop := uniform_inductive_bound k fun {L _ _ _ _ _ _} z s G I H full_diophantine_data => ∀ (M : Submodule k L) O u i D (w : L), M.FG → full_diophantine_data M → dual_pair_separation (k := k) u D → is_special_valuation_point k O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * witness_determinant D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * witness_determinant D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, full_diophantine_data M'
def fg_intersection_closed : Prop := uniform_inductive_bound k fun {L _ _ _ _ _ _} _ _ _ _ _ full_diophantine_data => ∀ (M : Submodule k L) (Ω : Type) [Field Ω] [Algebra k Ω] [good_ring k Ω] [Algebra Ω L] [IsScalarTower k Ω L] (U : Submodule Ω L),
  M.FG → U.FG → full_diophantine_data M → full_diophantine_data U → full_diophantine_data (M ∩ U)
def valuation_bound_on_basis : Prop := ∀ (L σ : Type) [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, dual_pair_separation (k := k) u D → is_special_valuation_point k O u i →
  O.valuation (witness_determinant D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (witness_determinant D z * u i) < 1)
def reduction_main_inequality : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [good_ring k Ω] [Algebra k Y] [good_ring k Y] [Algebra k R] [good_ring k R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : construction_data_foundations ν Ω Y R), S.valid_encoding_structure_conditional_midpoint_protocol k → S.normalization_structure a n e → ∀ (L : Type) [Field L] [Algebra k L] [good_ring k L] [Algebra Ω L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, dual_pair_separation (k := k) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over k O → (∀ j, algebraMap Ω R (b j) ∈ O) → value_group_of_family O S.x ^ s ≤ value_group_of_family O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, dual_pair_separation (k := k) u D → is_special_valuation_point k O u i →
    O.valuation (g * witness_determinant D (S.Z ι) * u i) ^ s < max 1 (value_group_of_family O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, value_group_of_family O (ι j ∘ X) ^ a
def main_theorem_implication_chain_foundations : Prop := existence_of_constant_foundations → eventually_prime_field_condition → span_product_decomposition_foundations → exists_reduction_family k → reduction_preserves_module_structure k → reduction_preserves_trace_and_derivatives k → existence_of_bounding_finset k → finite_net_property k → valuation_ring_axiom k → fg_intersection_closed k → valuation_bound_on_basis k → reduction_main_inequality k
def algebraic_element (Ω L : Type) [Field Ω] [Field L] [CharZero L] [Algebra Ω L] : Prop := ∀ a : L, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField Ω L)
def main_inequality_char_zero : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [CharZero Ω] [CharZero Y] [CharZero R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : construction_data_foundations ν Ω Y R), algebraic_element Ω Y → algebraic_element Ω R → S.valid_encoding_structure_conditional_midpoint_protocol ℚ → S.normalization_structure a n e → ∀ (L : Type) [Field L] [CharZero L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), algebraic_element Ω L → (∃ D, dual_pair_separation (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → value_group_of_family O S.x ^ s ≤ value_group_of_family O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, dual_pair_separation (k := ℚ) u D → dual_pair_separation.is_special_valuation_point O u i →
    O.valuation (g * witness_determinant D (S.Z ι) * u i) ^ s < max 1 (value_group_of_family O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, value_group_of_family O (ι j ∘ X) ^ a
def char_zero_reduction : Prop := (∀ (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k], reduction_main_inequality k) → main_inequality_char_zero
def corollary_implication_foundations : Prop := inductive_step_over_Q → main_inequality_char_zero → S.main_theorem_transcendence_bounded_freeness_2

end
end transcendence_bounded_freeness.char_zero_reduction_valuation
