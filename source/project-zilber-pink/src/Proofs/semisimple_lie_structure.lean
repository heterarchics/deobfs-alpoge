import Proofs.cayley_transform_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open Matrix
open Lie (commutator_x Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def uniform_predicate_for_all_primes (P : ∀ (F : Type) [Field F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤], Prop) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤] [FiniteDimensional F 𝔤], P F 𝔤
def killing_implies_complemented_lattice : Prop := uniform_predicate_for_all_primes fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ (V : Type) [AddCommGroup V] [Module F V]
  [LieRingModule 𝔤 V] [LieModule F 𝔤 V] [FiniteDimensional F V], ComplementedLattice (LieSubmodule F 𝔤 V)
def representation_nilpotent_and_derived_complement : Prop := uniform_predicate_for_all_primes fun F _ 𝔤 _ _ => ∀ m (ρ : 𝔤 →ₗ⁅F⁆ sq_matrix m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
def rational_point_approximation_bound : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤]
  (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (x : 𝔤), (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple → ∃ w : List 𝔤,
    (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map fun e => ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤),
      (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j).prod x ∈ H
def transfer_carlson_bound : Prop := uniform_predicate_for_all_primes fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ sq_matrix m F), Function.Injective ρ →
  ∃ (s : Module.End F 𝔤) (q : ℚ), 0 < q ∧ LinearMap.det s = q ∧ ∀ x y, (ρ x * ρ y).trace = killingForm F 𝔤 (s x) y
section
variable {𝔲 : Type} [LieRing 𝔲] [LieAlgebra ℂ 𝔲] (𝔥 : LieSubalgebra ℂ 𝔲) (𝓜 : Set 𝔲)
def weight_data_structure_analytic_structural_axioms {m : ℕ} (ρ : 𝔲 →ₗ⁅ℂ⁆ sq_matrix m ℂ) : Prop := ∀ μ ∈ 𝓜, ∀ x, ⁅μ, x⁆ = x ∨ ⁅μ, x⁆ = -x → ρ x ^ 2 = 0
structure good_subalgebra_structure : Prop where
  mem : 𝓜 ⊆ 𝔥
  gen : LieSubmodule.lieSpan ℂ 𝔲 𝓜 = ⊤
  ad_orthogonality : ∃ (m : ℕ) (ρ : 𝔲 →ₗ⁅ℂ⁆ sq_matrix m ℂ), weight_data_structure_analytic_structural_axioms 𝓜 ρ ∧ Function.Injective ρ
  alg : ∀ m (ρ : 𝔲 →ₗ⁅ℂ⁆ sq_matrix m ℂ), weight_data_structure_analytic_structural_axioms 𝓜 ρ → ∀ x, ρ x ∈ Algebra.adjoin ℂ (ρ '' 𝔥)
end
def uniform_conjugation_bound : Prop := ∀ (𝔤 𝔲 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤] [LieRing 𝔲]
  [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲] (f : 𝔲 →ₗ⁅ℂ⁆ 𝔤) 𝔥 𝓜, good_subalgebra_structure 𝔥 𝓜 →
  (∀ μ ∈ 𝓜, LieAlgebra.ad ℂ 𝔤 (f μ) ^ 3 = LieAlgebra.ad ℂ 𝔤 (f μ)) → ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) → ∀ x, ⁅f x, a⁆ = 0
def bounded_representation_data {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (c : ℕ) (A : Matrix ι ι F) : Prop :=
  Polynomial.aeval A (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def cartan_criterion_group_invariant_lie_adjoint_and_bilinear_forms : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
  (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)), LieAlgebra.IsKilling F 𝔲 → 𝔱 ≤ 𝔥 → 𝔥 ≤ 𝔫 → 𝔫 ≤ 𝔲 →
  𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, bounded_representation_data c x} → (∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) →
  (∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0) →
  (∀ γ ∈ Γ, (∀ x ∈ 𝔥, γ.1 * x * γ⁻¹.1 ∈ 𝔥) ∧ ∀ x ∈ 𝔫, γ.1 * x * γ⁻¹.1 ∈ 𝔫) →
  (∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
    ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) → 𝔥 = 𝔫 ∧ LieAlgebra.IsKilling F 𝔫

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] (O : ValuationSubring K)
abbrev theta_function_properties_trace_identities_and_valuation_bounds (n : ℕ) (K : Type) [Field K] := Submodule K (vec_2 n K)
def monotone_predicate_le (a : vec_2 n K) : Prop := ∀ i, a i ∈ O
def entries_in_ring {ι : Type} (A : Matrix ι ι K) : Prop := ∀ i j, A i j ∈ O
def commutes_with_all_tovs (a : vec_2 n K) (V : theta_function_properties_trace_identities_and_valuation_bounds n K) : Prop := ∀ b ∈ V, commutator_x L K a b = 0
def splits_at_roots (V : theta_function_properties_trace_identities_and_valuation_bounds n K) : Prop := Sub L V ∧ ∀ I ≤ V, (∀ a ∈ V, ∀ b ∈ I, commutator_x L K a b ∈ I) → (∀ a ∈ I, commutes_with_all_tovs L a I) → I = ⊥
def good_action_structure (β : K) (V : theta_function_properties_trace_identities_and_valuation_bounds n K) : Prop := ∀ x ∈ V, (∀ a ∈ V, monotone_predicate_le O a → x ⬝ᵥ transpose_relation L K *ᵥ a ∈ O) → monotone_predicate_le O (β • x)
def toroidal_decomposition_data (β : K) (Z 𝔰 : theta_function_properties_trace_identities_and_valuation_bounds n K) (e : Fin n → sq_matrix n K) : Prop := CompleteOrthogonalIdempotents e ∧ (∀ χ, entries_in_ring O (β • e χ)) ∧
  ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, commutes_with_all_tovs L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ad L K s ∈ Submodule.span K (Set.range e)
structure decomposition_structure (c : ℕ) (Z 𝔢 U 𝔰 : theta_function_properties_trace_identities_and_valuation_bounds n K) : Prop where
  at_5 : splits_at_roots L 𝔢 ∧ splits_at_roots L U ∧ splits_at_roots L 𝔰 ∧ 𝔰 ≤ 𝔢 ⊔ U
  mapped_G_satisfies_condition : (∀ a ∈ Z, commutes_with_all_tovs L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, commutes_with_all_tovs L a U
  int : Z ≤ Submodule.span K {z ∈ Z | bounded_representation_data c (ad L K z)}
  fx : ∀ a, commutes_with_all_tovs L a (Z ⊔ 𝔢 ⊔ 𝔰) → commutes_with_all_tovs L a U
end
def holds_for_all_alg_closed_fields (P : ∀ (K : Type) [Field K], ValuationSubring K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (O : ValuationSubring K), P K O
def base_data_existence_prop : Prop := ∀ n (L : structure_alt_jac n), (special_mu_set L).Nonempty → holds_for_all_alg_closed_fields fun K _ O => (∀ q : ℚ, (q : K) ∈ O) → ∀ Z U 𝔰 : theta_function_properties_trace_identities_and_valuation_bounds n K,
  splits_at_roots L 𝔰 → good_action_structure L O 1 𝔰 → splits_at_roots L U → 𝔰 ≤ U → (∀ a ∈ Z, commutes_with_all_tovs L a (Z ⊔ U)) →
  Z ≤ Submodule.span K {z ∈ Z | monotone_predicate_le O z ∧ ∃ c, bounded_representation_data c (ad L K z)} → (∀ a, commutes_with_all_tovs L a (Z ⊔ 𝔰) → commutes_with_all_tovs L a U) → good_action_structure L O 1 U
def jet_extension_local : Prop := ∀ n (L : structure_alt_jac n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (special_mu_set L).Nonempty → ∃ c : ℕ,
  holds_for_all_alg_closed_fields fun K _ O => ∀ β ∈ O, ∀ (Z 𝔢 U 𝔰 : theta_function_properties_trace_identities_and_valuation_bounds n K) e (ρ : vec_2 n K →ₗ[K] Matrix ι ι K) (Γ : Subgroup (GL (Fin n) K × GL ι K)),
  decomposition_structure L c₀ Z 𝔢 U 𝔰 → toroidal_decomposition_data L O β Z 𝔰 e → good_action_structure L O β 𝔢 → Set.InjOn ρ U →
  (∀ x ∈ U, (∀ x' ∈ U, ρ (commutator_x L K x x') = ⁅ρ x, ρ x'⁆) ∧ (monotone_predicate_le O x → entries_in_ring O (β • ρ x)) ∧
    ((∀ a ∈ U, entries_in_ring O (ρ a) → (ρ x * ρ a).trace ∈ O) → entries_in_ring O (β • ρ x))) →
  (∀ γ ∈ Γ, entries_in_ring O γ.1.1 ∧ entries_in_ring O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1) →
  (∀ Γ' ≤ Γ, Γ'.relIndex Γ ≠ 0 → Γ'.relIndex Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ Γ, entries_in_ring O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, entries_in_ring O (ρ x) → β • ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))) →
  good_action_structure L O ((c.factorial * β) ^ c) U

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
def auxiliary_structure_hypotheses_transcendence_flatness_framework (g A : Matrix ι ι ℚ_[l]) : Prop := (∀ i j, ‖(g - 1) i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) ∧
  HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1)) A
def spectrum_ncard (A : Matrix ι ι ℂ) : ℕ := (spectrum ℂ A).ncard
end
def p_adic_log_spectrum_bound : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℚ_[l] →+* ℂ),
  (∀ g : Matrix ι ι ℚ_[l], (∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) → ∃ A, auxiliary_structure_hypotheses_transcendence_flatness_framework g A) ∧
  (∀ g A : Matrix ι ι ℚ_[l], auxiliary_structure_hypotheses_transcendence_flatness_framework g A → Algebra.adjoin ℚ_[l] {g} = Algebra.adjoin ℚ_[l] {A} ∧ (∀ m : ℕ, auxiliary_structure_hypotheses_transcendence_flatness_framework (g ^ m) (m • A)) ∧
    Filter.Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) Filter.atTop (nhds A)) ∧
  ∀ (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ), (∀ g ∈ G, spectrum_ncard (g.map j) ≤ m) →
    ∀ A ∈ Submodule.span ℂ {B | ∃ g ∈ G, ∃ A, auxiliary_structure_hypotheses_transcendence_flatness_framework g A ∧ B = A.map j}, spectrum_ncard A ≤ m

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
