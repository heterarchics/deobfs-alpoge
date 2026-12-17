module
public import Proofs.number_field_frobenius_setup
public import Proofs.derivation_span_preservation
public import Proofs.stabilizer_translation
public import Proofs.derivation_lifting
public import Proofs.torsion_integral_action

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.number_field_setup
open NumberField MvPolynomial
variable (S : number_field_setup) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

instance : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
instance : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective

theorem nonvanishing_extension_lemma {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.pointed_stalk_hom K × S.G.pointed_stalk_hom L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.compatibility_condition_extension_data_boundedness (fun l => i (z l)) ∧ p.compatibility_condition_extension_data_boundedness fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  exact specialization_equivalence.nonvanishing_extension_lemma S i hi φ

theorem specialization_scalar_compatible {P : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom L} (h : P.structure_equivalence_under_substitution S.E p) (n : ℤ) :
    (n • P).structure_equivalence_under_substitution S.E (n • p) := by
  exact specialization_equivalence.specialization_scalar_compatible S h n

theorem equivalence_iff (P : S.G.pointed_stalk_hom K) (δ : S.G.pointed_stalk_hom L) :
    S.vanishing_condition_transcendence_setup (S.frobenius_twisted_vector P) δ ↔ P.structure_equivalence_under_substitution S.E δ := by
  exact specialization_equivalence.equivalence_iff S P δ

theorem exists_base_change_polynomial (P : S.G.pointed_stalk_hom K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.pointed_stalk_hom K₀),
    S.is_denominator P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  exact specialization_equivalence.exists_base_change_polynomial S P

theorem is_denominator.adjoin_theta_is_top {P : S.G.pointed_stalk_hom K} (h : S.is_denominator P) {ξ b} (hξ : P.compatibility_condition_extension_data_boundedness ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  exact specialization_equivalence.is_denominator.adjoin_theta_is_top S h hξ

theorem degree_invariant_under_map (f : K →ₐ[S.E] L) (P : S.G.pointed_stalk_hom K) :
    S.frobenius_twisted_vector (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.frobenius_twisted_vector P := by
  exact specialization_equivalence.degree_invariant_under_map S f P

theorem is_denominator.algebra_adjoin_extension {P : S.G.pointed_stalk_hom K} (h : S.is_denominator P) {Q : S.G.pointed_stalk_hom L} (hPQ : P.structure_equivalence_under_substitution S.E Q)
    (hQP : Q.structure_equivalence_under_substitution S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  exact specialization_equivalence.is_denominator.algebra_adjoin_extension S h hPQ hQP

theorem mem_iff_shift (P : S.G.pointed_stalk_hom K) (b : S.G.pointed_stalk_hom S.E) :
    b ∈ S.stabilizer_subgroup_transcendence_setup P ↔ ∀ p ∈ S.frobenius_twisted_vector P, p + b ∈ S.frobenius_twisted_vector P := by
  exact stabilizer_translation.mem_iff_shift S P b

theorem is_denominator.exists_aut_translating {P : S.G.pointed_stalk_hom K} (h : S.is_denominator P) :
    ∃ τ : Multiplicative (S.stabilizer_subgroup_transcendence_setup P) →* (K ≃ₐ[S.E] K), ∀ b : S.stabilizer_subgroup_transcendence_setup P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  exact stabilizer_translation.is_denominator.exists_aut_translating S h

theorem _root_.valuation_height_bounds_4.derivation_height_main.divisible_subgroup.torsion_action_fixes_point_transcendence_setup {A M X : Type} [AddCommGroup A] [Group M] [MulAction M X]
    {H : AddSubgroup A} (hH : divisible_subgroup H) (τ : Multiplicative H →* M) {x : X}
    (hx : (Set.range fun b => τ b • x).Finite) (b : Multiplicative H) : τ b • x = x := by
  exact torsion_integral_action.torsion_action_fixes_point_torsion_integral_action hH τ hx b

theorem derivation_const_is_zero_transcendence_setup (D : Derivation S.E K K) (c : S.G.pointed_stalk_hom S.E) : S.derivation_component D (S.const K c) = 0 := by
  exact derivation_extension_lifting.derivation_const_is_zero_transcendence_setup S D c

theorem derivation_span_characterization (f : K →ₐ[S.E] L) {n : Type} [Finite n] (P : n → S.G.pointed_stalk_hom K) (v : n → Fin S.ω.g → L) :
    (∃ D : Derivation S.E L L, ∀ i, S.derivation_component D (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) = v i) ↔
      v ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) i a => f (S.derivation_component D (P i) a)) := by
  exact derivation_extension_lifting.derivation_span_characterization S f P v

theorem derivation_existence_equiv (f : K →ₐ[S.E] L) (P : S.G.pointed_stalk_hom K) (v : Fin S.ω.g → S.E) :
    (∃ D : Derivation S.E L L, S.derivation_component D (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
      fun a => algebraMap S.E L (v a)) ↔ ∃ D : Derivation S.E K K, S.derivation_component D P = fun a => algebraMap S.E K (v a) := by
  exact derivation_extension_lifting.derivation_existence_equiv S f P v

theorem derivation_linear_independent_basis (P : S.G.pointed_stalk_hom K) : ∃ (m p : ℕ) (e : Fin m → Fin S.ω.g → S.E)
    (lam : Fin p → Fin S.ω.g → S.E), LinearIndependent S.E e ∧
      (∀ v, (∃ D, S.derivation_component D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e)) ∧
      ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
        v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
  exact derivation_extension_lifting.derivation_linear_independent_basis S P

theorem mulVec_mul_assoc (σ τ : S.E ≃ₐ[S.k] S.E) : S.base_tag_true (σ * τ) = S.base_tag_true σ * S.base_tag_true τ := by
  exact torsion_integral_action.mulVec_mul_assoc S σ τ

theorem mulVec_one_x : S.base_tag_true 1 = 1 := by
  exact torsion_integral_action.mulVec_one_x S

theorem has_finite_order_transcendence_setup (σ : S.E ≃ₐ[S.k] S.E) (p : S.G.pointed_stalk_hom S.E) : ∃ j : ℕ, j ≠ 0 ∧ (S.base_tag_true σ ^ j) p = p := by
  exact torsion_integral_action.has_finite_order_transcendence_setup S σ p

theorem integral_iff (O : ValuationSubring S.E) {p : S.G.pointed_stalk_hom S.E} {x} (h : p.compatibility_condition_extension_data_boundedness x) :
    S.Integral O p ↔ minimal_at_v S.ω.Λ O x := by
  exact torsion_integral_action.integral_iff S O h

theorem admissible_pair_transcendence_setup.subgroup_index_finite_torsion {H₀ H : AddSubgroup (S.G.pointed_stalk_hom S.E)} (h : S.admissible_pair_transcendence_setup H₀ H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ∈ H, n • p ∈ H₀ := by
  exact torsion_integral_action.admissible_pair_transcendence_setup.subgroup_index_finite_torsion S h

end valuation_height_bounds_4.derivation_height_main.number_field_setup
