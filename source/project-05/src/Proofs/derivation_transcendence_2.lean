module
public import Proofs.valuation_poly_annihilation
public import Proofs.algebraic_independence_approx
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace discriminant_norm_lemmas

theorem approximant_is_algebraic {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : bounded_dependence_with_constant g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, h_alg_indep_apply, -, hH⟩ := hx
  have h : IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
    refine not_not.mp fun h => h_alg_indep_apply ?_
    have hind := (hy.option_iff_transcendental x).mpr h
    refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
    rw [aeval_map_algebraMap, map_zero, map_zero]
    exact hH
  exact h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin E _)

theorem derivation_smul_nat_effective_nullstellensatz_2 (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (D : Derivation S.E Ω Ω) (P : S.G.pointed_stalk_hom Ω) (n : ℕ) : S.derivation_component D (n • P) = n • S.derivation_component D P := by
  funext a
  simp only [number_field_setup.derivation_component, map_nsmul, Pi.smul_apply]

theorem derivation_zero_on_pair (S : number_field_setup) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (ho : S.ω.base_point_condition o ξ) (hP : P.compatibility_condition_extension_data_boundedness ξ)
    (hb : IsTranscendenceBasis S.E fun t : T => ξ t) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)}
    {index_map_2 : Fin (S.r + 1) → Ω} (ho' : S.ω.base_point_condition o' index_map_2) (hP' : (R • P).compatibility_condition_extension_data_boundedness index_map_2) (D : Derivation S.E Ω Ω)
    (hD : ∀ l, D (index_map_2 l) = 0) : D = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have boolean_component_weight : ∀ a, S.derivation_component D (R • P) a = 0 := fun a => by
    rw [number_field_setup.derivation_component, S.G.p_map_decomposition S.homogeneous a _ hP' ho']
    simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, hD]
  have hv' : ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a o ξ (D.restrictScalars S.k) = 0 := fun a => by
    have h := boolean_component_weight a
    rw [derivation_smul_nat_effective_nullstellensatz_2, Pi.smul_apply, nsmul_eq_mul, number_field_setup.derivation_component, S.G.p_map_decomposition S.homogeneous a _ hP ho] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hR)
  have hξ := S.spanning Ω o ξ ho (D.restrictScalars S.k) hv'
  ext f
  rw [Derivation.zero_apply]
  exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := Set.range fun t : T => ξ t)
    (by rintro _ ⟨t, rfl⟩; exact hξ t) (hb.isAlgebraic_field.isAlgebraic f)

end discriminant_norm_lemmas

open discriminant_norm_lemmas in
theorem iterated_transcendence_construction {G : ℕ → ℕ} (hT : derivation_height_bounds G) (bounded_lie_approx : iterated_function_field_independence G) (hG : good_function_structure_probabilistic_independence_bounds G) (S : number_field_setup)
    {g : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.good_tuple_condition_transcendence_setup g P o ξ T) (hb : IsTranscendenceBasis S.E fun t : T => ξ t)
    {R : ℕ} (hR : R ≠ 0) (h_witness_6 : R ≤ g) :
    ∃ (o' : Fin (S.r + 1)) (index_map_2 : Fin (S.r + 1) → Ω) (T' : Finset (Fin (S.r + 1))),
      S.good_tuple_condition_transcendence_setup (G (G g)) (R • P) o' index_map_2 T' ∧ IsTranscendenceBasis S.E (fun t : T' => index_map_2 t) ∧
        ∀ l, bounded_dependence_with_constant (G g) (fun t : T => ξ t) (index_map_2 l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hcard : Fintype.card T ≤ g := by
    have h := Finset.card_le_univ T
    rw [Fintype.card_fin] at h
    rw [Fintype.card_coe]
    omega
  have h_thousand_le : g ≤ G g := ((Nat.le_self_pow (by omega : g + 2 ≠ 0) (g + 2)).trans' (by omega)).trans (hG.2 g)
  obtain ⟨o', index_map_2, ho', hP', hs⟩ := bounded_lie_approx S g θ hS Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (R : ℤ)) (by simpa using hcard) hP.2.2.1 fun _ => ⟨hP.2.1, by simpa using h_witness_6, hP.2.2.2⟩
  have hP'' : (R • P).compatibility_condition_extension_data_boundedness index_map_2 := by simpa using hP'
  obtain ⟨T', h_transcendence_setup, h_transcendence⟩ := S.algebraic_independent_subfamily_transcendence_setup hT.1.2.2.1 hG
    ((S.alg_indep_over_E_iff_Q _).1 hP.2.2.1) (hcard.trans h_thousand_le) index_map_2 (hr.trans h_thousand_le) hs
  have hind : AlgebraicIndependent S.E (fun t : T' => index_map_2 t) := (S.alg_indep_over_E_iff_Q _).2 h_transcendence_setup
  refine ⟨o', index_map_2, T', ⟨ho', hP'', hind, h_transcendence⟩, ?_, hs⟩
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun c => ?_⟩
  by_contra hc
  obtain ⟨D, hD⟩ := derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (K := Ω) ((hind.option_iff_transcendental c).2 hc)
    fun j => j.elim (1 : Ω) fun _ => 0
  have h_forall_b_y : ∀ l, D (index_map_2 l) = 0 := fun l =>
    derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := Set.range fun t : T' => index_map_2 t)
      (by rintro _ ⟨t, rfl⟩; simpa using hD (some t)) (approximant_is_algebraic hind (h_transcendence l))
  have h1 := hD none
  rw [derivation_zero_on_pair S hP.1 hP.2.1 hb hR ho' hP'' D h_forall_b_y] at h1
  simp at h1

end valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
