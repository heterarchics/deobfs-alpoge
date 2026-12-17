import Proofs.irreducibility_framework
import Proofs.valuation_subring_transfer_3
import Proofs.matrix_independence_factorization

set_option autoImplicit false
namespace ideal_saturation_main_theorems.valuation_ring_hom_extension
open MvPolynomial IsLocalRing
variable {N n d a b : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

theorem mem_and_inv_mem_implies_reduction_nonzero {J : Ideal (exponential_map_posdef N O)} {e : ℕ} {γ : atom_collection N n a O} (hγ : exists_good_kahler_form n a b e J γ) {L' : Type} [Field L'] (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L') (hO : O'.comap φ = O) (hx : is_pull_family J (φ.comp O.subtype) x) (mem_valuation_subring : ∀ i, x i ∈ O')
    (i : Fin N) (hi : O'.valuation (x i) = 1) : ∃ S, O'.valuation (eval₂ (φ.comp O.subtype) x (γ i S)) = 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : O →+* O', O'.subtype.comp ψ = φ.comp O.subtype :=
    ⟨(φ.comp O.subtype).codRestrict O' fun y => ValuationSubring.mem_comap.1 (hO.ge y.2), rfl⟩
  obtain ⟨x', rfl⟩ : ∃ x' : Fin N → O', O'.subtype ∘ x' = x := ⟨fun i => ⟨x i, mem_valuation_subring i⟩, rfl⟩
  have e1 : ∀ f : exponential_map_posdef N O, ((eval₂ ψ x' f : O') : L') = eval₂ (φ.comp O.subtype) (O'.subtype ∘ x') f := fun f => by
    rw [← hψ]
    exact eval₂_comp_left O'.subtype ψ x' f
  have e2 : ∀ f, residue O' (eval₂ ψ x' f) = eval₂ ((residue O').comp ψ) (residue O' ∘ x') f := eval₂_comp_left _ _ _
  have exists_measurable : (residue O' ∘ x') i ≠ 0 := (residue_ne_zero_iff_isUnit _).2 ((O'.valuation_eq_one_iff (x' i)).2 hi)
  obtain ⟨w, c, li, -, c0, ratio_le_sum_cross⟩ := hγ.2 _ ((residue O').comp ψ) (residue O' ∘ x') (fun z => exists_measurable (congrFun z i)) fun f hf => by
    rw [← e2, show eval₂ ψ x' f = 0 from Subtype.ext ((e1 f).trans (hx.2 f hf)), map_zero]
  obtain ⟨S, hS⟩ := ideal_saturation_main_theorems.basis_existence_decomposition.map_commutes_with_selection li
  refine ⟨fun _ => S, ?_⟩
  rw [← e1]
  refine (O'.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 ?_)
  rw [e2, ratio_le_sum_cross]
  exact mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ exists_measurable)) (Finset.prod_ne_zero_iff.2 fun _ _ => hS)

theorem ext {L' : Type} [Field L'] (O' : ValuationSubring L') (ρ : O →+* O') (poly_f : ∀ u, ρ u = 0 → u = 0)
    (uniform_exponent_for_power_equality_in_number_fields : ∀ u, IsUnit (ρ u) → IsUnit u) : ∃ φ : L →+* L', (∀ u : O, φ u = ρ u) ∧ O'.comap φ = O := by
  have inj : Function.Injective (O'.subtype.comp ρ) := (injective_iff_map_eq_zero _).2 fun u z => poly_f u (Subtype.ext z)
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* L', ∀ u : O, φ u = ρ u := ⟨IsFractionRing.lift inj, fun u => IsFractionRing.lift_algebraMap inj u⟩
  refine ⟨φ, hφ, ValuationSubring.ext _ _ fun y => ?_⟩
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · by_contra hn
    have hi := (O.mem_or_inv_mem y).resolve_left hn
    have residual_vector : y ≠ 0 := fun z => hn (by rw [z]; exact O.zero_mem)
    have e : (ρ ⟨y⁻¹, hi⟩ : L') * φ y = 1 := by
      rw [← hφ, ← map_mul]
      exact (congrArg φ (inv_mul_cancel₀ residual_vector)).trans (map_one φ)
    obtain ⟨v, ratio_le_sum_cross⟩ := (uniform_exponent_for_power_equality_in_number_fields ⟨y⁻¹, hi⟩ (IsUnit.of_mul_eq_one ⟨φ y, hy⟩ (Subtype.ext e))).exists_right_inv
    have e' : y⁻¹ * (v : L) = 1 := congrArg Subtype.val ratio_le_sum_cross
    rw [inv_mul_eq_one₀ residual_vector] at e'
    exact hn (by rw [e']; exact v.2)
  · rw [show φ y = _ from hφ ⟨y, hy⟩]
    exact Subtype.prop _

theorem sqrt_2 {J : Ideal (exponential_map_posdef N O)} (h : ideal_has_good_prime_chain J) (l : Fin N → O) (hl : ∃ i, IsUnit (l i)) : ∃ (L' : Type) (_ : Field L') (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O ∧ is_pull_family J (φ.comp O.subtype) x ∧ (∀ i, x i ∈ O') ∧
      O'.valuation (∑ i, φ (l i) * x i) = 1 := by
  obtain ⟨Q, P, hQ, hP, h_decomp_13, polynomial_decomposition_bounded_height_finiteness, elliptic_curve_axioms, action_end, linear_poly_t, -⟩ := h l hl
  obtain ⟨L', _, O', π, pi_ne_zero_3, h_exponential_map⟩ : ∃ (L' : Type) (_ : Field L') (O' : ValuationSubring L') (π : exponential_map_posdef N O →+* O'),
      (∀ r, π r = 0 ↔ r ∈ Q) ∧ ∀ r, IsUnit (π r) ↔ r ∉ P := ⟨_, inferInstance, equivariant_pair_congruence.var_selector polynomial_decomposition_bounded_height_finiteness⟩
  obtain ⟨φ, hφ, hO⟩ := ext O O' (π.comp C) (fun u z => elliptic_curve_axioms u ((pi_ne_zero_3 _).1 z)) fun u z => by
    by_contra hn
    exact (h_exponential_map _).1 z (action_end (Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hn)))
  have ev : ∀ f : exponential_map_posdef N O, eval₂ (φ.comp O.subtype) (fun i => (π (X i) : L')) f = π f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C u => rw [eval₂_C]; exact hφ u
    | add p q hp hq => rw [eval₂_add, hp, hq, map_add]; rfl
    | mul_X p i hp => rw [eval₂_mul, eval₂_X, hp, map_mul]; rfl
  have sum_is_type_fn : ∑ i, φ (l i) * (π (X i) : L') = π (∑ i, C (l i) * X i) := by
    rw [← ev, eval₂_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval₂_mul, eval₂_C, eval₂_X]; rfl
  have u1 : O'.valuation (∑ i, φ (l i) * (π (X i) : L')) = 1 := by
    rw [sum_is_type_fn]
    exact (O'.valuation_eq_one_iff _).1 ((h_exponential_map _).2 linear_poly_t)
  refine ⟨L', inferInstance, φ, O', fun i => π (X i), hO, ⟨fun z => ?_, fun f hf => ?_⟩, fun i => (π (X i)).2, u1⟩
  · have : ∀ i, (π (X i) : L') = 0 := congrFun z
    simp only [this, mul_zero, Finset.sum_const_zero, map_zero] at u1
    exact zero_ne_one u1
  · rw [ev, (pi_ne_zero_3 f).2 (h_decomp_13 hf)]
    rfl

theorem of_target (o : auxiliary_data_spectral_sl2_analytic) (I : Ideal (exponential_map_posdef N L)) (h : entropy_axioms_full n d a b (I.comap (map O.subtype))) : witt_congruence_pair n a b O 1 I := by
  have fl : Flat (I.comap (map O.subtype)) := fun u f u0 m => by
    rw [Ideal.mem_comap, map_mul, map_C] at m
    exact (Ideal.unit_mul_mem_iff_mem I ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 m
  obtain ⟨J, left_kernel_of_one_minus_eps, equiv_fin_to_finsupp, rfl⟩ : ∃ J : Ideal (exponential_map_posdef N O), entropy_axioms_full n d a b J ∧ ideal_has_good_prime_chain J ∧ J.map (map O.subtype) = I :=
    ⟨_, h, o.flat_implies_chain N n d a b O _ h fl, (o.closure N L L O O (RingHom.id O) I fun _ => rfl).1⟩
  obtain ⟨-, on, can, -⟩ := (o.sat N O J).2.2.2.2.2.2 L O.subtype
  obtain ⟨e, γ, hγ⟩ := left_kernel_of_one_minus_eps.canonical
  refine ⟨⟨e, _, can n a b e γ hγ, fun l S α => ?_, fun L' _ φ O' x hO hx mem_valuation_subring ⟨i, hi⟩ => ?_⟩, fun l h_clearing ⟨i, hi⟩ => ?_⟩
  · rw [coeff_map]
    exact Subtype.prop _
  · obtain ⟨S, hS⟩ := mem_and_inv_mem_implies_reduction_nonzero O hγ φ O' x hO ((on L' φ x).1.1 hx) mem_valuation_subring i hi
    refine ⟨i, S, ?_⟩
    rw [map_one, map_one, eval₂_map, hS]
  · obtain ⟨L', _, φ, O', x, h1, h2, h3, h4⟩ := sqrt_2 O equiv_fin_to_finsupp (fun i => ⟨l i, h_clearing i⟩) ⟨i, (O.valuation_eq_one_iff _).2 hi⟩
    refine ⟨L', inferInstance, φ, O', x, h1, (on L' φ x).1.2 h2, h3, ?_⟩
    rw [map_one, map_one]
    exact h4.ge
end ideal_saturation_main_theorems.valuation_ring_hom_extension

namespace ideal_saturation_main_theorems
theorem auxiliary_data_implies_valuation_evaluation : auxiliary_data_spectral_sl2_analytic → valuation_property_implies_evaluation_property := fun o _ _ _ _ _ _ _ _ O _ h => valuation_ring_hom_extension.of_target O o _ h.2
end ideal_saturation_main_theorems
