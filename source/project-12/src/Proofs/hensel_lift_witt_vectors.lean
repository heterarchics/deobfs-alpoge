module
public import Proofs.witt_filtration_axioms
public import Proofs.witt_vector_p_adic

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open Polynomial

namespace hensel_lift_witt_vectors

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

theorem witt_vector_eval_coeff_zero_hensel_lift_witt_vectors (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm

theorem hensel_lift_witt_vector_hensel_lift_witt_vectors [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X]) (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := bounded_height_framework.witt_vector_p_adic_coefficients.is_adic_complete_span_p p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), bounded_height_framework.witt_vector_p_adic_coefficients.witt_vector_dvd_p_pow_iff]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, zero_lin_term_eq_one⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, witt_vector_eval_coeff_zero_hensel_lift_witt_vectors, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [witt_vector_eval_coeff_zero_hensel_lift_witt_vectors, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map]; exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 zero_lin_term_eq_one
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)

end hensel_lift_witt_vectors

theorem witt_vector_root_existence_witt_vector_valuation_filtration_2_3 : hensel_lift_witt_vectors := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have h_nat_degree_eq_2 : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      h_nat_degree_eq_2]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have bounded_integral_power_and_root : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine hensel_lift_witt_vectors.hensel_lift_witt_vector_hensel_lift_witt_vectors W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω)) (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ h_cast_nonneg_3 using bounded_integral_power_and_root
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [h_cast_nonneg_3] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have h_witt_vector_root : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map h_witt_vector_root Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have h_card_roots_eq_deg : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW h_card_roots_eq_deg]
  rw [← heq, Multiset.map_map]
  rfl

end bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
