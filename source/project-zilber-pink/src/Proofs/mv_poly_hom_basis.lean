module

public import Proofs.bounded_weight_p_adic_setup
public import Proofs.graded_witt_derivations

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.idempotent_annihilator
open MvPolynomial

theorem mv_polynomial_algebra_hom_ext {K A σ : Type} [CommRing K] [Ring A] [Algebra K A] (ν : σ → A)
    (h : ∀ a b, Commute (ν a) (ν b)) :
    ∃ μ : MvPolynomial σ K →ₐ[K] A, ∀ a, μ (X a) = ν a := by
  have := Algebra.isMulCommutative_adjoin K (s := Set.range ν)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact h a b)
  open scoped IsMulCommutative in
  exact ⟨(Algebra.adjoin K (Set.range ν)).val.comp
    (aeval fun a => ⟨ν a, Algebra.subset_adjoin ⟨a, rfl⟩⟩), fun a => by simp⟩

theorem predicates_coprime_pair_wronskian_formula {K V σ : Type} [Field K] [AddCommGroup V] [Module K V]
    (π : MvPolynomial σ K →ₗ[K] V) (s : Set (σ →₀ ℕ)) (surj : Function.Surjective π)
    (ker : LinearMap.ker π = restrictSupport K sᶜ) :
    ∃ b : Module.Basis s K V, ∀ a, b a = π (monomial a.1 1) := by
  have exists_integer_valued_element_sharing_kernel : Submodule.span K (Set.range fun a : s => (monomial a.1 1 : MvPolynomial σ K)) =
      restrictSupport K s := by
    rw [restrictSupport_eq_span, Set.image_eq_range]
  have hd : Disjoint (restrictSupport K s) (LinearMap.ker π) := by
    rw [ker, Submodule.disjoint_def]
    exact fun x h1 h2 => support_eq_empty.1 (Finset.coe_eq_empty.1
      (Set.subset_empty_iff.1 fun m hm => h2 hm (h1 hm)))
  have hsup : restrictSupport K s ⊔ restrictSupport K sᶜ = ⊤ := by
    rw [restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      Set.union_compl_self, ← restrictSupport_eq_span, restrictSupport_univ]
  have e := congrArg (Submodule.map π) hsup
  rw [Submodule.map_sup, ← ker, show (LinearMap.ker π).map π = ⊥ from
    eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 le_rfl), sup_bot_eq, Submodule.map_top,
    LinearMap.range_eq_top.2 surj, ← exists_integer_valued_element_sharing_kernel, ← Submodule.span_image, ← Set.range_comp] at e
  have li : LinearIndependent K fun a : s => (monomial a.1 1 : MvPolynomial σ K) := by
    simpa [Function.comp_def] using
      (basisMonomials σ K).linearIndependent.comp _ Subtype.val_injective
  exact ⟨Module.Basis.mk (li.map (exists_integer_valued_element_sharing_kernel ▸ hd)) e.ge, fun a => Module.Basis.mk_apply _ _ _⟩

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E]
  {t : graded_ideal_witt_constructions.spanning_communicator_condition dep →₀ E}

theorem commuting_elements_in_set (h : graded_ideal_witt_constructions.multiplicative_homomorphism_structure p K t) {Q Q' : (ι → ℕ) → Prop} {x y : E}
    (hx : x ∈ graded_ideal_witt_constructions.span_power p K t Q)
    (hy : y ∈ graded_ideal_witt_constructions.span_power p K t Q') : Commute x y := by
  refine Commute.span_left (fun a ha => Commute.span_right (fun b hb => ?_) y hy) x hx
  obtain ⟨I, -, rfl⟩ := ha
  obtain ⟨J, -, rfl⟩ := hb
  exact h.over_implies_commute I J

omit [DecidableEq ι] [Infinite K] in
theorem algebra_hom_monomial_product (μ : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₐ[K] E) (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) :
    μ (monomial a 1) = (Finset.univ.toList.map fun β => μ (X β) ^ a β).prod := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_map_toList, map_mul,
    map_list_prod, C_1, map_one, one_mul, List.map_map]
  simp only [Function.comp_def, map_pow]

omit [Fact p.Prime] in
theorem weighted_sum_expansion_valuation_counting_bounds (ω : ι → ℝ) (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) :
    graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p ω a =
      ∑ l, ω l * graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p (graded_ideal_witt_constructions.coefficients_small_mod_p {l}) a := by
  simp only [graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [graded_ideal_witt_constructions.coefficients_small_mod_p, Ne.symm hl])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [graded_ideal_witt_constructions.coefficients_small_mod_p, nsmul_eq_mul]
  ring

omit [Fact p.Prime] in
theorem single_index_agreement_implies_full {s a : graded_ideal_witt_constructions.spanning_communicator_condition dep}
    (h : ∀ l, graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p (graded_ideal_witt_constructions.coefficients_small_mod_p {l}) s =
      graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p (graded_ideal_witt_constructions.coefficients_small_mod_p {l}) a) (ω : ι → ℝ) :
    graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p ω s = graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p ω a := by
  rw [weighted_sum_expansion_valuation_counting_bounds, weighted_sum_expansion_valuation_counting_bounds]
  simp only [h]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.idempotent_annihilator
