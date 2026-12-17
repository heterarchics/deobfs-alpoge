import Proofs.intermediate_field_generation
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.span_power_intermediate_field
open GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J derivation_approximation_framework
open IntermediateField (adjoin)
open Set (range)
open MvPolynomial (restrictTotalDegree mem_restrictTotalDegree monomial)
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem restrict_total_degree_finrank_bound (N c : ℕ) : Module.finrank k (restrictTotalDegree (Fin N) k c) ≤ (c + 1) ^ N := by
  have le : restrictTotalDegree (Fin N) k c ≤ Submodule.span k (range fun e : Fin N → Fin (c + 1) =>
      monomial (Finsupp.equivFunOnFinite.symm fun i => (e i).1) (1 : k)) := fun P hP => by
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [← mul_one (P.coeff d), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨d i, Nat.lt_succ_of_le (((MvPolynomial.monomial_le_degreeOf i hd).trans
      (MvPolynomial.degreeOf_le_totalDegree P i)).trans ((mem_restrictTotalDegree _ _ _).1 hP))⟩, ?_⟩)
    exact congrArg (monomial · (1 : k)) (Finsupp.ext fun _ => rfl)
  have := Module.Finite.span_of_finite k (Set.finite_range fun e : Fin N → Fin (c + 1) => monomial (Finsupp.equivFunOnFinite.symm fun i => (e i).1) (1 : k))
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans (by simp))

section
variable {W : Type} [Field W] [Algebra k W] [Algebra W K] [IsScalarTower k W K]
theorem finite_gen_transitive (F : IntermediateField k W) (fg : field_extension_finitely_generated k K) : field_extension_finitely_generated F K := by
  have := IntermediateField.fg_top_iff.1 fg
  exact IntermediateField.fg_top_iff.2 (Algebra.EssFiniteType.of_comp k F K)

omit [Algebra k K] [IsScalarTower k W K] in
theorem transcendence_basis_implies_finite_gen {n : ℕ} {z : Fin n → W} (tb : IsTranscendenceBasis k z) (h : Module.Finite (adjoin k (range z)) (algebraicClosure (adjoin k (range z)) K)) : field_extension_finitely_generated k W := by
  have alg := tb.isAlgebraic_field
  have j : W →ₐ[adjoin k (range z)] algebraicClosure (adjoin k (range z)) K :=
    (IsScalarTower.toAlgHom _ W K).codRestrict (algebraicClosure (adjoin k (range z)) K).toSubalgebra fun x => mem_algebraicClosure_iff.2 (alg.1 x).algebraMap
  have : Module.Finite (adjoin k (range z)) W := Module.Finite.of_injective j.toLinearMap j.toRingHom.injective
  have := IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (F := k) (Set.finite_range z))
  exact IntermediateField.fg_top_iff.2 (Algebra.EssFiniteType.comp k (adjoin k (range z)) W)
end

theorem finite_rank_bound_from_polynomial_evaluation {W : Type} [Field W] [Algebra k W] {N c : ℕ} {ξ : Fin N → K} (R : Submodule k W) (j : W →ₐ[k] K) {d : K} (d0 : d ≠ 0)
    (h : ∀ g ∈ R, ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ c ∧ MvPolynomial.aeval ξ P = d * j g) : Module.Finite k R ∧ Module.finrank k R ≤ (c + 1) ^ N := by
  have m : ∀ g ∈ R, (LinearMap.mulLeft k d ∘ₗ j.toLinearMap) g ∈ (restrictTotalDegree (Fin N) k c).map (MvPolynomial.aeval ξ).toLinearMap := fun g hg => by
    obtain ⟨P, p, q⟩ := h g hg
    exact ⟨P, (mem_restrictTotalDegree _ _ _).2 p, q⟩
  have inj : Function.Injective (LinearMap.restrict _ m) := fun a b e => Subtype.ext (j.toRingHom.injective (mul_left_cancel₀ d0 (congrArg Subtype.val e)))
  exact ⟨Module.Finite.of_injective _ inj, (LinearMap.finrank_le_finrank_of_injective inj).trans ((Submodule.finrank_map_le _ _).trans (restrict_total_degree_finrank_bound N c))⟩

theorem finite_rank_generator_reduction (R : Submodule k K) [Module.Finite k R] {B : ℕ} (le : Module.finrank k R ≤ B) (main_conclusion_quotients_generate_valuation_conditions : adjoin k {a | ∃ g ∈ R, ∃ g' ∈ R, a = g / g'} = ⊤) :
    ∃ (s : Fin B → K) (g₀ : K), (∀ i, s i ∈ R) ∧ g₀ ∈ R ∧ adjoin k (range fun i => s i / g₀) = ⊤ := by
  have β := Module.finBasis k R
  obtain ⟨s, hs⟩ : ∃ s : Fin B → R, ∀ j, ∃ i, s i = β j :=
    ⟨fun i => if h : i.1 < Module.finrank k R then β ⟨i, h⟩ else 0, fun j => ⟨⟨j, j.2.trans_le le⟩, dite_eq_left j.2⟩⟩
  obtain ⟨g₀, r₀, n₀⟩ : ∃ g₀ ∈ R, ∀ g ∈ R, ∀ g', g / g' = g / g₀ / (g' / g₀) := by
    by_cases e : ∃ g₀ ∈ R, g₀ ≠ 0
    · obtain ⟨g₀, a, b⟩ := e
      exact ⟨g₀, a, fun g _ g' => (div_div_div_cancel_right₀ b g g').symm⟩
    · exact ⟨0, R.zero_mem, fun g hg g' => by rw [not_not.1 fun z => e ⟨g, hg, z⟩, zero_div, zero_div, zero_div]⟩
  refine ⟨fun i => s i, g₀, fun i => (s i).2, r₀, top_le_iff.1 (main_conclusion_quotients_generate_valuation_conditions.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))⟩
  have q : ∀ g ∈ R, g / g₀ ∈ adjoin k (range fun i => (s i : K) / g₀) := fun g hg => by
    have := congrArg R.subtype (β.sum_repr ⟨g, hg⟩)
    rw [map_sum] at this
    rw [show g = _ from this.symm, Finset.sum_div]
    refine sum_mem fun j _ => ?_
    obtain ⟨i, hi⟩ := hs j
    rw [map_smul, smul_div_assoc, ← hi]
    exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
  rintro _ ⟨g, r, g', r', rfl⟩
  rw [n₀ g r g']
  exact div_mem (q g r) (q g' r')

variable {n : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K} {m : ℕ} {g : K}
theorem valuation_product_inverse_transfer (r : integrality_condition_valuation_transcendence D m g) (r' : ∀ i, integrality_condition_valuation_transcendence D m (g * z i)) : full_diophantine_data D m (fun O => (ht z O)⁻¹) g := fun O o => by
  obtain ⟨a, ha, e⟩ : ∃ a, integrality_condition_valuation_transcendence D m (g * a) ∧ ht z O = O.valuation a := by
    by_cases h : value_group_of_family O z ≤ 1
    · exact ⟨1, by rwa [mul_one], (max_eq_left h).trans (map_one _).symm⟩
    · have ne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => h (by rw [value_group_of_family, e, Finset.sup_empty]; exact bot_le)
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ ne fun i => O.valuation (z i)
      exact ⟨z i, r' i, (max_eq_right (not_le.1 h).le).trans hi⟩
  obtain ⟨c, u, hu⟩ := ha O o.1 o.2
  refine ⟨fun i => u i, fun i => (u i).2, (le_inv_mul_iff₀ (zero_lt_one.trans_le (le_max_left _ _) : 0 < ht z O)).2 ?_⟩
  rw [e, ← map_mul, ← map_pow, mul_comm]
  exact (O.valuation_le_iff _ _).2 ⟨c, hu.symm⟩

theorem gt_degree_membership (h : full_diophantine_data D m (fun _ => 1) g) : integrality_condition_valuation_transcendence D m g := fun O o o' => by
  obtain ⟨u, hu, le⟩ := h O ⟨o, o'⟩
  rw [one_mul, ← map_pow] at le
  obtain ⟨a, ha⟩ := (O.valuation_le_iff _ _).1 le
  exact ⟨a, fun i => ⟨u i, hu i⟩, ha.symm⟩
end transcendence_main_conjectures.span_power_intermediate_field
