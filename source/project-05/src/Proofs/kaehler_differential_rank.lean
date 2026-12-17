module
public import Proofs.derivation_height_bounds
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.nondegeneracy_and_valuation_extension
open MvPolynomial Module
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem kaehler_differential_rank_condition_nondegeneracy_and_valuation_extension [CharZero k] {ω : gluing_data_structure_derivation_height_main ρ} (hω : ω.derivation_vanishing_property_good_points_derivations)
    {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.base_point_condition o ξ)
    (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hpos : 0 < finrank K (KaehlerDifferential E K))
    (hrank : finrank E (Submodule.span E (Set.range fun a =>
      ∑ l, aeval ξ (map (algebraMap k E) (ω.c a o l)) • KaehlerDifferential.D E K (ξ l))) =
      finrank K (KaehlerDifferential E K)) :
    derivation_image_spanned_by_finite_data (fun (D : Derivation E K K) a => ω.gen_element_of_index_schanuel_main_existence a o ξ D) fun _ => True := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set θ : Fin ω.g → KaehlerDifferential E K := fun a =>
    ∑ l, aeval ξ (map (algebraMap k E) (ω.c a o l)) • KaehlerDifferential.D E K (ξ l) with h_theta_def
  have hcomp : ∀ (f : KaehlerDifferential E K →ₗ[K] K) x,
      f.compDer (KaehlerDifferential.D E K) x = f (KaehlerDifferential.D E K x) := fun _ _ => rfl
  have h_kahler_diff : ∀ (f : KaehlerDifferential E K →ₗ[K] K) a,
      f (θ a) = ω.gen_element_of_index_schanuel_main_existence a o ξ (f.compDer (KaehlerDifferential.D E K)) := by
    intro f a
    simp only [h_theta_def, map_sum, map_smul, smul_eq_mul, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, hcomp, aeval_map_algebraMap]
  have halg : ∀ x : K, IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) x := fun x => by
    have hm : x ∈ IntermediateField.adjoin E (Set.range ξ) := hadj ▸ IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨x, hm⟩ : IntermediateField.adjoin E (Set.range ξ))
  have inductive_bound : Submodule.span K (Set.range θ) = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 kernel_nonzero)
    apply rational_in_zmultiples_implies_zero
    have hD : ∀ l, f (KaehlerDifferential.D E K (ξ l)) = 0 := by
      have := hω K o ξ hξ ((f.compDer (KaehlerDifferential.D E K)).restrictScalars k) fun a => by
        show ω.gen_element_of_index_schanuel_main_existence a o ξ (f.compDer (KaehlerDifferential.D E K)) = 0
        rw [← h_kahler_diff]
        exact hf (Submodule.subset_span ⟨a, rfl⟩)
      exact this
    have cubic_diophantine_bound_for_helper_fn : ∀ x, f (KaehlerDifferential.D E K x) = 0 := fun x =>
      derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (f.compDer (KaehlerDifferential.D E K)) (S := Set.range ξ)
        (by rintro _ ⟨l, rfl⟩; exact hD l) (halg x)
    exact LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation E K) fun x => by simpa using cubic_diophantine_bound_for_helper_fn x
  haveI : Module.Finite K (KaehlerDifferential E K) := Module.finite_of_finrank_pos hpos
  haveI : FiniteDimensional E (Submodule.span E (Set.range θ)) :=
    FiniteDimensional.span_of_finite E (Set.finite_range θ)
  set m := finrank K (KaehlerDifferential E K) with hm
  let b : Basis (Fin m) E (Submodule.span E (Set.range θ)) := Module.finBasisOfFinrankEq E _ hrank
  let e : Fin m → Fin ω.g → E := fun j a => b.repr ⟨θ a, Submodule.subset_span ⟨a, rfl⟩⟩ j
  let v : Fin m → KaehlerDifferential E K := fun j => (b j : KaehlerDifferential E K)
  have aeval_eq_theta : ∀ a, θ a = ∑ j, algebraMap E K (e j a) • v j := by
    intro a
    have := congrArg Subtype.val (b.sum_repr ⟨θ a, Submodule.subset_span ⟨a, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    conv_lhs => rw [← this]
    simp only [algebraMap_smul, e, v]
  have h_span_prop : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← inductive_bound, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [aeval_eq_theta a]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hli : LinearIndependent K v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h_span_prop.ge (by simp [hm])
  haveI : Nonempty (Fin m) := ⟨⟨0, hpos⟩⟩
  let witt_frobenius_correction_poly : Basis (Fin m) K (KaehlerDifferential E K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hm])
  have hw : ∀ f : KaehlerDifferential E K →ₗ[K] K,
      (fun a => ω.gen_element_of_index_schanuel_main_existence a o ξ (f.compDer (KaehlerDifferential.D E K))) =
        ∑ j, f (v j) • fun a => algebraMap E K (e j a) := by
    intro f
    funext a
    rw [← h_kahler_diff, aeval_eq_theta a, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨m, e, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨D, -, rfl⟩
    have hDf : D = D.liftKaehlerDifferential.compDer (KaehlerDifferential.D E K) := by
      ext x
      exact (D.liftKaehlerDifferential_comp_D x).symm
    rw [hDf]
    beta_reduce
    rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro ht
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 ht
    refine ⟨(witt_frobenius_correction_poly.constr K c).compDer (KaehlerDifferential.D E K), trivial, ?_⟩
    beta_reduce
    rw [hw]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_j_bound_3 : v j = witt_frobenius_correction_poly j := by simp [witt_frobenius_correction_poly]
    rw [h_j_bound_3, Basis.constr_basis]

end valuation_height_bounds_4.derivation_height_main.nondegeneracy_and_valuation_extension
