module
public import Proofs.derivation_coefficient_map_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.main_implications_chain
open derivation_coefficient_map

section Combination
variable {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K] [Algebra C K]
  [IsScalarTower E C K]

theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {n : ℕ} (D : Fin n → Derivation E K K) (x : K) : (∑ i, D i) x = ∑ i, D i x := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := K) (M := K)) D Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using this

theorem derivation_decomposition_on_constants [CharZero E] {σ : Type} [Finite σ] {ξ : σ → K}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (u : Derivation E K K) :
    ∃ (n : ℕ) (f : Fin n → K) (u' : Fin n → Derivation E C C), ∀ ũ : Fin n → Derivation E K K,
      (∀ i c, ũ i (algebraMap C K c) = algebraMap C K (u' i c)) →
        ∀ c : C, (u - ∑ i, f i • ũ i) (algebraMap C K c) = 0 := by
  classical
  obtain ⟨n, y, hy⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := C) hξ
  choose u' hu' using fun i => derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (K := C) hy.1 fun j => if i = j then (1 : C) else 0
  refine ⟨n, fun i => u (algebraMap C K (y i)), u', fun ũ h_lift_3 c => ?_⟩
  have h_d_eq_eval : ∀ s ∈ Set.range y, ((u - ∑ i, u (algebraMap C K (y i)) • ũ i).compAlgebraMap C) s = 0 := by
    rintro _ ⟨j, rfl⟩
    rw [Derivation.compAlgebraMap_apply, Derivation.sub_apply, sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
    simp only [Derivation.smul_apply, h_lift_3, hu', smul_eq_mul, apply_ite (algebraMap C K), map_one, map_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  haveI := hy.isAlgebraic_field
  have := derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure _ h_d_eq_eval (Algebra.IsAlgebraic.isAlgebraic c)
  rwa [Derivation.compAlgebraMap_apply] at this

end Combination

section Descent
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem coordinate_map_injective [CharZero E] (hSp : ω.derivation_vanishing_property_good_points_derivations) (h : ω.base_point_condition o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    Function.Injective (derivation_to_coefficient_map (E := E) ω o ξ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D hD
  have hl := hSp K o ξ h (D.restrictScalars k) fun a => congrFun hD a
  refine Derivation.ext fun x => ?_
  rw [Derivation.zero_apply]
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := Set.range ξ) (by rintro _ ⟨l, rfl⟩; exact hl l)
    (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin E (Set.range ξ)))

theorem derivation_leibniz_rule_on_coordinates {m : ℕ} (D : Derivation E K K) (f : Fin m → K) (ũ : Fin m → Derivation E K K)
    (ν : Derivation E K K) (s : Fin m → Derivation E K K) (derivation_w : Derivation E K K) (a : Fin ω.g)
    (ha : ∀ i, D (derivation_to_coefficient_map ω o ξ (ũ i) a) = derivation_to_coefficient_map ω o ξ (s i) a)
    (hν : D (derivation_to_coefficient_map ω o ξ ν a) = derivation_to_coefficient_map ω o ξ derivation_w a) :
    D (derivation_to_coefficient_map ω o ξ (∑ i, f i • ũ i + ν) a) =
      derivation_to_coefficient_map ω o ξ (∑ i, D (f i) • ũ i + ∑ i, f i • s i + derivation_w) a := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ha, hν, Finset.sum_add_distrib]
  simp only [mul_comm]
  ring

variable [CharZero E] {C : IntermediateField E K}
  (hN : ∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
  {p : ℕ} {lam : Fin p → Fin ω.g → E}
  (is_homogeneous_2 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
    ∃ D, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ∧ derivation_to_coefficient_map ω o ξ D = t)
  {w' : Derivation E C C → Fin p → C} {n : ℕ} (hn : 0 < n)
  (hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
    ∀ i, algebraMap C K (w' D' i) = n • ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ D)
include hN

theorem derivation_vanishing_on_constants {D : Derivation E K K} {D' : Derivation E C C}
    (hD : ∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) (hst : determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D) :
    D' = 0 := by
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  apply (algebraMap C K).injective
  rw [← hD, map_zero]
  exact (hN D).1 hst _ f.2

include is_homogeneous_2 hn hrel

theorem derivation_zero_under_separability (hSp : ω.derivation_vanishing_property_good_points_derivations) (h : ω.base_point_condition o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {D' : Derivation E C C} (hw : w' D' = 0) : D' = 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨D, hD⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := K) D'
  have h0 : ∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ D = 0 := fun i => by
    have := hrel D D' hD i
    rw [hw, Pi.zero_apply, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (Nat.pos_iff_ne_zero.1 hn)
  obtain ⟨norm_quotient_bound, hD0, h_remaining_15⟩ := is_homogeneous_2 _ h0
  have : norm_quotient_bound = D := coordinate_map_injective hSp h hξ (h_remaining_15.trans rfl)
  subst this
  exact derivation_vanishing_on_constants hN hD hD0

theorem derivation_zero_under_condition (hSp : ω.derivation_vanishing_property_good_points_derivations) (hC : ω.ring_like_structure_on_relation) (h : ω.base_point_condition o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {D' : Derivation E C C} (hst : determinant_height_bound w' D') :
    D' = 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨D, hD⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := K) D'
  refine derivation_vanishing_on_constants hN hD fun u => ?_
  obtain ⟨m, f, u', h_frobenius_defect_eq⟩ := derivation_decomposition_on_constants (C := C) hξ u
  choose ũ h_lift_3 using fun i => derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := K) (u' i)
  have hν := h_frobenius_defect_eq ũ h_lift_3
  have h_9 : determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) (u - ∑ i, f i • ũ i) :=
    (hN _).2 fun x hx => hν ⟨x, hx⟩
  have hs : ∀ i, ∃ s : Derivation E K K, (fun a => D (derivation_to_coefficient_map ω o ξ (ũ i) a)) = derivation_to_coefficient_map ω o ξ s := by
    intro i
    obtain ⟨s', hs'⟩ := hst (u' i)
    obtain ⟨s, hs⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := K) s'
    have hδ : ∀ l, ∑ a, lam l a • (D (ω.gen_element_of_index_schanuel_main_existence a o ξ (ũ i)) - ω.gen_element_of_index_schanuel_main_existence a o ξ s) = 0 := by
      intro l
      have h1 := hrel (ũ i) (u' i) (h_lift_3 i) l
      have h2 := hrel s s' hs l
      have h3 : D (algebraMap C K (w' (u' i) l)) = algebraMap C K (w' s' l) := by
        rw [hD, ← congrFun hs' l]
      rw [h1, h2, map_nsmul, map_sum] at h3
      simp only [Derivation.map_smul] at h3
      rw [← sub_eq_zero, ← smul_sub, ← Finset.sum_sub_distrib] at h3
      simp only [← smul_sub] at h3
      exact (smul_eq_zero.1 h3).resolve_left (Nat.pos_iff_ne_zero.1 hn)
    obtain ⟨d, -, hde⟩ := is_homogeneous_2 _ hδ
    refine ⟨s + d, funext fun a => ?_⟩
    rw [map_add, Pi.add_apply, hde, derivation_coefficient_map_spec, derivation_coefficient_map_spec]
    ring
  choose s hs using hs
  obtain ⟨derivation_w, h_sum_bound_4⟩ := (iff_image_closed hC h).1 h_9 D
  have hu : u = ∑ i, f i • ũ i + (u - ∑ i, f i • ũ i) := (add_sub_cancel _ _).symm
  refine ⟨∑ i, D (f i) • ũ i + ∑ i, f i • s i + derivation_w, funext fun a => ?_⟩
  have ha : ∀ i, D (derivation_to_coefficient_map ω o ξ (ũ i) a) = derivation_to_coefficient_map ω o ξ (s i) a := fun i => congrFun (hs i) a
  have card_v_bound := congrFun h_sum_bound_4 a
  conv_lhs => rw [hu]
  exact derivation_leibniz_rule_on_coordinates D f ũ _ s derivation_w a ha card_v_bound

end Descent

end valuation_height_bounds_4.derivation_height_main.main_implications_chain
