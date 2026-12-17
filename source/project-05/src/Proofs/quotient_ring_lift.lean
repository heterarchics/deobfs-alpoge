import Proofs.diophantine_parametrization

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial valuation_height_bounds_4.derivation_height_main

noncomputable section

namespace scheme_lifts_and_open_cover

variable {K : intermediate_field_Q_abelian_variety_classification} {r : ℕ} {κ : Type} (ρ : κ → MvPolynomial (Fin (r + 1)) K) (o : Fin (r + 1))

abbrev away_ring_ideal_sheaf_smooth_resolution : Type := MvPolynomial (Fin (r + 1)) K ⧸ Ideal.span (insert (X o - 1) (Set.range ρ))

def quotient_variable_map (i : Fin (r + 1)) : away_ring_ideal_sheaf_smooth_resolution ρ o := Ideal.Quotient.mk _ (X i)

variable {ρ o}

theorem aeval_quotient_mk (p : MvPolynomial (Fin (r + 1)) K) :
    aeval (quotient_variable_map ρ o) p = Ideal.Quotient.mk _ p := by
  have : aeval (quotient_variable_map ρ o) = Ideal.Quotient.mkₐ K (Ideal.span (insert (X o - 1) (Set.range ρ))) :=
    MvPolynomial.algHom_ext fun i => by simp [quotient_variable_map]
  rw [this, Ideal.Quotient.mkₐ_eq_mk]

theorem quotient_special_var_is_one : quotient_variable_map ρ o o = 1 := by
  rw [quotient_variable_map, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem relations_vanish_in_quotient (i : κ) : aeval (quotient_variable_map ρ o) (ρ i) = 0 := by
  rw [aeval_quotient_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

variable {R : Type} [CommRing R] [Algebra K R]

def dehomogenize_ring_hom (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) : away_ring_ideal_sheaf_smooth_resolution ρ o →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
    refine Submodule.span_induction (fun q hq => ?_) (map_zero _) (fun a b _ _ ha hb => by
      rw [map_add, ha, hb, add_zero]) (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rcases hq with rfl | ⟨i, rfl⟩
    · simp [h₁]
    · exact h i

theorem lift_sends_generators_to_point (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) (i : Fin (r + 1)) :
    dehomogenize_ring_hom x h₁ h (quotient_variable_map ρ o i) = x i :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X x i)

theorem algebra_hom_ext_from_generators {f g : away_ring_ideal_sheaf_smooth_resolution ρ o →ₐ[K] R} (h : ∀ i, f (quotient_variable_map ρ o i) = g (quotient_variable_map ρ o i)) :
    f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

variable {G : torque_structure K} (T : functor_structure ρ)
  (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.tree_truncation_data R ≃+ Additive (Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X))

def poly_ring_map_commutes : Prop :=
  ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.tree_truncation_data R),
    (ψ S (T.map f P)).toMul.left = spec_map_of_ring_hom_abelian_variety_computability (f : R →+* S) ≫ (ψ R P).toMul.left

variable {T} (ho : T.chart_covering_bijection o)

def chosen_mul_structure : T.tree_truncation_data (away_ring_ideal_sheaf_smooth_resolution ρ o) :=
  (T.existence_of_specialization_graded_lifts_homogeneous ho quotient_special_var_is_one relations_vanish_in_quotient).choose

theorem chosen_structure_satisfies_property : T.extended_graph_type (chosen_mul_structure ho) o (quotient_variable_map ρ o) :=
  (T.existence_of_specialization_graded_lifts_homogeneous ho quotient_special_var_is_one relations_vanish_in_quotient).choose_spec

def away_to_function_field_ring_hom : Spec (.of (away_ring_ideal_sheaf_smooth_resolution ρ o)) ⟶ G.X.left :=
  (ψ _ (chosen_mul_structure ho)).toMul.left

theorem spec_map_composes_to_algebra_map : away_to_function_field_ring_hom ψ ho ≫ G.X.hom = spec_map_of_ring_hom_abelian_variety_computability (algebraMap K (away_ring_ideal_sheaf_smooth_resolution ρ o)) :=
  Over.w (ψ _ (chosen_mul_structure ho)).toMul

variable {ψ}

theorem psi_left_injective {P Q : T.tree_truncation_data R} (h : (ψ R P).toMul.left = (ψ R Q).toMul.left) : P = Q :=
  (ψ R).injective (Additive.toMul.injective (Over.OverMorphism.ext h))

theorem psi_left_factors_through_spec_map (hψ : poly_ring_map_commutes T ψ) {P : T.tree_truncation_data R} {x} (h : T.extended_graph_type P o x) :
    (ψ R P).toMul.left = spec_map_of_ring_hom_abelian_variety_computability (dehomogenize_ring_hom x (T.valuation_condition_equiv_invariance h).1 (T.valuation_condition_equiv_invariance h).2 : away_ring_ideal_sheaf_smooth_resolution ρ o →+* R) ≫ away_to_function_field_ring_hom ψ ho := by
  have e : T.map (dehomogenize_ring_hom x (T.valuation_condition_equiv_invariance h).1 (T.valuation_condition_equiv_invariance h).2) (chosen_mul_structure ho) = P := by
    refine T.ext (T.divisibility_condition_sigma_equiv _ (chosen_structure_satisfies_property ho)) ?_
    convert h using 1
    exact funext fun i => lift_sends_generators_to_point _ _ _ i
  have := hψ _ R (dehomogenize_ring_hom x (T.valuation_condition_equiv_invariance h).1 (T.valuation_condition_equiv_invariance h).2) (chosen_mul_structure ho)
  rw [e] at this
  exact this

theorem spec_map_right_cancellable (hψ : poly_ring_map_commutes T ψ) {R : CommRingCat} (g₁ g₂ : Spec R ⟶ Spec (.of (away_ring_ideal_sheaf_smooth_resolution ρ o)))
    (h : g₁ ≫ away_to_function_field_ring_hom ψ ho = g₂ ≫ away_to_function_field_ring_hom ψ ho) : g₁ = g₂ := by
  rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂]
  set φ₁ := (Spec.preimage g₁).hom
  set φ₂ := (Spec.preimage g₂).hom
  letI : Algebra K R := (φ₁.comp (algebraMap K (away_ring_ideal_sheaf_smooth_resolution ρ o))).toAlgebra
  have hc : φ₂.comp (algebraMap K (away_ring_ideal_sheaf_smooth_resolution ρ o)) = φ₁.comp (algebraMap K (away_ring_ideal_sheaf_smooth_resolution ρ o)) := by
    have := congrArg (· ≫ G.X.hom) h
    simp only [Category.assoc, spec_map_composes_to_algebra_map] at this
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂, spec_map_of_ring_hom_abelian_variety_computability, ← Spec.map_comp, ← Spec.map_comp] at this
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective this)).symm
  let f₁ : away_ring_ideal_sheaf_smooth_resolution ρ o →ₐ[K] R := { φ₁ with commutes' := fun _ => rfl }
  let f₂ : away_ring_ideal_sheaf_smooth_resolution ρ o →ₐ[K] R := { φ₂ with commutes' := fun a => congrArg (· a) hc }
  have e : T.map f₁ (chosen_mul_structure ho) = T.map f₂ (chosen_mul_structure ho) := by
    refine psi_left_injective (ψ := ψ) ?_
    rw [hψ, hψ]
    have h' := h
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂] at h'
    exact h'
  have a₁ := T.divisibility_condition_sigma_equiv f₁ (chosen_structure_satisfies_property ho)
  have a₂ := T.divisibility_condition_sigma_equiv f₂ (chosen_structure_satisfies_property ho)
  rw [e] at a₁
  have hx := T.shift_le_eq_smul a₁ a₂
  simp only [quotient_special_var_is_one, map_one, one_smul] at hx
  have : f₁ = f₂ := algebra_hom_ext_from_generators fun i => congrFun hx i
  congr 1
  ext1
  exact congrArg AlgHom.toRingHom this

end scheme_lifts_and_open_cover

end

end abelian_variety_computability.torque_structure
