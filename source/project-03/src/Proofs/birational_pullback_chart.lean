import Proofs.theta_galois_modular_compatibility
import Proofs.matrix_quadratic_forms
import Proofs.torsion_compatibility_morphisms
import Proofs.integral_points_abelian_variety

namespace matrix_quadratic_forms

open galois_stabilizer_spec CategoryTheory

variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] {A A' : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k : ℕ} {ι : Type}

section
open Matrix

omit [NumberField K] in
private theorem abelian_variety_multiplicative_structure.kernel_period_integer_matrix (F : abelian_variety_multiplicative_structure A e g) (F' : abelian_variety_multiplicative_structure A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : frobenius_energy_measure g => (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

private theorem complex_intertwiner.c_eq_one_mod_n {P : Matrix (Fin g) (frobenius_energy_measure g) ℂ} {j : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ} (p : complex_intertwiner P j)
    {c : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i => ((1 : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
private theorem abelian_variety_multiplicative_structure.torsion_finite_add_order (F : abelian_variety_multiplicative_structure A e g) (N : ℕ+) (m : frobenius_energy_measure g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (tree_truncation_data.map A e rfl : main_structure_unitary_approximation_setup A →+ _) := kz_exponential_property.map_injective_for_fields (lattice_reindexing_linear_maps.galois_lattice_torsion.pair_to_fin2 A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2.birational_equivalence_from_kernel (h : motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2) (F : abelian_variety_multiplicative_structure A e g) (F' : abelian_variety_multiplicative_structure A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : stabilizer_of_intermediate_field K) (P : main_structure_unitary_approximation_setup A) (P' : main_structure_unitary_approximation_setup A') z w, IsOfFinAddOrder P → tree_truncation_data.map A e rfl P = F.exp z →
      tree_truncation_data.map A' e rfl P' = F'.exp (T z) → tree_truncation_data.map A e rfl (s • P) = F.exp w → tree_truncation_data.map A' e rfl (s • P') = F'.exp (T w)) :
    isomorphic_divisor_classes A A' := by
  obtain ⟨a, ha⟩ := F.kernel_period_integer_matrix F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.kernel_period_integer_matrix F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.period_complex.c_eq_one_mod_n ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (equivalence_via_complex_matrix_factorization F.period_complex F'.period_complex).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.torsion_relation_gives_compatible_map F' linear
  have value : ∀ q, tree_truncation_data.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (tree_truncation_data.map A' e rfl : main_structure_unitary_approximation_setup A' →+ _) := kz_exponential_property.map_injective_for_fields (lattice_reindexing_linear_maps.galois_lattice_torsion.pair_to_fin2 A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (abelian_variety_multiplicative_structure.torsion_equiv_iff_torsion_agreement hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.frobenius_action s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.torsion_finite_add_order N m) (F.map_torsion _) (value _) (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

private theorem scheme_ev_composition {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X) (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : ev P (f ⁻¹ᵁ U) (f.app U s) = ev (P ≫ f) U s := by
  unfold ev
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : affine_cover_data_matrix_quadratic_forms Y ι) (f : X ≅ Y)

private instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

private noncomputable def affine_cover_data_matrix_quadratic_forms.reindex_T : affine_cover_data_matrix_quadratic_forms X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  chosen_section_at_j_is_one j := by rw [c.chosen_section_at_j_is_one, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [scheme_ev_composition, scheme_ev_composition, scheme_ev_composition]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [scheme_ev_composition]
    exact hp R e (P ≫ f.hom) hP

private theorem affine_cover_data_matrix_quadratic_forms.pullback_chart_iff {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) :
    (c.reindex_T f).lifts_to P x ↔ c.lifts_to (P ≫ f.hom.left) x := by
  simp only [affine_cover_data_matrix_quadratic_forms.lifts_to, affine_cover_data_matrix_quadratic_forms.reindex_T, scheme_ev_composition]
  rfl

end

omit [NumberField K] in
theorem parametrized_solution_set_condition.predicate_transfer_along_relation {H : ℕ} {p : K → Prop} (h : parametrized_solution_set_condition H p A') (i : isomorphic_divisor_classes A A') :
    parametrized_solution_set_condition H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : main_structure_unitary_approximation_setup A, (φ P).additive_spec_hom_left_component = P.additive_spec_hom_left_component ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.reindex_T f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.pullback_chart_iff, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.pullback_chart_iff f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (c.pullback_chart_iff f _ y).2 ?_⟩
    have : P.additive_spec_hom_left_component = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end matrix_quadratic_forms
