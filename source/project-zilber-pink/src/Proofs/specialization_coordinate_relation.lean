import Mathlib
import Proofs.germ_transcendence_foundation
import Proofs.complex_transcendence_extension
import Proofs.zero_set_factorization
import Proofs.hecke_algebraicity
import Proofs.integral_element_degree_bound_2
import Proofs.sl2_matrix_divisibility
import Proofs.germ_ring_structure
import Proofs.simple_root_lift
import Proofs.analytic_germ_evaluation
import Proofs.complex_root_analytic
import Proofs.exponential_analytic_properties
import Proofs.discriminant_cusp_form
import Proofs.taylor_remainder_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.Z.polynomial_specialization

open abc_analytic_foundation (j_related_by_hecke j_invariant_of_algebraic_tau complex_affine_variety algebraic_closure_Q_in_C)

noncomputable section

def poly_c_minus_x_mul {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial algebraic_closure_Q_in_C)) : MvPolynomial (Fin n) algebraic_closure_Q_in_C :=
  MvPolynomial.rename (Sum.elim Fin.elim0 ![i, k]) (abc_analytic_foundation.C.valuation_degree_torsion.eval_to_mv_polynomial (r := 0) Ψ)

theorem aeval_rename_two_variable {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial algebraic_closure_Q_in_C)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (poly_c_minus_x_mul i k Ψ) =
      Polynomial.evalEval (v i) (v k) (abc_analytic_foundation.C.double_polynomial_map algebraic_closure_Q_in_C Ψ) := by
  unfold poly_c_minus_x_mul
  rw [MvPolynomial.aeval_rename, abc_analytic_foundation.C.valuation_degree_torsion.mv_aeval_two_var_eval_eval]
  rfl

theorem approximation_preserves_separation {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ)
    (hgen : ∀ F : MvPolynomial (Fin n) algebraic_closure_Q_in_C, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap algebraic_closure_Q_in_C ℂ) F ∈ q)
    (N : ℕ) (i k : Fin n) (hN : j_related_by_hecke N (x i) (x k)) (y : Fin n → ℂ) (hy : y ∈ complex_affine_variety q) :
    j_related_by_hecke N (y i) (y k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd hN (abc_analytic_foundation.no_hecke_zero _ _)
    · exact h
  obtain ⟨m, Ψ, hΨ⟩ := abc_analytic_foundation.C.C_holds N hN1
  rw [hΨ] at hN ⊢
  intro j
  have h1 := hgen (poly_c_minus_x_mul i k (Ψ j)) (by rw [aeval_rename_two_variable]; exact hN j)
  have h2 := hy _ h1
  rw [MvPolynomial.aeval_map_algebraMap, aeval_rename_two_variable] at h2
  exact h2

theorem specialization_coordinate_relation_holds : ideal_geometry_conjectures.Z.bounded_growth_height_transcendence := by
  intro n q _ x hx hgen
  have gen_frame_properties : ∀ (N : ℕ) (i k : Fin n), j_related_by_hecke N (x i) (x k) → ∀ y ∈ complex_affine_variety q, j_related_by_hecke N (y i) (y k) :=
    fun N i k hN y hy => approximation_preserves_separation q x hgen N i k hN y hy
  refine ⟨gen_frame_properties, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, h_s_c_ne_zero⟩ | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨c, hc, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact h_s_c_ne_zero x hx⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hN x hx⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, h_s_c_ne_zero⟩ | ⟨a, ha, N, hN⟩
    · left
      refine ⟨c, hc, fun y hy => ?_⟩
      have hxc : x i = c := h_s_c_ne_zero x (Set.mem_singleton x)
      obtain ⟨N, hN2, h_n_ne_zero_2⟩ := (abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates c).1 hc
      have mat_vec_eq_delta : c ∈ algebraicClosure ℚ ℂ := abc_analytic_foundation.C.solutions_are_algebraic_abc_hecke_algebraicity_2 N hN2 c h_n_ne_zero_2
      have h1 := hgen (MvPolynomial.X i - MvPolynomial.C (⟨c, mat_vec_eq_delta⟩ : algebraic_closure_Q_in_C)) (by
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxc]
        exact sub_eq_zero.2 rfl)
      have h2 := hy _ h1
      rw [MvPolynomial.aeval_map_algebraMap, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] at h2
      exact sub_eq_zero.1 h2
    · right
      exact ⟨a, ha, N, fun y hy => gen_frame_properties N a i (hN x (Set.mem_singleton x)) y hy⟩

end

end ideal_geometry_conjectures.Z.polynomial_specialization

namespace ideal_geometry_conjectures.Z.polynomial_specialization

open abc_analytic_foundation (j_related_by_hecke j_invariant_of_algebraic_tau complex_affine_variety algebraic_closure_Q_in_C)

noncomputable section

theorem aeval_inclusion_compat {σ : Type} {K0 matrix_right_inverse : IntermediateField ℚ ℂ} (h : K0 ≤ matrix_right_inverse) (y : σ → ℂ)
    (P : MvPolynomial σ K0) :
    MvPolynomial.aeval y (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* matrix_right_inverse) P) =
      MvPolynomial.aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem map_inclusion_transitivity {σ : Type} {K0 matrix_right_inverse : IntermediateField ℚ ℂ} (h : K0 ≤ matrix_right_inverse)
    (P : MvPolynomial σ K0) :
    MvPolynomial.map (algebraMap matrix_right_inverse ℂ)
        (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* matrix_right_inverse) P) =
      MvPolynomial.map (algebraMap K0 ℂ) P := by
  rw [MvPolynomial.map_map]
  rfl

theorem algebraic_independent_downward_subfield {ι : Type} {K0 matrix_right_inverse : IntermediateField ℚ ℂ} (h : K0 ≤ matrix_right_inverse) {y : ι → ℂ}
    (hy : AlgebraicIndependent matrix_right_inverse y) : AlgebraicIndependent K0 y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro P hP
  have h1 := hy _ (by rw [aeval_inclusion_compat h]; exact hP)
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h1, map_zero])

theorem aeval_quotient_eq_mk_polynomial_specialization {R : Type} [CommRing R] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) R))
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) F =
      Ideal.Quotient.mk p F := by
  have h : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) :
      MvPolynomial (Fin n) R →ₐ[R] _) = Ideal.Quotient.mkₐ R p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

theorem prime_ideal_transcendence_basis {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime] :
    ∃ (linear_recurrence_and_polynomial_bounds : Type) (_ : Finite linear_recurrence_and_polynomial_bounds) (g : linear_recurrence_and_polynomial_bounds → Fin n), Nat.card linear_recurrence_and_polynomial_bounds = ideal_geometry_conjectures.ideal_transcendence_degree q ∧
      AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s))) := by
  classical
  let xC : Fin n → MvPolynomial (Fin n) ℂ ⧸ q := fun i => Ideal.Quotient.mk q (MvPolynomial.X i)
  haveI : FaithfulSMul ℂ (MvPolynomial (Fin n) ℂ ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range xC)) (MvPolynomial (Fin n) ℂ ⧸ q) := by
    constructor
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmem : Ideal.Quotient.mk q F ∈ Algebra.adjoin ℂ (Set.range xC) := by
      rw [← aeval_quotient_eq_mk_polynomial_specialization, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin ℂ (Set.range xC))
  obtain ⟨linear_recurrence_and_polynomial_bounds, hSC, hB⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range xC)
  haveI : Finite linear_recurrence_and_polynomial_bounds := ((Set.finite_range xC).subset hSC).to_subtype
  have hdim : ideal_geometry_conjectures.ideal_transcendence_degree q = Nat.card linear_recurrence_and_polynomial_bounds := by
    unfold ideal_geometry_conjectures.ideal_transcendence_degree
    rw [← hB.cardinalMk_eq_trdeg]
    rfl
  let g : linear_recurrence_and_polynomial_bounds → Fin n := fun s => (hSC s.2).choose
  have hg : ∀ s, xC (g s) = s := fun s => (hSC s.2).choose_spec
  have h5 : (fun s => xC (g s)) = ((↑) : linear_recurrence_and_polynomial_bounds → MvPolynomial (Fin n) ℂ ⧸ q) := funext hg
  refine ⟨linear_recurrence_and_polynomial_bounds, inferInstance, g, hdim.symm, ?_⟩
  show AlgebraicIndependent ℂ (fun s => xC (g s))
  rw [h5]
  exact hB.1

theorem reduce_to_single_pivot {n : ℕ} (matrix_right_inverse : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ))
    {linear_recurrence_and_polynomial_bounds : Type} (g : linear_recurrence_and_polynomial_bounds → Fin n)
    (hC : AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s)))) :
    AlgebraicIndependent matrix_right_inverse (fun s => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap matrix_right_inverse ℂ))) (MvPolynomial.X (g s))) := by
  rw [algebraicIndependent_iff] at hC ⊢
  intro P hP
  have h1 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap matrix_right_inverse ℂ))) (MvPolynomial.X i))
      (MvPolynomial.rename g P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    exact hP
  rw [aeval_quotient_eq_mk_polynomial_specialization, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h4 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk q (MvPolynomial.X i))
      (MvPolynomial.rename g (MvPolynomial.map (algebraMap matrix_right_inverse ℂ) P)) = 0 := by
    rw [← MvPolynomial.map_rename, aeval_quotient_eq_mk_polynomial_specialization]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [MvPolynomial.aeval_rename] at h4
  have reduction_coordinate_height_dichotomy := hC _ h4
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [reduction_coordinate_height_dichotomy, map_zero])

theorem adjoin_fraction_ring_is_algebraic {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (boolean_component_weight : ∀ a : A, a ∈ Algebra.adjoin K (Set.range v)) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))))
      (FractionRing A) := by
  have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈
      IntermediateField.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    intro c
    apply IntermediateField.algebra_adjoin_le_adjoin
    have h1 : (IsScalarTower.toAlgHom K A (FractionRing A)) c ∈
        (Algebra.adjoin K (Set.range v)).map (IsScalarTower.toAlgHom K A (FractionRing A)) :=
      Subalgebra.mem_map.2 ⟨c, boolean_component_weight c, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
    exact h1
  have htop : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (hmem a) (hmem b)
  apply IntermediateField.isAlgebraic_adjoin_iff_top.1
  constructor
  intro z
  have hz : z ∈ IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    rw [htop]; exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))))

theorem exists_embedding_preserving_independence (h3a : countable_field_transcendence_bound) (b_norm_bound : lie_element_determined_by_data) (matrix_right_inverse : IntermediateField ℚ ℂ) (from_membership : Countable matrix_right_inverse)
    {L : Type} [Field L] [Algebra matrix_right_inverse L] {n : ℕ} (shifted_weierstrass_p_weierstrass_curve_parametrization : Fin n → L)
    [Algebra.IsAlgebraic (Algebra.adjoin matrix_right_inverse (Set.range shifted_weierstrass_p_weierstrass_curve_parametrization)) L] {linear_recurrence_and_polynomial_bounds : Type} (g : linear_recurrence_and_polynomial_bounds → Fin n)
    (hu : AlgebraicIndependent matrix_right_inverse (fun s => shifted_weierstrass_p_weierstrass_curve_parametrization (g s))) :
    ∃ ι : L →ₐ[matrix_right_inverse] ℂ, AlgebraicIndependent matrix_right_inverse (fun s => ι (shifted_weierstrass_p_weierstrass_curve_parametrization (g s))) := by
  classical
  obtain ⟨u, transcendence_basis_implies_intermediate_field_generation, hut, select_local_pick_structure⟩ := exists_isTranscendenceBasis_between (R := matrix_right_inverse)
    (Set.range (fun s => shifted_weierstrass_p_weierstrass_curve_parametrization (g s))) (Set.range shifted_weierstrass_p_weierstrass_curve_parametrization) (by rintro _ ⟨s, rfl⟩; exact ⟨g s, rfl⟩)
    hu.to_subtype_range
  haveI : Finite u := ((Set.finite_range shifted_weierstrass_p_weierstrass_curve_parametrization).subset hut).to_subtype
  let e : u ≃ Fin (Nat.card u) := Finite.equivFin u
  let b : Fin (Nat.card u) → L := fun j => (e.symm j : L)
  have hb : AlgebraicIndependent matrix_right_inverse b := select_local_pick_structure.1.comp e.symm e.symm.injective
  have computable_bound_existence_established : Set.range b = Set.range ((↑) : u → L) := e.symm.surjective.range_comp _
  have h_is_algebraic_5 : Algebra.IsAlgebraic (IntermediateField.adjoin matrix_right_inverse (Set.range b)) L := by
    rw [computable_bound_existence_established]
    exact select_local_pick_structure.isAlgebraic_field
  obtain ⟨t, ht⟩ := h3a matrix_right_inverse from_membership (Nat.card u)
  obtain ⟨ι, hι⟩ := b_norm_bound matrix_right_inverse L (Nat.card u) b hb h_is_algebraic_5 t ht
  have hmem : ∀ s, shifted_weierstrass_p_weierstrass_curve_parametrization (g s) ∈ u := fun s => transcendence_basis_implies_intermediate_field_generation ⟨s, rfl⟩
  let φ : linear_recurrence_and_polynomial_bounds → Fin (Nat.card u) := fun s => e ⟨shifted_weierstrass_p_weierstrass_curve_parametrization (g s), hmem s⟩
  have hφ : Function.Injective φ := by
    intro s s' h
    have h1 := e.injective h
    have h2 : shifted_weierstrass_p_weierstrass_curve_parametrization (g s) = shifted_weierstrass_p_weierstrass_curve_parametrization (g s') := congrArg Subtype.val h1
    exact hu.injective h2
  have hxφ : ∀ s, ι (shifted_weierstrass_p_weierstrass_curve_parametrization (g s)) = t (φ s) := by
    intro s
    rw [← hι (φ s)]
    have hb' : b (φ s) = shifted_weierstrass_p_weierstrass_curve_parametrization (g s) := by
      show ((e.symm (e ⟨shifted_weierstrass_p_weierstrass_curve_parametrization (g s), hmem s⟩) : u) : L) = shifted_weierstrass_p_weierstrass_curve_parametrization (g s)
      rw [Equiv.symm_apply_apply]
    rw [hb']
  have h3 : (fun s => ι (shifted_weierstrass_p_weierstrass_curve_parametrization (g s))) = t ∘ φ := funext hxφ
  refine ⟨ι, ?_⟩
  rw [h3]
  exact ht.comp φ hφ

theorem algebraic_independent_fraction_ring {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (h : AlgebraicIndependent K v) :
    AlgebraicIndependent K (fun i => algebraMap A (FractionRing A) (v i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A (FractionRing A)) (IsFractionRing.injective A _)

theorem aeval_commutes_with_fraction_ring_hom {K A B : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [CommRing B]
    [Algebra K B] {σ : Type} (v : σ → A) (ι : FractionRing A →ₐ[K] B) (F : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => ι (algebraMap A (FractionRing A) (v i))) F =
      ι (algebraMap A (FractionRing A) (MvPolynomial.aeval v F)) :=
  (DFunLike.congr_fun (MvPolynomial.comp_aeval v (ι.comp (IsScalarTower.toAlgHom K A
    (FractionRing A)))) F).symm

theorem prime_ideal_point_separation (h3a : countable_field_transcendence_bound) (b_norm_bound : lie_element_determined_by_data) {n : ℕ} (matrix_right_inverse : IntermediateField ℚ ℂ)
    (from_membership : Countable matrix_right_inverse) (p : Ideal (MvPolynomial (Fin n) matrix_right_inverse)) [p.IsPrime]
    {linear_recurrence_and_polynomial_bounds : Type} (g : linear_recurrence_and_polynomial_bounds → Fin n)
    (hind : AlgebraicIndependent matrix_right_inverse (fun s => Ideal.Quotient.mk p (MvPolynomial.X (g s)))) :
    ∃ x : Fin n → ℂ, (∀ F : MvPolynomial (Fin n) matrix_right_inverse, MvPolynomial.aeval x F = 0 → F ∈ p) ∧
      (∀ F ∈ p, MvPolynomial.aeval x F = 0) ∧ AlgebraicIndependent matrix_right_inverse (fun s => x (g s)) := by
  classical
  haveI := adjoin_fraction_ring_is_algebraic (K := matrix_right_inverse) (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) (by
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aeval_quotient_eq_mk_polynomial_specialization, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨F, rfl⟩)
  have hu := algebraic_independent_fraction_ring (K := matrix_right_inverse) _ hind
  obtain ⟨ι, hι⟩ := exists_embedding_preserving_independence h3a b_norm_bound matrix_right_inverse from_membership
    (fun i => algebraMap (MvPolynomial (Fin n) matrix_right_inverse ⧸ p) (FractionRing (MvPolynomial (Fin n) matrix_right_inverse ⧸ p))
      (Ideal.Quotient.mk p (MvPolynomial.X i))) g hu
  have hax : ∀ F : MvPolynomial (Fin n) matrix_right_inverse,
      MvPolynomial.aeval (fun i => ι (algebraMap (MvPolynomial (Fin n) matrix_right_inverse ⧸ p)
        (FractionRing (MvPolynomial (Fin n) matrix_right_inverse ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i)))) F =
        ι (algebraMap (MvPolynomial (Fin n) matrix_right_inverse ⧸ p) (FractionRing (MvPolynomial (Fin n) matrix_right_inverse ⧸ p))
          (Ideal.Quotient.mk p F)) := by
    intro F
    rw [aeval_commutes_with_fraction_ring_hom, aeval_quotient_eq_mk_polynomial_specialization]
  refine ⟨fun i => ι (algebraMap (MvPolynomial (Fin n) matrix_right_inverse ⧸ p)
      (FractionRing (MvPolynomial (Fin n) matrix_right_inverse ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i))),
    fun F hF => ?_, fun F hF => ?_, hι⟩
  · rw [hax] at hF
    have h1 := ι.toRingHom.injective (hF.trans (map_zero ι).symm)
    have h2 : Ideal.Quotient.mk p F = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) matrix_right_inverse ⧸ p) _ (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  · rw [hax, Ideal.Quotient.eq_zero_iff_mem.2 hF, map_zero, map_zero]

theorem maximal_ideal_quotient (h3a : countable_field_transcendence_bound) (b_norm_bound : lie_element_determined_by_data) {n : ℕ} (matrix_right_inverse : IntermediateField ℚ ℂ)
    (from_membership : Countable matrix_right_inverse) (q : Ideal (MvPolynomial (Fin n) ℂ)) (hq : q.IsPrime)
    (log2_color_count : Finset (MvPolynomial (Fin n) ℂ))
    (hgs : Ideal.span (log2_color_count : Set (MvPolynomial (Fin n) ℂ)) = q)
    (hk : ∀ g ∈ log2_color_count, g ∈ Set.range (MvPolynomial.map (algebraMap matrix_right_inverse ℂ))) :
    ∃ x ∈ complex_affine_variety q, (∃ (linear_recurrence_and_polynomial_bounds : Type) (_ : Finite linear_recurrence_and_polynomial_bounds) (y : linear_recurrence_and_polynomial_bounds → Fin n), Nat.card linear_recurrence_and_polynomial_bounds = ideal_geometry_conjectures.ideal_transcendence_degree q ∧
        AlgebraicIndependent matrix_right_inverse (fun s => x (y s))) ∧
      ∀ F : MvPolynomial (Fin n) matrix_right_inverse, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap matrix_right_inverse ℂ) F ∈ q := by
  have : q.IsPrime := hq
  have : (q.comap (MvPolynomial.map (algebraMap matrix_right_inverse ℂ))).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨linear_recurrence_and_polynomial_bounds, hfin, g, hcard, hC⟩ := prime_ideal_transcendence_basis q
  obtain ⟨x, hrel, h_homogeneous_in_set, hind⟩ :=
    prime_ideal_point_separation h3a b_norm_bound matrix_right_inverse from_membership (q.comap (MvPolynomial.map (algebraMap matrix_right_inverse ℂ))) g (reduce_to_single_pivot matrix_right_inverse q g hC)
  refine ⟨x, ?_, ⟨linear_recurrence_and_polynomial_bounds, hfin, g, hcard, hind⟩, fun F hF => hrel F hF⟩
  intro F hF
  have hle : Ideal.span (log2_color_count : Set (MvPolynomial (Fin n) ℂ)) ≤
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    intro G hG
    obtain ⟨G', rfl⟩ := hk G hG
    have hG' : G' ∈ q.comap (MvPolynomial.map (algebraMap matrix_right_inverse ℂ)) := by
      rw [Ideal.mem_comap, ← hgs]
      exact Ideal.subset_span hG
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact h_homogeneous_in_set G' hG'
  rw [← hgs] at hF
  exact RingHom.mem_ker.1 (hle hF)

theorem prime_ideal_specialization_existence_from_hypotheses (h3a : countable_field_transcendence_bound) (b_norm_bound : lie_element_determined_by_data) : prime_ideal_specialization_existence := by
  intro n q hq K0 hK0
  classical
  obtain ⟨log2_color_count, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let algebraic_element : Finset ℂ := log2_color_count.biUnion (fun g => g.coeffs)
  let pure_shimura_bounds_composite_structure : Set ℂ := (K0 : Set ℂ) ∪ (algebraicClosure ℚ ℂ : Set ℂ) ∪ (algebraic_element : Set ℂ)
  let matrix_right_inverse : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ pure_shimura_bounds_composite_structure
  have pure_shimura_hypothesis : pure_shimura_bounds_composite_structure.Countable := by
    refine ((Set.countable_coe_iff.1 hK0).union ?_).union algebraic_element.countable_toSet
    exact (Algebraic.countable ℚ ℂ).mono
      (fun z hz => (abc_analytic_foundation.C.valuation_degree_torsion.algebraic_closure_element_is_integral z hz).isAlgebraic)
  have from_membership : Countable matrix_right_inverse := by
    have e : (matrix_right_inverse : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ pure_shimura_bounds_composite_structure) : Set ℂ) := by
      show ((matrix_right_inverse.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ pure_shimura_bounds_composite_structure)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ pure_shimura_bounds_composite_structure) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union pure_shimura_hypothesis)
    have h3 : ((matrix_right_inverse : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have k0_subset_adjoin : K0 ≤ matrix_right_inverse := fun z hz => IntermediateField.subset_adjoin ℚ pure_shimura_bounds_composite_structure (Or.inl (Or.inl hz))
  have h_top_le_preimage : algebraicClosure ℚ ℂ ≤ matrix_right_inverse :=
    fun z hz => IntermediateField.subset_adjoin ℚ pure_shimura_bounds_composite_structure (Or.inl (Or.inr hz))
  have hk : ∀ g ∈ log2_color_count, g ∈ Set.range (MvPolynomial.map (algebraMap matrix_right_inverse ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    have hc1 : c ∈ matrix_right_inverse :=
      IntermediateField.subset_adjoin ℚ pure_shimura_bounds_composite_structure (Or.inr (Finset.mem_biUnion.2 ⟨g, hg, hc⟩))
    exact ⟨⟨c, hc1⟩, rfl⟩
  obtain ⟨x, hx, ⟨linear_recurrence_and_polynomial_bounds, _, y, hcard, hind⟩, hrel⟩ := maximal_ideal_quotient h3a b_norm_bound matrix_right_inverse from_membership q hq log2_color_count hgs hk
  refine ⟨x, hx, ?_, ?_⟩
  · have h_indep_gen : AlgebraicIndependent K0 (fun s => x (y s)) := algebraic_independent_downward_subfield k0_subset_adjoin hind
    unfold ideal_geometry_conjectures.rank_in_subset
    rw [← hcard]
    calc ((Nat.card linear_recurrence_and_polynomial_bounds : ℕ) : ℕ∞) = ENat.card linear_recurrence_and_polynomial_bounds := (ENat.card_eq_coe_natCard linear_recurrence_and_polynomial_bounds).symm
      _ ≤ (Set.range (fun s => x (y s))).encard := h_indep_gen.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk (Set.range x) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun s => x (y s)), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨y s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h_indep_gen.to_subtype_range
  · intro F hF
    have h1 := hrel (MvPolynomial.map (IntermediateField.inclusion h_top_le_preimage : _ →+* matrix_right_inverse) F)
      (by rw [aeval_inclusion_compat h_top_le_preimage]; exact hF)
    rwa [map_inclusion_transitivity] at h1

end

end ideal_geometry_conjectures.Z.polynomial_specialization

namespace ideal_geometry_conjectures.Z.polynomial_specialization

open abc_analytic_foundation.P

noncomputable section

def const_ring_hom_polynomial_specialization : ℂ →+* main_hypotheses_bundle_automorphic_transfer_framework_2 where
  toFun := main_hypotheses_bundle_automorphic_transfer_framework_2.const
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem ev_const_eq_id (c : ℂ) : ev (const_ring_hom_polynomial_specialization c) = c := rfl

theorem ev_comp_const_eq_id : ev.comp const_ring_hom_polynomial_specialization = RingHom.id ℂ := RingHom.ext fun _ => rfl

theorem nonvanishing_eval_is_unit {f : main_hypotheses_bundle_automorphic_transfer_framework_2} (hf : ev f ≠ 0) : IsUnit f := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨k, u, hu, rfl⟩ := abc_analytic_foundation.P.poly_p_germ_ring_instance.2.1 f rational_in_zmultiples_implies_zero
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero, one_mul]; exact hu
  · exfalso
    apply hf
    rw [map_mul, map_pow, ev_identity_germ, zero_pow (Nat.pos_iff_ne_zero.1 hk), zero_mul]

theorem eval2_comp_ev_eq_aeval {kappa_injective σ : Type} [Field kappa_injective] [Algebra kappa_injective ℂ] (Y : σ → main_hypotheses_bundle_automorphic_transfer_framework_2) (F : MvPolynomial σ kappa_injective) :
    ev (MvPolynomial.eval₂ (const_ring_hom_polynomial_specialization.comp (algebraMap kappa_injective ℂ)) Y F) =
      MvPolynomial.aeval (fun i => ev (Y i)) F := by
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  rfl

theorem kappa_commutes_with_map (kappa_injective : Type) [Field kappa_injective] [Algebra kappa_injective ℂ] {n : ℕ} (x0 : Fin n → ℂ)
    (I : Finset (Fin n)) (hind : AlgebraicIndependent kappa_injective (fun i : I => x0 i))
    (Y : I → main_hypotheses_bundle_automorphic_transfer_framework_2) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ phi_is_nonzero : IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n))) →+* main_hypotheses_bundle_automorphic_transfer_framework_2,
      (∀ a, ev (phi_is_nonzero a) = a) ∧
      (∀ i : I, phi_is_nonzero ⟨x0 i, IntermediateField.subset_adjoin kappa_injective _ (Set.mem_image_of_mem x0 i.2)⟩ = Y i) ∧
      ∀ c : kappa_injective, phi_is_nonzero (algebraMap kappa_injective _ c) = const_ring_hom_polynomial_specialization (algebraMap kappa_injective ℂ c) := by
  classical
  have hK : IntermediateField.adjoin kappa_injective (Set.range (fun i : I => x0 i)) =
      IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n))) := by
    congr 1
    ext z
    simp
  let E : FractionRing (MvPolynomial I kappa_injective) ≃ₐ[kappa_injective] IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n))) :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq hK)
  have hE : ∀ F : MvPolynomial I kappa_injective,
      ((E (algebraMap (MvPolynomial I kappa_injective) (FractionRing (MvPolynomial I kappa_injective)) F) : ℂ)) =
        MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ((hind.aevalEquivField (algebraMap _ _ F) : ℂ)) = _
    exact hind.aevalEquivField_algebraMap_apply_coe F
  let ψ : MvPolynomial I kappa_injective →+* main_hypotheses_bundle_automorphic_transfer_framework_2 := MvPolynomial.eval₂Hom (const_ring_hom_polynomial_specialization.comp (algebraMap kappa_injective ℂ)) Y
  have hψ : ∀ F, ev (ψ F) = MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ev (MvPolynomial.eval₂ _ Y F) = _
    rw [eval2_comp_ev_eq_aeval]
    simp only [hY]
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial I kappa_injective), IsUnit (ψ y) := by
    intro y
    apply nonvanishing_eval_is_unit
    rw [hψ]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y ((algebraicIndependent_iff.1 hind) _ h0)
  let lift : FractionRing (MvPolynomial I kappa_injective) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I kappa_injective)) hunit
  have hlift : ∀ F, lift (algebraMap _ _ F) = ψ F := fun F => IsLocalization.lift_eq hunit F
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev.comp lift = (algebraMap (IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n)))) ℂ).comp
      (E : FractionRing (MvPolynomial I kappa_injective) →+* _) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial I kappa_injective))
    ext F
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
  refine ⟨lift.comp (E.symm : _ →+* FractionRing (MvPolynomial I kappa_injective)), fun a => ?_, fun i => ?_, fun c => ?_⟩
  · have h1 := RingHom.congr_fun homogeneous_form_eval_diophantine_approximation_main_2 (E.symm a)
    simp only [RingHom.comp_apply] at h1
    show ev (lift (E.symm a)) = (a : ℂ)
    rw [h1]
    show algebraMap _ ℂ (E (E.symm a)) = (a : ℂ)
    rw [AlgEquiv.apply_symm_apply]
    rfl
  · have h1 : E.symm ⟨x0 i, IntermediateField.subset_adjoin kappa_injective _ (Set.mem_image_of_mem x0 i.2)⟩ =
        algebraMap (MvPolynomial I kappa_injective) (FractionRing (MvPolynomial I kappa_injective)) (MvPolynomial.X i) := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [hE, MvPolynomial.aeval_X]
    rw [RingHom.comp_apply]
    erw [h1]
    rw [hlift]
    exact MvPolynomial.eval₂_X _ _ _
  · rw [RingHom.comp_apply]
    erw [AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply kappa_injective (MvPolynomial I kappa_injective) (FractionRing (MvPolynomial I kappa_injective)), hlift]
    exact MvPolynomial.eval₂_C _ _ _

end

end ideal_geometry_conjectures.Z.polynomial_specialization

namespace ideal_geometry_conjectures.Z.polynomial_specialization

open abc_analytic_foundation.P

noncomputable section

theorem finite_dim_adjoin_ring_hom_extension_with_evaluation {K1 : Type} [Field K1] [Algebra K1 ℂ] (L : IntermediateField K1 ℂ)
    [FiniteDimensional K1 L] (phi_is_nonzero : K1 →+* main_hypotheses_bundle_automorphic_transfer_framework_2) (phi_bound : ∀ a, ev (phi_is_nonzero a) = algebraMap K1 ℂ a) :
    ∃ η : L →+* main_hypotheses_bundle_automorphic_transfer_framework_2, (∀ z : L, ev (η z) = z) ∧ ∀ a : K1, η (algebraMap K1 L a) = phi_is_nonzero a := by
  haveI : CharZero K1 := ⟨fun a b h => by
    have h' := congrArg (algebraMap K1 ℂ) h
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  haveI : Algebra.IsSeparable K1 L := inferInstance
  let pb := Field.powerBasisOfFiniteOfSeparable K1 L
  let _ : Algebra K1 main_hypotheses_bundle_automorphic_transfer_framework_2 := phi_is_nonzero.toAlgebra
  have hint : IsIntegral K1 pb.gen := pb.isIntegral_gen
  have hsep : (minpoly K1 pb.gen).Separable := Algebra.IsSeparable.isSeparable K1 pb.gen
  have minpoly_map_eq : ((minpoly K1 pb.gen).map phi_is_nonzero).map ev =
      (minpoly K1 pb.gen).map (algebraMap K1 ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext phi_bound
  have bounded_integral_power_and_root : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).IsRoot (pb.gen : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 : (pb.gen : ℂ) = algebraMap L ℂ pb.gen := rfl
    rw [h1, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have kernel_nonzero : (minpoly K1 pb.gen).map (algebraMap K1 ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have h_nonzero_conductor : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).rootMultiplicity (pb.gen : ℂ) = 1 := by
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap K1 ℂ)) (pb.gen : ℂ)
    have h2 := (Polynomial.rootMultiplicity_pos kernel_nonzero).2 bounded_integral_power_and_root
    omega
  obtain ⟨y, hy0, hyr⟩ := abc_analytic_foundation.P.polynomial_q_identity ((minpoly K1 pb.gen).map phi_is_nonzero) (pb.gen : ℂ)
    (by rw [minpoly_map_eq]; exact h_nonzero_conductor)
  have hy : Polynomial.aeval y (minpoly K1 pb.gen) = 0 := by
    rw [Polynomial.aeval_def]
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hyr
    exact hyr
  let η := pb.lift y hy
  let eval_general : main_hypotheses_bundle_automorphic_transfer_framework_2 →ₐ[K1] ℂ := { ev with commutes' := fun a => phi_bound a }
  have ring_hom_ext_via_adic_hausdorff : eval_general.comp η = IsScalarTower.toAlgHom K1 L ℂ := by
    apply pb.algHom_ext
    show ev (η pb.gen) = (pb.gen : ℂ)
    rw [pb.lift_gen]
    exact hy0
  refine ⟨η.toRingHom, fun z => ?_, fun a => η.commutes a⟩
  exact DFunLike.congr_fun ring_hom_ext_via_adic_hausdorff z

theorem alg_indep_full_extension_preserves_relations (kappa_injective : Type) [Field kappa_injective] [Algebra kappa_injective ℂ] {n : ℕ} (x0 : Fin n → ℂ) (I : Finset (Fin n))
    (hind : AlgebraicIndependent kappa_injective (fun i : I => x0 i))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n)))) (x0 i))
    (Y : I → main_hypotheses_bundle_automorphic_transfer_framework_2) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ Z : Fin n → main_hypotheses_bundle_automorphic_transfer_framework_2, (∀ i : I, Z i = Y i) ∧ (∀ i, ev (Z i) = x0 i) ∧
      ∀ F : MvPolynomial (Fin n) kappa_injective, MvPolynomial.aeval x0 F = 0 →
        MvPolynomial.eval₂ (const_ring_hom_polynomial_specialization.comp (algebraMap kappa_injective ℂ)) Z F = 0 := by
  classical
  obtain ⟨phi_is_nonzero, h_witness_75, h_phi_2, hφc⟩ := kappa_commutes_with_map kappa_injective x0 I hind Y hY
  let L : IntermediateField (IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n)))) ℂ :=
    IntermediateField.adjoin (IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n)))) (Set.range x0)
  haveI : FiniteDimensional (IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n)))) L :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      obtain ⟨i, rfl⟩ := hz
      exact (halg i).isIntegral)
  obtain ⟨η, h_eta_5, h_coeff_eq_10⟩ := finite_dim_adjoin_ring_hom_extension_with_evaluation L phi_is_nonzero h_witness_75
  have hmem : ∀ i, x0 i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let Z : Fin n → main_hypotheses_bundle_automorphic_transfer_framework_2 := fun i => η ⟨x0 i, hmem i⟩
  refine ⟨Z, fun i => ?_, fun i => h_eta_5 _, fun F hF => ?_⟩
  · have h1 : (⟨x0 i, hmem i⟩ : L) = algebraMap (IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n)))) L
        ⟨x0 i, IntermediateField.subset_adjoin kappa_injective _ (Set.mem_image_of_mem x0 i.2)⟩ := Subtype.ext rfl
    show η ⟨x0 i, hmem i⟩ = Y i
    rw [h1, h_coeff_eq_10, h_phi_2]
  · let ρ : MvPolynomial (Fin n) kappa_injective →+* L := MvPolynomial.eval₂Hom
      ((algebraMap (IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n)))) L).comp
        (algebraMap kappa_injective (IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n)))))) (fun i => ⟨x0 i, hmem i⟩)
    have hρ : (algebraMap L ℂ).comp ρ = (MvPolynomial.aeval x0).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    have hθ : (MvPolynomial.eval₂Hom (const_ring_hom_polynomial_specialization.comp (algebraMap kappa_injective ℂ)) Z) = η.comp ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        show const_ring_hom_polynomial_specialization (algebraMap kappa_injective ℂ c) = η (ρ (MvPolynomial.C c))
        rw [show ρ (MvPolynomial.C c) = algebraMap _ L
          (algebraMap kappa_injective (IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n)))) c) from
            MvPolynomial.eval₂_C _ _ _, h_coeff_eq_10, hφc]
      · intro i
        rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        show Z i = η (ρ (MvPolynomial.X i))
        rw [show ρ (MvPolynomial.X i) = ⟨x0 i, hmem i⟩ from MvPolynomial.eval₂_X _ _ _]
    have h0 : ρ F = 0 := by
      apply Subtype.ext
      have h2 := RingHom.congr_fun hρ F
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      rw [show ((ρ F : L) : ℂ) = algebraMap L ℂ (ρ F) from rfl, h2, hF]
      rfl
    have h3 := RingHom.congr_fun hθ F
    rw [RingHom.comp_apply, h0, map_zero] at h3
    exact h3

end

end ideal_geometry_conjectures.Z.polynomial_specialization

namespace ideal_geometry_conjectures.Z.polynomial_specialization

open abc_analytic_foundation.P Filter Topology

noncomputable section

theorem j_function_agreement {z : ℂ} (hz : 0 < z.im) : ideal_geometry_conjectures.upper_half_part z = abc_analytic_foundation.upper_half_part z := by
  unfold ideal_geometry_conjectures.upper_half_part abc_analytic_foundation.upper_half_part
  rw [dif_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem upper_half_plane_lift_analytic_at_positive_imaginary {z0 : ℂ} (norm_nonneg_z : 0 < z0.im) :
    AnalyticAt ℂ (fun s => ideal_geometry_conjectures.upper_half_part (z0 + s)) 0 := by
  have h := abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.analytic_at_point_in_upper_half_plane (z0 := z0) norm_nonneg_z
  refine h.congr ?_
  have hT : Tendsto (fun s : ℂ => z0 + s) (𝓝 0) (𝓝 z0) := by
    simpa using (continuous_const_add z0).tendsto 0
  filter_upwards [hT.eventually ((abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor).mem_nhds norm_nonneg_z)] with s hs
  exact (j_function_agreement hs).symm

theorem mv_poly_aeval_as_eval2 {kappa_injective σ : Type} [Field kappa_injective] [Algebra kappa_injective ℂ] (H : σ → ℂ → ℂ)
    (F : MvPolynomial σ kappa_injective) :
    (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : germ_at_zero) =
      MvPolynomial.eval₂ ((main_hypotheses_bundle_automorphic_transfer_framework_2.subtype.comp const_ring_hom_polynomial_specialization).comp (algebraMap kappa_injective ℂ))
        (fun k => ((H k : ℂ → ℂ) : germ_at_zero)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add]
    rw [← hp, ← hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [← hp]
    rfl

theorem mv_poly_aeval_analytic {kappa_injective σ : Type} [Field kappa_injective] [Algebra kappa_injective ℂ] (H : σ → ℂ → ℂ) (u : ℂ)
    (hH : ∀ k, AnalyticAt ℂ (H k) u) (F : MvPolynomial σ kappa_injective) :
    AnalyticAt ℂ (fun v => MvPolynomial.aeval (fun k => H k v) F) u := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hH i)

theorem nonvanishing_derivative_upper_half {z0 : ℂ} (norm_nonneg_z : 0 < z0.im) (x : ℂ)
    (A : AnalyticAt ℂ (fun s => ideal_geometry_conjectures.upper_half_part (z0 + s) - x) 0) :
    analytic_germ_fundamentals.germ_of_analytic_at_zero (fun s => ideal_geometry_conjectures.upper_half_part (z0 + s) - x) A ≠ 0 := by
  intro h0
  have h1 : (fun s => ideal_geometry_conjectures.upper_half_part (z0 + s) - x) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := by
    have h2 := analytic_germ_fundamentals.germ_of_analytic_eq_near_zero _ A
    rw [h0] at h2
    have h3 : of_Over_pair (0 : main_hypotheses_bundle_automorphic_transfer_framework_2) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := Germ.coe_eq.1 (representative_coeq (0 : main_hypotheses_bundle_automorphic_transfer_framework_2))
    exact h2.symm.trans h3
  have h3 : ∀ᶠ w in 𝓝 z0, abc_analytic_foundation.upper_half_part w = (fun _ => x) w := by
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      simpa using (continuous_sub_right z0).tendsto z0
    filter_upwards [hT.eventually h1, (abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor).mem_nhds norm_nonneg_z] with w hw im_ne_zero_x
    simp only [Pi.zero_apply, add_sub_cancel] at hw
    rw [← j_function_agreement im_ne_zero_x]
    exact sub_eq_zero.1 hw
  have hAn : AnalyticOnNhd ℂ abc_analytic_foundation.upper_half_part abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
    intro z hz
    have h4 := abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.analytic_at_point_in_upper_half_plane hz
    have h5 : AnalyticAt ℂ (fun w => abc_analytic_foundation.upper_half_part (z + (w - z))) z :=
      h4.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
    simpa using h5
  have q_exists := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_preconnected_abc_covering_taylor norm_nonneg_z h3
  obtain ⟨w, hw, kernel_nonzero⟩ := abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.j1_function_surjective_onto_c abc_analytic_foundation.J.bad_event_condition_holds x
  exact kernel_nonzero (q_exists hw)

end

end ideal_geometry_conjectures.Z.polynomial_specialization

namespace ideal_geometry_conjectures.Z.polynomial_specialization

open abc_analytic_foundation.P Filter Topology

noncomputable section

theorem local_inversion_upper_half {z0 : ℂ} (norm_nonneg_z : 0 < z0.im) (x : ℂ) (hx : ideal_geometry_conjectures.upper_half_part z0 = x) (automorphic_transfer : main_hypotheses_bundle_automorphic_transfer_framework_2)
    (one_point_weighted_sum_probabilistic_independence_bounds : ev automorphic_transfer = x) (H : ℂ → ℂ) (hH : of_Over_pair automorphic_transfer =ᶠ[𝓝 0] H) :
    ∃ (m : ℕ+) (analytic_map : ℂ → ℂ), AnalyticAt ℂ analytic_map 0 ∧ analytic_map 0 = 0 ∧
      ∀ᶠ u in 𝓝 0, ideal_geometry_conjectures.upper_half_part (z0 + analytic_map u) = H (u ^ (m : ℕ)) := by
  have hA : AnalyticAt ℂ (fun s => ideal_geometry_conjectures.upper_half_part (z0 + s) - x) 0 :=
    (upper_half_plane_lift_analytic_at_positive_imaginary norm_nonneg_z).sub analyticAt_const
  let h := analytic_germ_fundamentals.germ_of_analytic_at_zero (fun s => ideal_geometry_conjectures.upper_half_part (z0 + s) - x) hA
  let y := automorphic_transfer - const_ring_hom_polynomial_specialization x
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := nonvanishing_derivative_upper_half norm_nonneg_z x hA
  have ring_hom_exists : ev h = 0 := by
    show ideal_geometry_conjectures.upper_half_part (z0 + 0) - x = 0
    rw [add_zero, hx, sub_self]
  have h_ev_eq_3 : ev y = 0 := by
    show ev (automorphic_transfer - const_ring_hom_polynomial_specialization x) = 0
    rw [map_sub, one_point_weighted_sum_probabilistic_independence_bounds, ev_const_eq_id, sub_self]
  obtain ⟨m, ψ, psi_zero_eq, hcomp⟩ := abc_analytic_foundation.P.valuation_zero_divisor_factorization_result h y height_bound_with_discriminant_height_and_lattice_definitions ring_hom_exists h_ev_eq_3
  obtain ⟨analytic_map, h_measurable_rep, fl_psi_eq_phi, measurable_rep⟩ := analytic_germ_fundamentals.tov_nonempty ψ
  refine ⟨m, analytic_map, h_measurable_rep, measurable_rep.trans psi_zero_eq, ?_⟩
  have h1 : of_Over_pair h =ᶠ[𝓝 0] (fun s => ideal_geometry_conjectures.upper_half_part (z0 + s) - x) := analytic_germ_fundamentals.germ_of_analytic_eq_near_zero _ _
  have hT : Tendsto analytic_map (𝓝 0) (𝓝 0) := by
    have h2 := h_measurable_rep.continuousAt.tendsto
    rwa [measurable_rep, psi_zero_eq] at h2
  have h_support_finite_4 : Tendsto (of_Over_pair ψ) (𝓝 0) (𝓝 0) := hT.congr' fl_psi_eq_phi.symm
  have h2 : ∀ᶠ s in 𝓝 0, of_Over_pair h (of_Over_pair ψ s) = ideal_geometry_conjectures.upper_half_part (z0 + of_Over_pair ψ s) - x := h_support_finite_4.eventually h1
  have h3 : of_Over_pair (sc_implies m y) =ᶠ[𝓝 0] fun s => of_Over_pair y (s ^ (m : ℕ)) := analytic_germ_fundamentals.germ_comp_pow_eq m y
  have h4 : of_Over_pair y =ᶠ[𝓝 0] fun u => H u - x := by
    apply Germ.coe_eq.1
    rw [representative_coeq]
    show ((automorphic_transfer : germ_at_zero) - ((const_ring_hom_polynomial_specialization x : main_hypotheses_bundle_automorphic_transfer_framework_2) : germ_at_zero)) = _
    rw [← representative_coeq automorphic_transfer, Germ.coe_eq.2 hH]
    rfl
  have h5 : ∀ᶠ s in 𝓝 0, of_Over_pair y (s ^ (m : ℕ)) = H (s ^ (m : ℕ)) - x :=
    (tendsto_pow_at_zero m).eventually h4
  filter_upwards [hcomp, h2, h3, h5, fl_psi_eq_phi] with s a b c d e'
  have reduction_coordinate_height_dichotomy := b.symm.trans (a.trans (c.trans d))
  rw [e'] at reduction_coordinate_height_dichotomy
  exact sub_left_injective reduction_coordinate_height_dichotomy

end

end ideal_geometry_conjectures.Z.polynomial_specialization

namespace ideal_geometry_conjectures.Z.polynomial_specialization

open abc_analytic_foundation.P Filter Topology

noncomputable section

theorem analytic_cohomological_bound_main : ideal_geometry_conjectures.Z.iterated_tower_bounds := by
  intro kappa_injective _ _ n x0 I _ hind halg
  classical
  choose τ hτ using fun i => abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 (x0 i)
  let z0 : Fin n → ℂ := fun i => (τ i : ℂ)
  have norm_nonneg_z : ∀ i, 0 < (z0 i).im := fun i => (τ i).im_pos
  have h_upper_half : ∀ i, ideal_geometry_conjectures.upper_half_part (z0 i) = x0 i := by
    intro i
    show ideal_geometry_conjectures.upper_half_part (τ i : ℂ) = x0 i
    rw [j_function_agreement (τ i).coe_im_pos, abc_analytic_foundation.j_invariant_coeq]
    exact hτ i
  let Y : I → main_hypotheses_bundle_automorphic_transfer_framework_2 := fun i => analytic_germ_fundamentals.germ_of_analytic_at_zero (fun s => ideal_geometry_conjectures.upper_half_part (z0 i + s)) (upper_half_plane_lift_analytic_at_positive_imaginary (norm_nonneg_z i))
  have hY : ∀ i : I, ev (Y i) = x0 i := fun i => by
    show ideal_geometry_conjectures.upper_half_part (z0 i + 0) = x0 i
    rw [add_zero, h_upper_half]
  obtain ⟨Z, morphism_eq_z, morphism_eq, h_factorization_7⟩ := alg_indep_full_extension_preserves_relations kappa_injective x0 I hind halg Y hY
  choose H h_existence h_measurable_rep_2 h_alg_indep_apply using fun k => analytic_germ_fundamentals.tov_nonempty (Z k)
  have h_condition_3 : ∀ k : Fin n, ∃ (m : ℕ+) (analytic_map : ℂ → ℂ), AnalyticAt ℂ analytic_map 0 ∧ analytic_map 0 = 0 ∧
      (k ∈ I → m = 1 ∧ analytic_map = id) ∧ ∀ᶠ u in 𝓝 0, ideal_geometry_conjectures.upper_half_part (z0 k + analytic_map u) = H k (u ^ (m : ℕ)) := by
    intro k
    by_cases hk : k ∈ I
    · refine ⟨1, id, analyticAt_id, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      have h1 : of_Over_pair (Z k) =ᶠ[𝓝 0] fun s => ideal_geometry_conjectures.upper_half_part (z0 k + s) := by
        rw [show Z k = Y ⟨k, hk⟩ from morphism_eq_z ⟨k, hk⟩]
        exact analytic_germ_fundamentals.germ_of_analytic_eq_near_zero _ _
      filter_upwards [h1.symm.trans (h_measurable_rep_2 k)] with u hu
      simpa using hu
    · obtain ⟨m, analytic_map, hg, hg0, homogeneous_form_eval_diophantine_approximation_main_2⟩ :=
        local_inversion_upper_half (norm_nonneg_z k) (x0 k) (h_upper_half k) (Z k) (morphism_eq k) (H k) (h_measurable_rep_2 k)
      exact ⟨m, analytic_map, hg, hg0, fun h => absurd h hk, homogeneous_form_eval_diophantine_approximation_main_2⟩
  choose m analytic_map h_measurable_rep measurable_rep hI homogeneous_form_eval_diophantine_approximation_main_2 using h_condition_3
  let e : ℕ := ∏ k, (m k : ℕ)
  have mem_map_witness : ∀ k, (m k : ℕ) ∣ e := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have he0 : 0 < e := Finset.prod_pos (fun k _ => (m k).pos)
  let mod_p_ring_hom : Fin n → ℕ := fun k => e / (m k : ℕ)
  have hq : ∀ k, mod_p_ring_hom k * (m k : ℕ) = e := fun k => Nat.div_mul_cancel (mem_map_witness k)
  have zero_character_bounded_denominator : ∀ k, 0 < mod_p_ring_hom k := fun k => Nat.div_pos (Nat.le_of_dvd he0 (mem_map_witness k)) (m k).pos
  let expression_valuation_geometric_conditions_7 : Fin n → ℂ → ℂ := fun k s => z0 k + analytic_map k (s ^ mod_p_ring_hom k)
  have h_depends_on_7 : ∀ k ∈ I, ∀ s, expression_valuation_geometric_conditions_7 k s = z0 k + s ^ e := by
    intro k hk s
    obtain ⟨h1, h2⟩ := hI k hk
    have h3 : mod_p_ring_hom k = e := by
      have h4 := hq k
      rw [h1, PNat.one_coe, mul_one] at h4
      exact h4
    show z0 k + analytic_map k (s ^ mod_p_ring_hom k) = _
    rw [h2, h3]
    rfl
  have hT : ∀ k, Tendsto (fun s : ℂ => s ^ mod_p_ring_hom k) (𝓝 0) (𝓝 0) := fun k => by
    have h1 := (continuous_pow (mod_p_ring_hom k)).tendsto (0 : ℂ)
    rwa [zero_pow (zero_character_bounded_denominator k).ne'] at h1
  have h_analytic_at_zero_2 : ∀ k, AnalyticAt ℂ (expression_valuation_geometric_conditions_7 k) 0 := fun k =>
    analyticAt_const.add ((h_measurable_rep k).comp_of_eq (analyticAt_id.pow _) (by simp [(zero_character_bounded_denominator k).ne']))
  have h_z_nonneg : ∀ k, expression_valuation_geometric_conditions_7 k 0 = z0 k := fun k => by simp [expression_valuation_geometric_conditions_7, zero_pow (zero_character_bounded_denominator k).ne', measurable_rep k]
  have h_upper_half_eq : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), ideal_geometry_conjectures.upper_half_part (expression_valuation_geometric_conditions_7 k s) = H k (s ^ e) := by
    intro k
    filter_upwards [(hT k).eventually (homogeneous_form_eval_diophantine_approximation_main_2 k)] with s hs
    rw [← pow_mul, hq k] at hs
    exact hs
  have hIm : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (expression_valuation_geometric_conditions_7 k s).im := by
    intro k
    have h1 : ∀ᶠ w in 𝓝 (expression_valuation_geometric_conditions_7 k 0), 0 < w.im :=
      (abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor).mem_nhds (by rw [h_z_nonneg]; exact norm_nonneg_z k)
    exact (h_analytic_at_zero_2 k).continuousAt.tendsto.eventually h1
  obtain ⟨r, hr, h_analytic_ball⟩ : ∃ r > 0, ∀ u ∈ Metric.ball (0 : ℂ) r, ∀ k, AnalyticAt ℂ (H k) u :=
    Metric.eventually_nhds_iff_ball.1
      (Filter.eventually_all.2 (fun k => (h_existence k).eventually_analyticAt))
  have h_eventually_ball_2 : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r := by
    have h_one_le_t_pow_2 : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 0) := by
      have h1 := (continuous_pow e).tendsto (0 : ℂ)
      rwa [zero_pow he0.ne'] at h1
    exact h_one_le_t_pow_2.eventually (Metric.ball_mem_nhds 0 hr)
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r ∧
      ∀ k, (ideal_geometry_conjectures.upper_half_part (expression_valuation_geometric_conditions_7 k s) = H k (s ^ e) ∧ 0 < (expression_valuation_geometric_conditions_7 k s).im ∧ AnalyticAt ℂ (expression_valuation_geometric_conditions_7 k) s) :=
    h_eventually_ball_2.and (Filter.eventually_all.2 fun k =>
      (h_upper_half_eq k).and ((hIm k).and (h_analytic_at_zero_2 k).eventually_analyticAt))
  obtain ⟨δ, hδ, h_eventually_ball⟩ := Metric.eventually_nhds_iff_ball.1 cubic_diophantine_bound_for_helper_fn
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hball : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ((ρ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hρ ht.1)]
    calc ρ * t < ρ * 1 := mul_lt_mul_of_pos_left ht.2 hρ
      _ = ρ := mul_one ρ
      _ < δ := half_lt_self hδ
  let z : Fin n → unit_interval → ℂ := fun k t => expression_valuation_geometric_conditions_7 k ((ρ * (t : ℝ) : ℝ) : ℂ)
  have hQ : ∀ (F : MvPolynomial (Fin n) kappa_injective) (t : unit_interval),
      MvPolynomial.aeval (fun i => ideal_geometry_conjectures.upper_half_part (z i t)) F =
        MvPolynomial.aeval (fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e)) F := by
    intro F t
    have h1 := h_eventually_ball _ (hball t t.2)
    have h2 : (fun i => ideal_geometry_conjectures.upper_half_part (z i t)) = fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e) :=
      funext fun k => (h1.2 k).1
    rw [h2]
  refine ⟨z, fun k => ?_, fun k t => ((h_eventually_ball _ (hball t t.2)).2 k).2.1,
    fun F => ⟨fun hF => ?_, fun hF => ?_⟩, fun i hi => ?_, fun i hi i' hi' => ?_⟩
  · refine ⟨fun t : ℝ => expression_valuation_geometric_conditions_7 k ((ρ * t : ℝ) : ℂ), fun t ht => ?_, fun t => rfl⟩
    have h1 : AnalyticAt ℂ (expression_valuation_geometric_conditions_7 k) ((ρ * t : ℝ) : ℂ) := ((h_eventually_ball _ (hball t ht)).2 k).2.2
    have h2 : AnalyticAt ℝ (fun t : ℝ => ((ρ * t : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.comp (g := expression_valuation_geometric_conditions_7 k) (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ)) h1.restrictScalars h2
  · have hcont : ContinuousAt (fun u => MvPolynomial.aeval (fun k => H k u) F) 0 :=
      (mv_poly_aeval_analytic H 0 (fun k => h_existence k) F).continuousAt
    let G : ℝ → ℂ := fun t => MvPolynomial.aeval (fun k => H k (((ρ * t : ℝ) : ℂ) ^ e)) F
    have opaque_X_property_from_group_data : ContinuousAt (fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) 0 :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow e).continuousAt
    have h_analytic_closure : ((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e = 0 := by simp [zero_pow he0.ne']
    have h_continuous_on_3 : ContinuousAt G 0 := ContinuousAt.comp_of_eq (g := fun u => MvPolynomial.aeval (fun k => H k u) F)
      (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) hcont opaque_X_property_from_group_data h_analytic_closure
    have h_min_spec : G 0 = 0 := by
      have h1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := h_continuous_on_3.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ((hQ F ⟨t, ht⟩).symm.trans (hF ⟨t, ht⟩)).symm
      exact tendsto_nhds_unique h1 h2
    have h3 : G 0 = MvPolynomial.aeval x0 F := by
      show MvPolynomial.aeval (fun k => H k (((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e)) F = _
      rw [h_analytic_closure]
      have h4 : (fun k => H k 0) = x0 := funext fun k => by rw [h_alg_indep_apply k, morphism_eq k]
      rw [h4]
    rw [← h3]
    exact h_min_spec
  · have germ_eq_f : (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : germ_at_zero) =
        ((0 : ℂ → ℂ) : germ_at_zero) := by
      rw [mv_poly_aeval_as_eval2]
      have h1 : (fun k => ((H k : ℂ → ℂ) : germ_at_zero)) = fun k => ((Z k : main_hypotheses_bundle_automorphic_transfer_framework_2) : germ_at_zero) := by
        funext k
        rw [← representative_coeq (Z k)]
        exact (Germ.coe_eq.2 (h_measurable_rep_2 k)).symm
      rw [h1]
      have h2 := MvPolynomial.eval₂_comp_left main_hypotheses_bundle_automorphic_transfer_framework_2.subtype (const_ring_hom_polynomial_specialization.comp (algebraMap kappa_injective ℂ)) Z F
      rw [h_factorization_7 F hF, map_zero] at h2
      exact h2.symm
    have house_zero_eq_zero_house_function_and_theta_polynomials : (fun u => MvPolynomial.aeval (fun k => H k u) F) =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
      Germ.coe_eq.1 germ_eq_f
    have han : AnalyticOnNhd ℂ (fun u => MvPolynomial.aeval (fun k => H k u) F)
        (Metric.ball 0 r) := fun u hu => mv_poly_aeval_analytic H u (fun k => h_analytic_ball u hu k) F
    have q_exists := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) house_zero_eq_zero_house_function_and_theta_polynomials
    intro t
    rw [hQ F t]
    exact q_exists (h_eventually_ball _ (hball t t.2)).1
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩
    show expression_valuation_geometric_conditions_7 i ((ρ * (1 / 2 : ℝ) : ℝ) : ℂ) ≠ expression_valuation_geometric_conditions_7 i ((ρ * (1 / 4 : ℝ) : ℝ) : ℂ)
    rw [h_depends_on_7 i hi, h_depends_on_7 i hi]
    intro h
    have h1 := add_left_cancel h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h1
    have h2 : (ρ * (1 / 4 : ℝ)) ^ e < (ρ * (1 / 2 : ℝ)) ^ e :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) he0.ne'
    linarith
  · refine ⟨z0 i - z0 i', fun t => ?_⟩
    show expression_valuation_geometric_conditions_7 i _ - expression_valuation_geometric_conditions_7 i' _ = _
    rw [h_depends_on_7 i hi, h_depends_on_7 i' hi']
    ring

end

end ideal_geometry_conjectures.Z.polynomial_specialization

namespace ideal_geometry_conjectures.Z.polynomial_specialization

theorem prime_ideal_specialization_existence_main : ideal_geometry_conjectures.Z.prime_ideal_specialization_existence := prime_ideal_specialization_existence_from_hypotheses ideal_geometry_conjectures.Z.complex_endomorphism_extension.countable_field_transcendence_bound_result ideal_geometry_conjectures.Z.complex_endomorphism_extension.algebraic_independent_extension_to_complex_result

end ideal_geometry_conjectures.Z.polynomial_specialization
