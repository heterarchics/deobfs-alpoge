import Mathlib
import Background.kahler_differential_basis
import Background.kahler_diff_poly_basis
import Background.prime_ideal_intersection

open scoped TensorProduct

namespace ideal_sheaf_smooth_resolution
namespace integral_closure_kahler_differential

section h_section_38

private theorem minimal_spanning_subset_exists {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ι : Type*} [DecidableEq ι] (C : Set V) (tower_function_growth_tower_construction : ι → V) :
    ∀ (n : ℕ) (J : Finset ι), J.card ≤ n →
      Submodule.span K (C ∪ tower_function_growth_tower_construction '' (↑J : Set ι)) = ⊤ →
      ∃ J' : Finset ι, Submodule.span K (C ∪ tower_function_growth_tower_construction '' (↑J' : Set ι)) = ⊤ ∧
        ∀ j ∈ J', Submodule.span K (C ∪ tower_function_growth_tower_construction '' (↑(J'.erase j) : Set ι)) ≠ ⊤ := by
  intro n
  induction n with
  | zero =>
      intro J hcard left_kernel_of_one_minus_eps
      refine ⟨J, left_kernel_of_one_minus_eps, fun j hj => ?_⟩
      have hpos : 0 < J.card := Finset.card_pos.mpr ⟨j, hj⟩
      exact absurd hcard (by omega)
  | succ n ih =>
      intro J hcard left_kernel_of_one_minus_eps
      by_cases hs : ∃ j ∈ J, Submodule.span K (C ∪ tower_function_growth_tower_construction '' (↑(J.erase j) : Set ι)) = ⊤
      · obtain ⟨j, witness_exists_2, h_coset_prop⟩ := hs
        refine ih (J.erase j) ?_ h_coset_prop
        have hce : (J.erase j).card = J.card - 1 := Finset.card_erase_of_mem witness_exists_2
        omega
      · push Not at hs
        exact ⟨J, left_kernel_of_one_minus_eps, hs⟩

private theorem redundant_vector_removable_from_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} [DecidableEq ι] {C : Set V} {tower_function_growth_tower_construction : ι → V} {J : Finset ι} {ring_int_embedding : ι}
    (h_ideal_eq_9 : Submodule.span K (C ∪ tower_function_growth_tower_construction '' (↑J : Set ι)) = ⊤)
    (hb : tower_function_growth_tower_construction ring_int_embedding ∈ Submodule.span K (C ∪ tower_function_growth_tower_construction '' (↑(J.erase ring_int_embedding) : Set ι))) :
    Submodule.span K (C ∪ tower_function_growth_tower_construction '' (↑(J.erase ring_int_embedding) : Set ι)) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← h_ideal_eq_9, Submodule.span_le]
  rintro v (frame_derivative_formula | ⟨j, hj, rfl⟩)
  · exact Submodule.subset_span (Set.mem_union_left _ frame_derivative_formula)
  · by_cases j_eq_j_prime : j = ring_int_embedding
    · rw [j_eq_j_prime]
      exact hb
    · exact Submodule.subset_span (Set.mem_union_right _
        ⟨j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨j_eq_j_prime, Finset.mem_coe.mp hj⟩), rfl⟩)

theorem extend_linear_independent_to_basis {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (h : ℕ)
    (c : Fin h → V) (hc : LinearIndependent K c) :
    ∃ (J : Finset ι) (B : Module.Basis (Fin h ⊕ {j : ι // j ∈ J}) K V),
      (∀ i : Fin h, B (Sum.inl i) = c i) ∧
        ∀ j : {j : ι // j ∈ J}, B (Sum.inr j) = b (j : ι) := by
  classical
  have span_submodule : Submodule.span K
      (Set.range c ∪ (⇑b) '' (↑(Finset.univ : Finset ι) : Set ι)) = ⊤ := by
    refine le_antisymm le_top ?_
    have hsub : Set.range (⇑b) ⊆ Set.range c ∪ (⇑b) '' (↑(Finset.univ : Finset ι) : Set ι) := by
      rintro _ ⟨i, rfl⟩
      exact Set.mem_union_right _ ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
    calc (⊤ : Submodule K V) = Submodule.span K (Set.range (⇑b)) := b.span_eq.symm
      _ ≤ _ := Submodule.span_mono hsub
  obtain ⟨J, h_ideal_eq_9, h_j_prop⟩ :=
    minimal_spanning_subset_exists (K := K) (Set.range c) (⇑b)
      (Finset.univ : Finset ι).card Finset.univ le_rfl span_submodule
  have hrange : Set.range (Sum.elim c (fun j : {j : ι // j ∈ J} => b (j : ι)))
      = Set.range c ∪ (⇑b) '' (↑J : Set ι) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | inl i => exact Set.mem_union_left _ ⟨i, rfl⟩
      | inr j => exact Set.mem_union_right _ ⟨(j : ι), Finset.mem_coe.mpr j.2, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨j, Finset.mem_coe.mp hj⟩, rfl⟩
  have hli : LinearIndependent K (Sum.elim c (fun j : {j : ι // j ∈ J} => b (j : ι))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : (∑ i : Fin h, g (Sum.inl i) • c i)
        + (∑ j : {j : ι // j ∈ J}, g (Sum.inr j) • b (j : ι)) = 0 := by
      rw [Fintype.sum_sum_type] at hg
      exact hg
    have hz : ∀ j : {j : ι // j ∈ J}, g (Sum.inr j) = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨ring_int_embedding, hj0⟩ := hcon
      have hsplit : (∑ j : {j : ι // j ∈ J}, g (Sum.inr j) • b (j : ι))
          = g (Sum.inr ring_int_embedding) • b (ring_int_embedding : ι)
            + ∑ j ∈ Finset.univ.erase ring_int_embedding, g (Sum.inr j) • b (j : ι) :=
        (Finset.add_sum_erase Finset.univ
          (fun j : {j : ι // j ∈ J} => g (Sum.inr j) • b (j : ι)) (Finset.mem_univ ring_int_embedding)).symm
      rw [hsplit] at hg'
      have hA : (∑ i : Fin h, g (Sum.inl i) • c i)
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (ring_int_embedding : ι)) : Set ι)) := by
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)
      have hB : (∑ j ∈ Finset.univ.erase ring_int_embedding, g (Sum.inr j) • b (j : ι))
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (ring_int_embedding : ι)) : Set ι)) := by
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        have kernel_nonzero : (j : ι) ≠ (ring_int_embedding : ι) := by
          intro hh
          exact (Finset.ne_of_mem_erase hj) (Subtype.ext hh)
        exact Submodule.subset_span (Set.mem_union_right _
          ⟨(j : ι), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨kernel_nonzero, j.2⟩), rfl⟩)
      have vec_in_lifted_ideal : g (Sum.inr ring_int_embedding) • b (ring_int_embedding : ι)
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (ring_int_embedding : ι)) : Set ι)) := by
        have fiber_product_construction : g (Sum.inr ring_int_embedding) • b (ring_int_embedding : ι)
            = ((∑ i : Fin h, g (Sum.inl i) • c i)
                + (g (Sum.inr ring_int_embedding) • b (ring_int_embedding : ι)
                  + ∑ j ∈ Finset.univ.erase ring_int_embedding, g (Sum.inr j) • b (j : ι)))
              - (∑ i : Fin h, g (Sum.inl i) • c i)
              - ∑ j ∈ Finset.univ.erase ring_int_embedding, g (Sum.inr j) • b (j : ι) := by
          abel
        rw [fiber_product_construction, hg']
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.zero_mem _) hA) hB
      have h_b_eq_2 : b (ring_int_embedding : ι)
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (ring_int_embedding : ι)) : Set ι)) := by
        have aeval_homogeneous_scaling_span_integrality_transcendence := Submodule.smul_mem _ (g (Sum.inr ring_int_embedding))⁻¹ vec_in_lifted_ideal
        rwa [smul_smul, inv_mul_cancel₀ hj0, one_smul] at aeval_homogeneous_scaling_span_integrality_transcendence
      exact h_j_prop (ring_int_embedding : ι) ring_int_embedding.2 (redundant_vector_removable_from_span h_ideal_eq_9 h_b_eq_2)
    intro x
    cases x with
    | inl i =>
        have house_zero_eq_zero_house_function_and_theta_polynomials : (∑ j : {j : ι // j ∈ J}, g (Sum.inr j) • b (j : ι)) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hz j, zero_smul]
        rw [house_zero_eq_zero_house_function_and_theta_polynomials, add_zero] at hg'
        exact Fintype.linearIndependent_iff.mp hc (fun i => g (Sum.inl i)) hg' i
    | inr j => exact hz j
  have homogeneous_submodule_as_span : (⊤ : Submodule K V)
      ≤ Submodule.span K (Set.range (Sum.elim c (fun j : {j : ι // j ∈ J} => b (j : ι)))) := by
    rw [hrange]
    exact le_of_eq h_ideal_eq_9.symm
  refine ⟨J, Module.Basis.mk hli homogeneous_submodule_as_span, fun i => ?_, fun j => ?_⟩
  · exact Module.Basis.mk_apply hli homogeneous_submodule_as_span (Sum.inl i)
  · exact Module.Basis.mk_apply hli homogeneous_submodule_as_span (Sum.inr j)

end h_section_38

section section_def

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
  [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) S'] [Algebra S S']
  [IsScalarTower (MvPolynomial ι k) S S']

theorem algebra_map_commutes_with_construction (i : ι) :
    algebraMap S S' (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S' i := by
  rw [eq_algebraMap_X, eq_algebraMap_X]
  exact (IsScalarTower.algebraMap_apply (MvPolynomial ι k) S S' (MvPolynomial.X i)).symm

end section_def

section h_section_31

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
  (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
  [Algebra k S] [Algebra k S'] [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) S']
  [Algebra S S'] [IsScalarTower k (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S']
  [IsScalarTower k S S'] [IsScalarTower (MvPolynomial ι k) S S']
  [Algebra.FormallyEtale (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S']

private theorem kaehler_differential_map_repr_compat
    (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
    [Algebra k S] [Algebra k S'] [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) S']
    [Algebra S S'] [IsScalarTower k (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S']
    [IsScalarTower k S S'] [IsScalarTower (MvPolynomial ι k) S S']
    [Algebra.FormallyEtale (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S']
    (ω : KaehlerDifferential k S) (i : ι) :
    (kaehler_differential_basis_integral_closure_kahler_differential k ι S').repr (KaehlerDifferential.map k k S S' ω) i
      = algebraMap S S' ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr ω i) := by
  have hb : ∀ j : ι, KaehlerDifferential.map k k S S' (kaehler_differential_basis_integral_closure_kahler_differential k ι S j)
      = kaehler_differential_basis_integral_closure_kahler_differential k ι S' j := by
    intro j
    simp only [kaehler_differential_basis_apply, KaehlerDifferential.map_D,
      algebra_map_commutes_with_construction]
  have hω : ω = ∑ j : ι, (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr ω j • kaehler_differential_basis_integral_closure_kahler_differential k ι S j :=
    ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).sum_repr ω).symm
  have key : KaehlerDifferential.map k k S S' ω
      = ∑ j : ι, algebraMap S S' ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr ω j) • kaehler_differential_basis_integral_closure_kahler_differential k ι S' j := by
    conv_lhs => rw [hω]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, hb j]
    exact algebra_compatible_smul S' ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr ω j) (kaehler_differential_basis_integral_closure_kahler_differential k ι S' j)
  rw [key]
  simp only [Module.Basis.repr_sum_self]

theorem det_kahler_differential_compat (v : ι → S) :
    algebraMap S S' ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).det fun i : ι => KaehlerDifferential.D k S (v i)) =
      (kaehler_differential_basis_integral_closure_kahler_differential k ι S').det
        fun i : ι => KaehlerDifferential.D k S' (algebraMap S S' (v i)) := by
  have h_matrix_def_2 : (algebraMap S S').mapMatrix
        ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).toMatrix fun i : ι => KaehlerDifferential.D k S (v i))
      = (kaehler_differential_basis_integral_closure_kahler_differential k ι S').toMatrix
        fun i : ι => KaehlerDifferential.D k S' (algebraMap S S' (v i)) := by
    ext i j
    have h0 : KaehlerDifferential.D k S' (algebraMap S S' (v j))
        = KaehlerDifferential.map k k S S' (KaehlerDifferential.D k S (v j)) := by
      simp only [KaehlerDifferential.map_D]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply, h0]
    exact (kaehler_differential_map_repr_compat k ι S S' (KaehlerDifferential.D k S (v j)) i).symm
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det, h_matrix_def_2]

end h_section_31

section Criterion

theorem formally_etale_of_unit_det_kahler (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (T : Type*) [CommRing T] [Algebra k T] [Algebra (MvPolynomial ι k) T]
    [IsScalarTower k (MvPolynomial ι k) T] [Algebra.FormallySmooth k T]
    (e : Module.Basis ι T (KaehlerDifferential k T)) (w : ι → T)
    (hw : ∀ i : ι, w i = kahler_differential_polynomial_basis.mv_polynomial_var_image k ι T i)
    (det_bound_divisibility : IsUnit (e.det fun i : ι => KaehlerDifferential.D k T (w i))) :
    Algebra.FormallyEtale (MvPolynomial ι k) T := by
  have h_sum_elim_eq_2 : (fun i : ι => KaehlerDifferential.D k T (kahler_differential_polynomial_basis.mv_polynomial_var_image k ι T i)) =
      fun i : ι => KaehlerDifferential.D k T (w i) := by
    funext i
    rw [hw i]
  have h : IsUnit (e.det fun i : ι =>
      KaehlerDifferential.D k T (kahler_differential_polynomial_basis.mv_polynomial_var_image k ι T i)) := by
    rw [h_sum_elim_eq_2]
    exact det_bound_divisibility
  exact kahler_differential_polynomial_basis.formally_etale_of_det_unit k ι T e h

theorem formally_etale_instance_of_unit_det {k : Type*} [CommRing k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : Type*} [CommRing T] [Algebra k T] [Algebra.FormallySmooth k T]
    (e : Module.Basis ι T (KaehlerDifferential k T)) (w : ι → T)
    (det_bound_divisibility : IsUnit (e.det fun i : ι => KaehlerDifferential.D k T (w i))) :
    letI : Algebra (MvPolynomial ι k) T :=
      (MvPolynomial.aeval w : MvPolynomial ι k →ₐ[k] T).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial ι k) T := by
  let alg_structure : Algebra (MvPolynomial ι k) T :=
    (MvPolynomial.aeval w : MvPolynomial ι k →ₐ[k] T).toRingHom.toAlgebra
  have is_unit_preserved_under_ring_map : ∀ p : MvPolynomial ι k,
      algebraMap (MvPolynomial ι k) T p = MvPolynomial.aeval w p := fun _ => rfl
  have h_scalar_tower : IsScalarTower k (MvPolynomial ι k) T :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [is_unit_preserved_under_ring_map, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  show Algebra.FormallyEtale (MvPolynomial ι k) T
  refine formally_etale_of_unit_det_kahler k ι T e w (fun i => ?_) det_bound_divisibility
  show w i = algebraMap (MvPolynomial ι k) T (MvPolynomial.X i)
  rw [is_unit_preserved_under_ring_map, MvPolynomial.aeval_X]

end Criterion

section Generators

theorem span_eq_of_unit_scaling {A : Type*} [CommRing A] {n : ℕ}
    (y z c : Fin n → A) (hc : ∀ i, IsUnit (c i)) (hz : ∀ i, z i = y i * c i) :
    Ideal.span (Set.range z) = Ideal.span (Set.range y) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro w ⟨i, rfl⟩
    rw [SetLike.mem_coe, hz i]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro w ⟨i, rfl⟩
    obtain ⟨v, frame_derivative_formula⟩ := hc i
    have hy : y i = z i * (↑v⁻¹ : A) := by
      rw [hz i, ← frame_derivative_formula, mul_assoc, Units.mul_inv, mul_one]
    rw [SetLike.mem_coe, hy]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem lift_independent_kahler_to_local_ring (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S]
    (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (h : ℕ) (y : Fin h → A)
    (h_deformation : Ideal.span (Set.range y) = IsLocalRing.maximalIdeal A)
    (hindep : LinearIndependent (IsLocalRing.ResidueField A)
      fun i : Fin h =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) :
    ∃ s : Fin h → S,
      (∀ i : Fin h, s i ∈ q) ∧
      Ideal.span (Set.range fun i : Fin h => algebraMap S A (s i)) =
        IsLocalRing.maximalIdeal A ∧
      LinearIndependent (IsLocalRing.ResidueField A)
        fun i : Fin h =>
          (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (algebraMap S A (s i)) := by
  classical
  choose p hp using fun i : Fin h =>
    IsLocalization.surj (M := q.primeCompl) (S := A) (y i)
  obtain ⟨s, c, hcu, hmul⟩ : ∃ (s : Fin h → S) (c : Fin h → A),
      (∀ i, IsUnit (c i)) ∧ ∀ i, algebraMap S A (s i) = y i * c i :=
    ⟨fun i => (p i).1, fun i => algebraMap S A ((p i).2 : S),
      fun i => IsLocalization.map_units (M := q.primeCompl) (S := A) ((p i).2),
      fun i => (hp i).symm⟩
  have y_in_invertible_opens : ∀ i : Fin h, y i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    rw [← h_deformation]
    exact Ideal.subset_span ⟨i, rfl⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    by_contra hni
    have hunit : IsUnit (algebraMap S A (s i)) :=
      IsLocalization.map_units (M := q.primeCompl) (S := A) ⟨s i, hni⟩
    have hmem : algebraMap S A (s i) ∈ IsLocalRing.maximalIdeal A := by
      rw [hmul i]
      exact Ideal.mul_mem_right _ _ (y_in_invertible_opens i)
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem) hunit
  · refine Eq.trans ?_ h_deformation
    exact span_eq_of_unit_scaling y
      (fun i : Fin h => algebraMap S A (s i)) c hcu hmul
  · have kernel_nonzero : ∀ i : Fin h, IsLocalRing.residue A (c i) ≠ 0 := fun i =>
      ((hcu i).map (IsLocalRing.residue A)).ne_zero
    have h_sum_elim_eq_2 : (fun i : Fin h => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) =
        fun i : Fin h => IsLocalRing.residue A (c i) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) := by
      funext i
      rw [hmul i]
      exact KaehlerDifferential.kaehler_differential_mul_residue k A (y i) (c i) (y_in_invertible_opens i)
    have aeval_scaling_homogeneous_norm_and_integral_dependence : ((fun i : Fin h => Units.mk0 (IsLocalRing.residue A (c i)) (kernel_nonzero i)) •
        fun i : Fin h => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y i)) =
        fun i : Fin h => IsLocalRing.residue A (c i) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) := by
      funext i
      simp [Units.smul_def]
    have key := hindep.units_smul
      (fun i : Fin h => Units.mk0 (IsLocalRing.residue A (c i)) (kernel_nonzero i))
    rw [h_sum_elim_eq_2, ← aeval_scaling_homogeneous_norm_and_integral_dependence]
    exact key

end Generators

end integral_closure_kahler_differential
end ideal_sheaf_smooth_resolution
