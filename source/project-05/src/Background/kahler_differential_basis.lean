import Mathlib

namespace ideal_sheaf_smooth_resolution
namespace integral_closure_kahler_differential

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]

section Coord

variable [Algebra (MvPolynomial ι k) S]

noncomputable def mv_polynomial_var_image (i : ι) : S := algebraMap (MvPolynomial ι k) S (MvPolynomial.X i)

theorem eq_algebraMap_X (i : ι) :
    mv_polynomial_var_image k ι S i = algebraMap (MvPolynomial ι k) S (MvPolynomial.X i) := rfl

end Coord

section Main

variable [Algebra (MvPolynomial ι k) S] [Algebra k S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

include ι

private theorem kaehler_differential_basis_exists_integral_closure_kahler_differential :
    ∃ b : Module.Basis ι S (KaehlerDifferential k S),
      ∀ i : ι, b i = KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i) := by
  have h : IsBaseChange S (KaehlerDifferential.map k k (MvPolynomial ι k) S) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial ι k) S
  refine ⟨(Algebra.TensorProduct.basis S
    (KaehlerDifferential.mvPolynomialBasis k ι)).map h.equiv, fun i => ?_⟩
  simp only [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, IsBaseChange.equiv_tmul, one_smul,
    KaehlerDifferential.map_D]
  rfl

noncomputable def kaehler_differential_basis_integral_closure_kahler_differential : Module.Basis ι S (KaehlerDifferential k S) :=
  (kaehler_differential_basis_exists_integral_closure_kahler_differential k ι S).choose

@[simp] theorem kaehler_differential_basis_apply (i : ι) :
    kaehler_differential_basis_integral_closure_kahler_differential k ι S i = KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i) :=
  (kaehler_differential_basis_exists_integral_closure_kahler_differential k ι S).choose_spec i

theorem kaehler_differential_free : Module.Free S (KaehlerDifferential k S) :=
  Module.Free.of_basis (kaehler_differential_basis_integral_closure_kahler_differential k ι S)

theorem kaehler_differential_finite [Finite ι] : Module.Finite S (KaehlerDifferential k S) :=
  Module.Finite.of_basis (kaehler_differential_basis_integral_closure_kahler_differential k ι S)

theorem kaehler_differential_finite_presentation [Finite ι] :
    Module.FinitePresentation S (KaehlerDifferential k S) := by
  have : Module.Free S (KaehlerDifferential k S) := kaehler_differential_free k ι S
  have : Module.Finite S (KaehlerDifferential k S) := kaehler_differential_finite k ι S
  apply Module.finitePresentation_of_projective

private noncomputable def kaehler_differential_coordinate (i : ι) (s : S) : S :=
  (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S s) i

private theorem kaehler_differential_coordinate_additive (i : ι) :
    ∀ x y : S, kaehler_differential_coordinate k ι S i (x + y) = kaehler_differential_coordinate k ι S i x + kaehler_differential_coordinate k ι S i y := by
  intro x y
  show (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S (x + y)) i
      = (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S x) i
        + (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S y) i
  rw [map_add, map_add, Finsupp.add_apply]

private theorem kaehler_differential_coordinate_smul (i : ι) :
    ∀ (c : k) (x : S),
      kaehler_differential_coordinate k ι S i (c • x) = (RingHom.id k) c • kaehler_differential_coordinate k ι S i x := by
  intro c x
  have h1 : c • x = algebraMap k S c * x := Algebra.smul_def c x
  have h2 : KaehlerDifferential.D k S (c • x)
      = algebraMap k S c • KaehlerDifferential.D k S x := by
    rw [h1, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  show (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S (c • x)) i
      = c • (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S x) i
  rw [h2, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ← Algebra.smul_def]

private noncomputable def kaehler_differential_coordinate_linear_map (i : ι) : S →ₗ[k] S where
  toFun := kaehler_differential_coordinate k ι S i
  map_add' := kaehler_differential_coordinate_additive k ι S i
  map_smul' := kaehler_differential_coordinate_smul k ι S i

private theorem kaehler_differential_coordinate_leibniz (i : ι) :
    ∀ a b : S, kaehler_differential_coordinate_linear_map k ι S i (a * b)
      = a • kaehler_differential_coordinate_linear_map k ι S i b + b • kaehler_differential_coordinate_linear_map k ι S i a := by
  intro a b
  have h : KaehlerDifferential.D k S (a * b)
      = a • KaehlerDifferential.D k S b + b • KaehlerDifferential.D k S a :=
    (KaehlerDifferential.D k S).leibniz a b
  have h2 : (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S (a * b)) i
      = a * (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S b) i
        + b * (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S a) i := by
    rw [h, map_add, Finsupp.add_apply, LinearEquiv.map_smul, LinearEquiv.map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact h2

noncomputable def kaehler_differential_derivation (i : ι) : Derivation k S S :=
  Derivation.mk' (kaehler_differential_coordinate_linear_map k ι S i) (kaehler_differential_coordinate_leibniz k ι S i)

theorem kaehler_differential_derivation_apply (i : ι) (s : S) :
    kaehler_differential_derivation k ι S i s = (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S s) i := rfl

@[simp] theorem kaehler_differential_derivation_on_generators [DecidableEq ι] (i j : ι) :
    kaehler_differential_derivation k ι S i (mv_polynomial_var_image k ι S j) = if i = j then (1 : S) else 0 := by
  rw [kaehler_differential_derivation_apply, ← kaehler_differential_basis_apply k ι S j, Module.Basis.repr_self,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem kaehler_differential_derivation_diagonal (i : ι) :
    kaehler_differential_derivation k ι S i (mv_polynomial_var_image k ι S i) = 1 := by
  rw [kaehler_differential_derivation_apply, ← kaehler_differential_basis_apply k ι S i, Module.Basis.repr_self,
    Finsupp.single_eq_same]

theorem kaehler_differential_derivation_off_diagonal (i j : ι) (h : i ≠ j) :
    kaehler_differential_derivation k ι S i (mv_polynomial_var_image k ι S j) = 0 := by
  classical
  rw [kaehler_differential_derivation_on_generators k ι S i j, if_neg h]

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem sum_smul_deriv_apply (c : ι → S) (f : ι → Derivation k S S)
    (s : S) (t : Finset ι) :
    (∑ i ∈ t, c i • f i) s = ∑ i ∈ t, c i * f i s := by
  induction t using Finset.cons_induction_on
  · simp
  · rename_i a u hu ih
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    rfl

theorem derivations_spanned_by_basis [Finite ι] :
    Submodule.span S (Set.range (kaehler_differential_derivation k ι S)) = (⊤ : Submodule S (Derivation k S S)) := by
  obtain ⟨hι⟩ := nonempty_fintype ι
  refine Submodule.eq_top_iff'.mpr fun D => ?_
  have key : D = ∑ i : ι, D (mv_polynomial_var_image k ι S i) • kaehler_differential_derivation k ι S i := by
    ext s
    have h1 : ∑ i : ι, kaehler_differential_derivation k ι S i s • KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i)
        = KaehlerDifferential.D k S s := by
      rw [← Module.Basis.sum_repr (kaehler_differential_basis_integral_closure_kahler_differential k ι S) (KaehlerDifferential.D k S s)]
      exact Finset.sum_congr rfl fun i _ => by rw [kaehler_differential_basis_apply, kaehler_differential_derivation_apply]
    have h2 : D.liftKaehlerDifferential
        (∑ i : ι, kaehler_differential_derivation k ι S i s • KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i))
        = D.liftKaehlerDifferential (KaehlerDifferential.D k S s) := by rw [h1]
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D] at h2
    rw [sum_smul_deriv_apply, ← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [key]
  exact sum_mem fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem derivation_basis_expansion_integral_closure_kahler_differential [Fintype ι] (D : Derivation k S S) :
    D = ∑ i : ι, D (mv_polynomial_var_image k ι S i) • kaehler_differential_derivation k ι S i := by
  ext s
  have hsum : (∑ i : ι, D (mv_polynomial_var_image k ι S i) • kaehler_differential_derivation k ι S i) s
      = ∑ i : ι, D (mv_polynomial_var_image k ι S i) * kaehler_differential_derivation k ι S i s :=
    sum_smul_deriv_apply k ι S (fun i => D (mv_polynomial_var_image k ι S i))
      (kaehler_differential_derivation k ι S) s Finset.univ
  rw [hsum]
  have h1 : D s = D.liftKaehlerDifferential (KaehlerDifferential.D k S s) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]
  have h2 : KaehlerDifferential.D k S s
      = ∑ i : ι, (kaehler_differential_basis_integral_closure_kahler_differential k ι S).repr (KaehlerDifferential.D k S s) i
          • kaehler_differential_basis_integral_closure_kahler_differential k ι S i :=
    ((kaehler_differential_basis_integral_closure_kahler_differential k ι S).sum_repr (KaehlerDifferential.D k S s)).symm
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, kaehler_differential_basis_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul,
    ← kaehler_differential_derivation_apply]
  exact mul_comm _ _

private theorem derivation_module_basis_exists [Fintype ι] [DecidableEq ι] :
    ∃ b : Module.Basis ι S (Derivation k S S), ∀ i : ι, b i = kaehler_differential_derivation k ι S i := by
  have hli : LinearIndependent S (kaehler_differential_derivation k ι S) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have h0 : (∑ i ∈ s, g i • kaehler_differential_derivation k ι S i) (mv_polynomial_var_image k ι S j) = 0 := by
      rw [hg]
      simp
    rw [sum_smul_deriv_apply k ι S g (kaehler_differential_derivation k ι S)
      (mv_polynomial_var_image k ι S j) s] at h0
    have key : ∑ i ∈ s, g i * kaehler_differential_derivation k ι S i (mv_polynomial_var_image k ι S j)
        = g j * kaehler_differential_derivation k ι S j (mv_polynomial_var_image k ι S j) := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro i _ hij
        rw [kaehler_differential_derivation_off_diagonal k ι S i j hij, mul_zero]
      · intro hj'
        exact absurd hj hj'
    rw [key, kaehler_differential_derivation_diagonal, mul_one] at h0
    exact h0
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span S (Set.range (kaehler_differential_derivation k ι S)) :=
    (derivations_spanned_by_basis k ι S).ge
  exact ⟨Module.Basis.mk hli homogeneous_submodule_as_span, fun i => Module.Basis.mk_apply hli homogeneous_submodule_as_span i⟩

noncomputable def derivation_basis_integral_closure_kahler_differential [Fintype ι] [DecidableEq ι] :
    Module.Basis ι S (Derivation k S S) :=
  (derivation_module_basis_exists k ι S).choose

@[simp] theorem derivation_basis_apply [Fintype ι] [DecidableEq ι] (i : ι) :
    derivation_basis_integral_closure_kahler_differential k ι S i = kaehler_differential_derivation k ι S i :=
  (derivation_module_basis_exists k ι S).choose_spec i

theorem derivation_basis_repr [Fintype ι] [DecidableEq ι] (D : Derivation k S S) (i : ι) :
    (derivation_basis_integral_closure_kahler_differential k ι S).repr D i = D (mv_polynomial_var_image k ι S i) := by
  have hD : D = ∑ j : ι, D (mv_polynomial_var_image k ι S j) • derivation_basis_integral_closure_kahler_differential k ι S j := by
    simp only [derivation_basis_apply]
    exact derivation_basis_expansion_integral_closure_kahler_differential k ι S D
  conv_lhs => rw [hD]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Main

end integral_closure_kahler_differential
end ideal_sheaf_smooth_resolution
