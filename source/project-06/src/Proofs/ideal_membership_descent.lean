module
public import Proofs.witt_vector_coeff_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section interval_difference_bound
variable {F Ω V : Type}

private def mv_polynomial_map_linear_number_field_approximation_and_witt_vectors [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

private theorem mv_polynomial_map_linear_coeff_number_field_approximation_and_witt_vectors [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (mv_polynomial_map_linear_number_field_approximation_and_witt_vectors l q).coeff n = l (q.coeff n) :=
  rfl

private theorem mv_polynomial_map_linear_mul_compat_number_field_approximation_and_witt_vectors [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    mv_polynomial_map_linear_number_field_approximation_and_witt_vectors l (c * map (algebraMap F Ω) g) = mv_polynomial_map_linear_number_field_approximation_and_witt_vectors l c * g := by
  classical
  ext n
  rw [mv_polynomial_map_linear_coeff_number_field_approximation_and_witt_vectors, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, mv_polynomial_map_linear_coeff_number_field_approximation_and_witt_vectors, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

open Classical in
private theorem mv_polynomial_field_let_opaque [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (mv_polynomial_map_linear_number_field_approximation_and_witt_vectors (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, mv_polynomial_map_linear_coeff_number_field_approximation_and_witt_vectors, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]

open Classical in
private theorem ideal_membership_descent_number_field_approximation_and_witt_vectors [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (mv_polynomial_map_linear_number_field_approximation_and_witt_vectors (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [mv_polynomial_field_let_opaque (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨mv_polynomial_map_linear_number_field_approximation_and_witt_vectors (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← mv_polynomial_map_linear_mul_compat_number_field_approximation_and_witt_vectors, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, mv_polynomial_map_linear_mul_compat_number_field_approximation_and_witt_vectors]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))

end interval_difference_bound

section scaling_bound_with_height_control
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]

omit [IsDomain R] [IsFractionRing R F] in
private theorem scalar_mul_coefficient_integrality (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have ext_implies_cohomological_dimension_growth_bound : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ ext_implies_cohomological_dimension_growth_bound
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr

open Classical in
private theorem ideal_membership_descent_localization (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    scalar_mul_coefficient_integrality (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have corollary_Q : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr corollary_Q) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))

end scaling_bound_with_height_control

open Classical in
private theorem ideal_membership_descent_injective {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have is_unit_preserved_under_ring_map : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have h_sum_elim_eq : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext is_unit_preserved_under_ring_map
  rw [is_unit_preserved_under_ring_map, h_sum_elim_eq] at hmem
  obtain ⟨q, hq, h_prod_mem⟩ := ideal_membership_descent_number_field_approximation_and_witt_vectors
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, h_in_subfield_gen⟩ := ideal_membership_descent_localization S f₀ q a hq h_prod_mem
  exact ⟨t, by rwa [hcomp] at ht, h_in_subfield_gen⟩

section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)

private def fin_functor_inclusion (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) (h : v.1.1 ∈ T) : tree_node_tree_pullback_submodule fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩

private def fin_functor_projection (w : tree_node_tree_pullback_submodule fun _ : T => m + 1) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩

private def mv_polynomial_algebra_extension [DecidableEq ι] :
    MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (fin_functor_inclusion T v h)) else X v

private def eval_rename_ring_hom :
    MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : T => m + 1) K) →+*
      MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) K :=
  eval₂Hom (rename (fin_functor_projection T)).toRingHom X

private theorem eval_rename_ring_hom_left_inv [DecidableEq ι] (q : MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) K) :
    eval_rename_ring_hom T (mv_polynomial_algebra_extension T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mv_polynomial_algebra_extension, eval_rename_ring_hom, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mv_polynomial_algebra_extension, eval_rename_ring_hom, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [mv_polynomial_algebra_extension, eval_rename_ring_hom, h]

end Variables

private theorem ev_coeff_at_X {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : tree_truncation_data p ι S) (v : tree_node_tree_pullback_submodule d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem eval_map_rename_commute {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : tree_truncation_data p ι Ω)
    (q : MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) K) :
    witt_aeval_substitution T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mv_polynomial_algebra_extension T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [witt_aeval_substitution, mv_polynomial_algebra_extension, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [witt_aeval_substitution, witt_eval_coeff, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        mv_polynomial_algebra_extension, fin_functor_inclusion, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (ev_coeff_at_X K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [witt_aeval_substitution, mv_polynomial_algebra_extension, h]

private theorem eval_nested_polynomial_commute {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : tree_truncation_data p ι Ω)
    (u : MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (eval_rename_ring_hom T u) =
      eval (witt_eval_coeff x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (fin_functor_projection T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, ev_coeff_at_X]
      rfl
    simp only [eval_rename_ring_hom, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [eval_rename_ring_hom, ev, witt_eval_coeff]

theorem ideal_membership_transfer_instance : ideal_membership_transfer_number_field_approximation_and_witt_vectors := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, h_in_subfield_gen⟩ := ideal_membership_descent_injective
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (mv_polynomial_algebra_extension T '' G) (mv_polynomial_algebra_extension T f) s
    (witt_eval_coeff x) hs (by
      have h_sum_elim_eq : ⇑(witt_aeval_substitution T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mv_polynomial_algebra_extension T q) :=
        funext (eval_map_rename_commute T x)
      rw [h_sum_elim_eq] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨eval_rename_ring_hom T t, ?_, ?_⟩
  · rw [eval_nested_polynomial_commute]
    exact ht
  · have h := Ideal.mem_map_of_mem (eval_rename_ring_hom T) h_in_subfield_gen
    rw [Ideal.map_span, Set.image_image] at h
    simp only [eval_rename_ring_hom_left_inv, Set.image_id'] at h
    rwa [map_mul, eval_rename_ring_hom_left_inv] at h

end bounded_height_framework.V.four_distinct_indices
