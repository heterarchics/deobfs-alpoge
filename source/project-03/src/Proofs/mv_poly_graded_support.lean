module
public import Proofs.graded_flatness_complex
public import Proofs.boundary_map_complex
public import Proofs.coeff_support_inductive_step
public import Proofs.complex_boundary_chain_map
public import Mathlib.Algebra.DirectSum.Module

public section

noncomputable section

universe u

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial graded_complex

variable {ι B : Type u} [CommRing B]

private lemma laurent_coeff_support_preimage {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mv_polynomial_to_add_monoid_algebra_hom ι B p).coeff.support) : ∃ e ∈ p.support, finsupp_to_int_function_hom ι e = a := by
  classical
  simpa [mv_polynomial_to_add_monoid_algebra_hom] using Finsupp.mapDomain_support ha

private lemma image_has_finite_support_subset (J : Finset ι) (p : MvPolynomial ι B) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (mv_polynomial_to_add_monoid_algebra_hom ι B p) := by
  intro a ha i _
  obtain ⟨e, -, rfl⟩ := laurent_coeff_support_preimage ha
  simp [finsupp_to_int_function_hom]

private lemma zero_image_has_finite_support (J : Finset ι) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (0 : add_monoid_algebra_int_indexed ι B) := by
  intro a ha
  simp at ha

private lemma zero_image_has_degree_property [Fintype ι] (d : ℤ) :
    coeff_support_sum_eq d (0 : add_monoid_algebra_int_indexed ι B) := by
  intro a ha
  simp at ha

private lemma finsupp_to_laurent_injective : Function.Injective (finsupp_to_int_function_hom ι) := by
  intro e e' h
  ext i
  simpa [finsupp_to_int_function_hom] using congrFun h i

private lemma to_laurent_injective : Function.Injective (mv_polynomial_to_add_monoid_algebra_hom ι B) :=
  AddMonoidAlgebra.mapDomain_injective finsupp_to_laurent_injective

private lemma nonneg_laurent_is_polynomial [Finite ι] {g : add_monoid_algebra_int_indexed ι B} (hg : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 ∅ g) :
    ∃ p, mv_polynomial_to_add_monoid_algebra_hom ι B p = g := by
  refine ⟨AddMonoidAlgebra.comapDomain _ finsupp_to_laurent_injective g,
    AddMonoidAlgebra.mapDomain_comapDomain ?_ _⟩
  intro a ha
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [finsupp_to_int_function_hom, hg a ha i (Finset.notMem_empty i)]

private lemma degree_property_iff_homogeneous [Fintype ι] (p : MvPolynomial ι B) (d : ℤ) :
    coeff_support_sum_eq d (mv_polynomial_to_add_monoid_algebra_hom ι B p) ↔
      p ∈ if 0 ≤ d then homogeneousSubmodule ι B d.toNat else ⊥ := by
  classical
  have hsupp : (mv_polynomial_to_add_monoid_algebra_hom ι B p).coeff.support = p.support.image (finsupp_to_int_function_hom ι) :=
    Finsupp.mapDomain_support_of_injective finsupp_to_laurent_injective _
  have hsum (e : ι →₀ ℕ) : ∑ i, finsupp_to_int_function_hom ι e i = (e.degree : ℤ) := by
    simp [finsupp_to_int_function_hom, Finsupp.degree_eq_sum]
  have total_coeff_degree (e : ι →₀ ℕ) : e.degree = Finsupp.weight 1 e := by
    rw [Finsupp.degree_eq_weight_one]
    rfl
  simp only [coeff_support_sum_eq, hsupp, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hsum]
  split_ifs with hd
  · rw [mem_homogeneousSubmodule]
    refine ⟨fun h e he => ?_, fun h e he => ?_⟩
    · have := h e (mem_support_iff.2 he)
      rw [← total_coeff_degree]
      omega
    · have := h (mem_support_iff.1 he)
      rw [← total_coeff_degree] at this
      omega
  · rw [Submodule.mem_bot]
    refine ⟨fun h => ?_, fun h e he => ?_⟩
    · by_contra hp
      obtain ⟨e, he⟩ := support_nonempty.2 hp
      have := h e he
      omega
    · simp [h] at he

private def pi_map_poly_to_target (κ : Type*) : (κ → MvPolynomial ι B) →ₗ[B] κ → add_monoid_algebra_int_indexed ι B :=
  LinearMap.pi fun l =>
    AddMonoidAlgebra.mapDomainLinearMap B B (finsupp_to_int_function_hom ι) ∘ₗ LinearMap.proj l

private lemma pi_map_poly_to_target_eval {κ : Type*} (v : κ → MvPolynomial ι B) :
    pi_map_poly_to_target κ v = fun l => mv_polynomial_to_add_monoid_algebra_hom ι B (v l) :=
  rfl

private lemma coeff_zero_when_card_mismatch {κ : Type*} {n : ℕ} {c : Finset ι → κ → add_monoid_algebra_int_indexed ι B}
    (hc : uniform_card_and_degree n c) {J : Finset ι} (left_kernel_of_one_minus_eps : J.card ≠ n) : c J = 0 :=
  by_contra fun h => left_kernel_of_one_minus_eps (hc.card_eq J h)

private lemma coeff_zero_when_n_exceeds_fintype_card [Fintype ι] {κ : Type*} {n : ℕ}
    {c : Finset ι → κ → add_monoid_algebra_int_indexed ι B} (hc : uniform_card_and_degree n c) (hn : Fintype.card ι < n) :
    c = 0 :=
  funext fun J => coeff_zero_when_card_mismatch hc fun h => by
    have := Finset.card_le_univ J
    omega

private def finset_m_bius_linear_map [LinearOrder ι] (M : Type*) [AddCommGroup M] [Module B M] :
    (Finset ι → M) →ₗ[B] Finset ι → M where
  toFun := alternating_sum_over_subsets
  map_add' c c' := by
    ext J
    simp [alternating_sum_over_subsets, Finset.sum_add_distrib]
  map_smul' b c := by
    ext J
    simp [alternating_sum_over_subsets, Finset.smul_sum, smul_comm b]

private lemma mobius_single_empty_eval [LinearOrder ι] {M : Type*} [AddCommGroup M] (w : M)
    (J : Finset ι) : alternating_sum_over_subsets (Pi.single ∅ w) J = if J.card = 1 then w else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    simp [alternating_sum_over_subsets, Finset.filter_singleton]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Pi.single_eq_of_ne, smul_zero]
    intro he
    have h₁ := Finset.card_erase_of_mem hj
    have h₂ := Finset.card_pos.2 ⟨j, hj⟩
    rw [he, Finset.card_empty] at h₁
    omega

namespace graded_complex

variable (C : graded_complex ι B)

private def diff_matrix_linear_map_graded_complex_exactness : (Finset ι → Fin (C.rank 1) → add_monoid_algebra_int_indexed ι B) →ₗ[B]
    Finset ι → Fin (C.rank 0) → add_monoid_algebra_int_indexed ι B :=
  LinearMap.pi fun J =>
    ((Matrix.mulVecLin ((C.diff 0).map (mv_polynomial_to_add_monoid_algebra_hom ι B))).restrictScalars B) ∘ₗ LinearMap.proj J

private lemma diff_matrix_linear_map_eval (e : Finset ι → Fin (C.rank 1) → add_monoid_algebra_int_indexed ι B) :
    C.diff_matrix_linear_map_graded_complex_exactness e = C.apply_diff_matrix 0 e :=
  rfl

variable [Fintype ι]

private lemma mem_rank_j_submodule_iff {j : ℕ} {J : Finset ι} {d : ℤ}
    {v : Fin (C.rank j) → add_monoid_algebra_int_indexed ι B} :
    v ∈ C.graded_piece_submodule_graded_flatness_complex j J d ↔ ∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (v l) ∧ coeff_support_sum_eq (d - C.twist j l) (v l) :=
  Iff.rfl

private def graded_submodule_graded_complex_exactness (j n : ℕ) (m : ℤ) :
    Submodule B (Finset ι → Fin (C.rank j) → add_monoid_algebra_int_indexed ι B) :=
  Submodule.pi Set.univ fun J => if J.card = n then C.graded_piece_submodule_graded_flatness_complex j J m else ⊥

variable {C} in
private lemma mem_graded_submodule_iff {j n : ℕ} {m : ℤ}
    {c : Finset ι → Fin (C.rank j) → add_monoid_algebra_int_indexed ι B} :
    c ∈ C.graded_submodule_graded_complex_exactness j n m ↔ uniform_card_and_degree n c ∧ degree_shifted_by_twist (C.twist_shift j m) c := by
  simp only [graded_submodule_graded_complex_exactness, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨⟨fun J left_kernel_of_one_minus_eps => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;> have hc := h J <;>
      split_ifs at hc with hn
    · exact hn
    · exact absurd ((Submodule.mem_bot B).1 hc) left_kernel_of_one_minus_eps
    · exact (C.mem_rank_j_submodule_iff.1 hc l).1
    · simpa [(Submodule.mem_bot B).1 hc] using zero_image_has_finite_support J
    · exact (C.mem_rank_j_submodule_iff.1 hc l).2
    · simpa [(Submodule.mem_bot B).1 hc] using zero_image_has_degree_property _
  · rintro ⟨hc, hh⟩ J
    split_ifs with hn
    · exact fun l => ⟨hc.atom_in_empty_support J l, hh J l⟩
    · exact (Submodule.mem_bot B).2 (coeff_zero_when_card_mismatch hc hn)

private def boundary_submodule (n : ℕ) (m : ℤ) : Submodule B (C.graded_submodule_graded_complex_exactness 0 n m) :=
  ((C.graded_submodule_graded_complex_exactness 1 n m).map C.diff_matrix_linear_map_graded_complex_exactness).comap (C.graded_submodule_graded_complex_exactness 0 n m).subtype

private abbrev quotient_graded_module (n : ℕ) (m : ℤ) : Type u :=
  C.graded_submodule_graded_complex_exactness 0 n m ⧸ C.boundary_submodule n m

variable {C} in
private lemma quotient_subsingleton_small_index {m : ℤ} {p : ℕ} (hp : Fintype.card ι < p) :
    Subsingleton (C.quotient_graded_module p m) := by
  have : Subsingleton (C.graded_submodule_graded_complex_exactness 0 p m) := ⟨fun x y => Subtype.ext <| by
    rw [coeff_zero_when_n_exceeds_fintype_card (mem_graded_submodule_iff.1 x.2).1 hp,
      coeff_zero_when_n_exceeds_fintype_card (mem_graded_submodule_iff.1 y.2).1 hp]⟩
  exact (Submodule.mkQ_surjective _).subsingleton

private def dual_eval_hom (n : ℕ) (m : ℤ) (J : {J : Finset ι // J.card = n}) :
    C.graded_submodule_graded_complex_exactness 0 n m →ₗ[B] C.graded_piece_submodule_graded_flatness_complex 0 J.1 m :=
  ((LinearMap.proj J.1).comp (C.graded_submodule_graded_complex_exactness 0 n m).subtype).codRestrict _ fun c => by
    have := Submodule.mem_pi.1 c.2 J.1 (Set.mem_univ _)
    split_ifs at this with h
    · exact this
    · exact absurd J.2 h

private def quotient_component_map (n : ℕ) (m : ℤ) :
    C.graded_submodule_graded_complex_exactness 0 n m →ₗ[B] (J : {J : Finset ι // J.card = n}) → C.graded_piece_quotient J.1 m :=
  LinearMap.pi fun J => (Submodule.mkQ _) ∘ₗ C.dual_eval_hom n m J

private lemma quotient_component_map_surjective (n : ℕ) (m : ℤ) : Function.Surjective (C.quotient_component_map n m) := by
  classical
  intro g
  choose r hr using fun J => Submodule.mkQ_surjective _ (g J)
  have hmem : (fun K => if h : K.card = n then (r ⟨K, h⟩ : Fin (C.rank 0) → add_monoid_algebra_int_indexed ι B)
      else 0) ∈ C.graded_submodule_graded_complex_exactness 0 n m := by
    refine Submodule.mem_pi.2 fun K _ => ?_
    dsimp only
    split_ifs with h
    · exact (r ⟨K, h⟩).2
    · exact zero_mem _
  refine ⟨⟨_, hmem⟩, funext fun J => ?_⟩
  rw [← hr J]
  simp only [quotient_component_map, LinearMap.pi_apply, LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  simp only [dual_eval_hom, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  split_ifs with h
  · rfl
  · exact absurd J.2 h

private lemma quotient_component_map_ker (n : ℕ) (m : ℤ) :
    LinearMap.ker (C.quotient_component_map n m) = C.boundary_submodule n m := by
  classical
  ext ⟨c, hc⟩
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have left_kernel_of_one_minus_eps : ∀ J : {J : Finset ι // J.card = n}, ∃ u ∈ C.graded_piece_submodule_graded_flatness_complex 1 J.1 m,
        ((C.diff 0).map (mv_polynomial_to_add_monoid_algebra_hom ι B)).mulVec u = c J.1 := by
      intro J
      have := congrFun h J
      simp only [quotient_component_map, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.mem_map] at this
      exact this
    choose u hu huc using left_kernel_of_one_minus_eps
    refine Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨fun K => if h : K.card = n then u ⟨K, h⟩ else 0, ?_, funext fun K => ?_⟩)
    · refine Submodule.mem_pi.2 fun K _ => ?_
      split_ifs with h
      · exact hu _
      · exact zero_mem _
    · rw [diff_matrix_linear_map_eval, apply_diff_matrix]
      split_ifs with h
      · exact huc ⟨K, h⟩
      · simp [coeff_zero_when_card_mismatch (mem_graded_submodule_iff.1 hc).1 h]
  · intro h
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h)
    funext J
    simp only [quotient_component_map, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨e J.1, ?_, ?_⟩
    · have := Submodule.mem_pi.1 he J.1 (Set.mem_univ _)
      split_ifs at this with h'
      · exact this
      · exact absurd J.2 h'
    · exact congrFun hce J.1

variable {C}

private lemma quotient_flat {m : ℤ}
    (flat_graded_quotient : ∀ J : Finset ι, J.Nonempty → Module.Flat B (C.graded_piece_quotient J m)) {p : ℕ}
    (hp : 1 ≤ p) : Module.Flat B (C.quotient_graded_module p m) := by
  classical
  have (J : {J : Finset ι // J.card = p}) : Module.Flat B (C.graded_piece_quotient J.1 m) :=
    flat_graded_quotient J.1 (Finset.card_pos.1 (by rw [J.2]; omega))
  exact Module.Flat.of_linearEquiv
    (((Submodule.quotEquivOfEq _ _ (C.quotient_component_map_ker p m).symm).trans
      ((C.quotient_component_map p m).quotKerEquivOfSurjective (C.quotient_component_map_surjective p m))).trans
      (DirectSum.linearEquivFunOnFintype B _ _).symm)

variable (C)

variable [LinearOrder ι]

private lemma shift_preserves_graded {j n : ℕ} {m : ℤ} {c : Finset ι → Fin (C.rank j) → add_monoid_algebra_int_indexed ι B}
    (hc : c ∈ C.graded_submodule_graded_complex_exactness j n m) : alternating_sum_over_subsets c ∈ C.graded_submodule_graded_complex_exactness j (n + 1) m := by
  rw [mem_graded_submodule_iff] at hc ⊢
  have h := inductive_step_property_holds_graded_flatness_complex ι B _ n (C.twist_shift j m) c
  exact ⟨h.1 hc.1, h.2 hc.2⟩

private def shift_linear_map_graded_complex_exactness (n : ℕ) (m : ℤ) :
    C.graded_submodule_graded_complex_exactness 0 n m →ₗ[B] C.graded_submodule_graded_complex_exactness 0 (n + 1) m :=
  (finset_m_bius_linear_map _).restrict fun _ hc => C.shift_preserves_graded hc

private def shift_induced_on_quotient (n : ℕ) (m : ℤ) : C.quotient_graded_module n m →ₗ[B] C.quotient_graded_module (n + 1) m :=
  (C.boundary_submodule n m).mapQ (C.boundary_submodule (n + 1) m) (C.shift_linear_map_graded_complex_exactness n m) fun x hx => by
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    refine Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨alternating_sum_over_subsets e, C.shift_preserves_graded he, ?_⟩)
    rw [diff_matrix_linear_map_eval, (complex_boundary_is_chain_map_graded_flatness_complex_3 ι B C 0).1, ← diff_matrix_linear_map_eval, hce]
    rfl

variable {C}

private lemma lift_to_rank_one_image {m : ℤ} (h₀ : C.decomposition_property_graded_complex_exactness 0 0 m)
    {c : Finset ι → Fin (C.rank 0) → add_monoid_algebra_int_indexed ι B} (hc : c ∈ C.graded_submodule_graded_complex_exactness 0 0 m)
    {e : Finset ι → Fin (C.rank 1) → add_monoid_algebra_int_indexed ι B} (he : uniform_card_and_degree 1 e)
    (hce : alternating_sum_over_subsets c = C.apply_diff_matrix 0 e) : c ∈ (C.graded_submodule_graded_complex_exactness 1 0 m).map C.diff_matrix_linear_map_graded_complex_exactness := by
  rw [mem_graded_submodule_iff] at hc
  obtain ⟨b, f, -, -, hf, hfh, h_last_component_29⟩ := h₀ c e hc.1 hc.2 he hce
  refine Submodule.mem_map.2 ⟨f, mem_graded_submodule_iff.2 ⟨hf, hfh⟩, funext fun J => ?_⟩
  rcases eq_or_ne J ∅ with rfl | left_kernel_of_one_minus_eps
  · rw [h_last_component_29]
    simp [alternating_sum_over_subsets, diff_matrix_linear_map_eval]
  · have hJ' : J.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 left_kernel_of_one_minus_eps)
    rw [diff_matrix_linear_map_eval, coeff_zero_when_card_mismatch hc.1 hJ']
    simp [apply_diff_matrix, coeff_zero_when_card_mismatch hf hJ']

private lemma shift_injective_at_zero {m : ℤ} (h₀ : C.decomposition_property_graded_complex_exactness 0 0 m) :
    Function.Injective (C.shift_induced_on_quotient 0 m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, shift_induced_on_quotient, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_comap.2
    (lift_to_rank_one_image h₀ hc (mem_graded_submodule_iff.1 he).1 hce.symm)

private lemma range_eq_ker_of_chain_complex {m : ℤ} (hex : ∀ n ≤ Fintype.card ι, C.decomposition_property_graded_complex_exactness 0 n m)
    (p : ℕ) : LinearMap.range (C.shift_induced_on_quotient p m) = LinearMap.ker (C.shift_induced_on_quotient (p + 1) m) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    simp only [LinearMap.mem_ker, Submodule.mkQ_apply, shift_induced_on_quotient, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have h : C.shift_linear_map_graded_complex_exactness (p + 1) m (C.shift_linear_map_graded_complex_exactness p m ⟨c, hc⟩) = 0 :=
      Subtype.ext (boundary_map_squares_to_zero_graded_flatness_complex_2 ι _ c)
    rw [h]
    exact zero_mem _
  · intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, shift_induced_on_quotient, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    have hc' := mem_graded_submodule_iff.1 hc
    by_cases hp : p + 1 ≤ Fintype.card ι
    · obtain ⟨b, f, hb, b_is_homogeneous, hf, hfh, h_last_component_29⟩ :=
        hex (p + 1) hp c e hc'.1 hc'.2 (mem_graded_submodule_iff.1 he).1 hce.symm
      refine ⟨Submodule.Quotient.mk ⟨b, mem_graded_submodule_iff.2 ⟨hb, b_is_homogeneous⟩⟩, ?_⟩
      rw [shift_induced_on_quotient, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine Submodule.mem_comap.2 (Submodule.mem_map.2
        ⟨-f, neg_mem (mem_graded_submodule_iff.2 ⟨hf, hfh⟩), ?_⟩)
      change C.diff_matrix_linear_map_graded_complex_exactness (-f) = alternating_sum_over_subsets b - c
      rw [map_neg, diff_matrix_linear_map_eval, h_last_component_29]
      abel
    · obtain rfl : c = 0 := coeff_zero_when_n_exceeds_fintype_card hc'.1 (by omega)
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact zero_mem _


variable (C) in
private def single_embedding_graded_complex_exactness (m : ℤ) : C.span_power 0 m →ₗ[B] C.graded_submodule_graded_complex_exactness 0 0 m :=
  (LinearMap.single B (fun _ : Finset ι => Fin (C.rank 0) → add_monoid_algebra_int_indexed ι B) ∅ ∘ₗ
    pi_map_poly_to_target _ ∘ₗ (C.span_power 0 m).subtype).codRestrict _ fun v => by
    refine mem_graded_submodule_iff.2 ⟨⟨fun J left_kernel_of_one_minus_eps => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;>
      rcases eq_or_ne J ∅ with rfl | hJ'
    · rfl
    · simp [hJ'] at left_kernel_of_one_minus_eps
    · simpa [pi_map_poly_to_target_eval] using image_has_finite_support_subset ∅ (v.1 l)
    · simpa [hJ'] using zero_image_has_finite_support J
    · simpa [pi_map_poly_to_target_eval, graded_complex.twist_shift] using
        (degree_property_iff_homogeneous _ _).2 (Submodule.mem_pi.1 v.2 l (Set.mem_univ _))
    · simpa [hJ'] using zero_image_has_degree_property _

private lemma single_embedding_apply {m : ℤ} (v : C.span_power 0 m) :
    (C.single_embedding_graded_complex_exactness m v : Finset ι → Fin (C.rank 0) → add_monoid_algebra_int_indexed ι B) =
      Pi.single ∅ fun l => mv_polynomial_to_add_monoid_algebra_hom ι B (v.1 l) :=
  rfl

variable (C) in
private def quotient_composed_embedding (m : ℤ) : C.span_power 0 m →ₗ[B] C.quotient_graded_module 0 m :=
  (C.boundary_submodule 0 m).mkQ ∘ₗ C.single_embedding_graded_complex_exactness m

private lemma quotient_composed_embedding_surjective {m : ℤ} :
    Function.Surjective (C.quotient_composed_embedding m) := by
  intro x
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  have hc' := mem_graded_submodule_iff.1 hc
  choose p hp using fun l => nonneg_laurent_is_polynomial (hc'.1.atom_in_empty_support ∅ l)
  have boolean_component_weight : p ∈ C.span_power 0 m := Submodule.mem_pi.2 fun l _ =>
    (degree_property_iff_homogeneous _ _).1 (by rw [hp]; exact hc'.2 ∅ l)
  refine ⟨⟨p, boolean_component_weight⟩, ?_⟩
  change (C.boundary_submodule 0 m).mkQ (C.single_embedding_graded_complex_exactness m ⟨p, boolean_component_weight⟩) = _
  congr 1
  apply Subtype.ext
  funext J
  rw [single_embedding_apply]
  rcases eq_or_ne J ∅ with rfl | left_kernel_of_one_minus_eps
  · rw [Pi.single_eq_same]
    exact funext hp
  · rw [Pi.single_eq_of_ne left_kernel_of_one_minus_eps]
    exact (coeff_zero_when_card_mismatch hc'.1
      (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 left_kernel_of_one_minus_eps))).symm

private lemma kernel_eq_comap_of_diff {m : ℤ} (h₀ : C.decomposition_property_graded_complex_exactness 0 0 m) :
    LinearMap.ker (C.quotient_composed_embedding m) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.span_power 0 m).subtype := by
  ext v
  rw [LinearMap.mem_ker, quotient_composed_embedding, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, boundary_submodule, Submodule.mem_comap, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨f, hf, hfv⟩ := Submodule.mem_map.1 h
    have hf' := mem_graded_submodule_iff.1 hf
    choose u hu using fun l => nonneg_laurent_is_polynomial (hf'.1.atom_in_empty_support ∅ l)
    have hfu : f ∅ = fun l => mv_polynomial_to_add_monoid_algebra_hom ι B (u l) := funext fun l => (hu l).symm
    refine ⟨u, funext fun k => to_laurent_injective ?_⟩
    have := congrFun (congrFun hfv ∅) k
    rw [single_embedding_apply, Pi.single_eq_same, diff_matrix_linear_map_eval, apply_diff_matrix, hfu] at this
    rw [← this]
    simp [RingHom.map_mulVec, Function.comp_def]
  · rintro ⟨u, hu⟩
    refine lift_to_rank_one_image h₀ (C.single_embedding_graded_complex_exactness m v).2
      (e := fun J => if J.card = 1 then fun l => mv_polynomial_to_add_monoid_algebra_hom ι B (u l) else 0)
      ⟨fun J left_kernel_of_one_minus_eps => ?_, fun J l => ?_⟩ ?_
    · by_contra h
      simp [h] at left_kernel_of_one_minus_eps
    · split_ifs
      · exact image_has_finite_support_subset J (u l)
      · exact zero_image_has_finite_support J
    · funext J
      rw [single_embedding_apply, mobius_single_empty_eval, apply_diff_matrix]
      split_ifs
      · funext k
        rw [← hu]
        simp [RingHom.map_mulVec, Function.comp_def]
      · simp

private def quotient_linear_equiv_graded_complex_exactness {m : ℤ} (h₀ : C.decomposition_property_graded_complex_exactness 0 0 m) : C.cohomology_at_zero m ≃ₗ[B] C.quotient_graded_module 0 m :=
  (Submodule.quotEquivOfEq _ _ (kernel_eq_comap_of_diff h₀).symm).trans
    ((C.quotient_composed_embedding m).quotKerEquivOfSurjective quotient_composed_embedding_surjective)

end graded_complex

theorem flat_exact_sequence_implies_graded_flatness : flat_main_implication_graded_flatness_complex := by
  intro homogeneous_lift_valuation_coefficient_matrix_encoding ι B _ _ _ _ C m hex flat_graded_quotient
  have h₀ := hex 0 (Nat.zero_le _)
  have : Module.Flat B (C.quotient_graded_module 0 m) :=
    homogeneous_lift_valuation_coefficient_matrix_encoding B (fun p => C.quotient_graded_module p m) (fun p => C.shift_induced_on_quotient p m) (Fintype.card ι)
      (shift_injective_at_zero h₀) (range_eq_ker_of_chain_complex hex)
      (fun _ hp => quotient_subsingleton_small_index hp) (fun _ hp => quotient_flat flat_graded_quotient hp)
  exact Module.Flat.of_linearEquiv (quotient_linear_equiv_graded_complex_exactness h₀)

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous


