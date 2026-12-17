import Mathlib
import Proofs.intermediate_field_ideal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.C

open MvPolynomial

noncomputable section

namespace centralizer_idempotent_matrix_embedding

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def restrict_upper {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F : MvPolynomial σ K) : MvPolynomial σ k :=
  ∑ m ∈ F.support, monomial m (b.repr (F.coeff m) i)

theorem coordinate_projection_coeff_coordinate_projection_nullstellensatz {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (restrict_upper b i F).coeff m = b.repr (F.coeff m) i := by
  classical
  unfold restrict_upper
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm]; simp

theorem coordinate_projection_additive_coordinate_projection_nullstellensatz {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F G : MvPolynomial σ K) :
    restrict_upper b i (F + G) = restrict_upper b i F + restrict_upper b i G := by
  ext m; simp only [coordinate_projection_coeff_coordinate_projection_nullstellensatz, MvPolynomial.coeff_add, map_add, Finsupp.add_apply]

theorem coordinate_projection_monomial_coordinate_projection_nullstellensatz {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (m : σ →₀ ℕ) (c : K) :
    restrict_upper b i (monomial m c) = monomial m (b.repr c i) := by
  classical
  ext m'; rw [coordinate_projection_coeff_coordinate_projection_nullstellensatz, coeff_monomial, coeff_monomial]; split_ifs <;> simp

theorem coordinate_projection_eval_commutes {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F : MvPolynomial σ K) (a : σ → k) :
    eval a (restrict_upper b i F) = b.repr (eval (algebraMap k K ∘ a) F) i := by
  induction F using MvPolynomial.induction_on'
  next m c =>
    rw [coordinate_projection_monomial_coordinate_projection_nullstellensatz, eval_monomial, eval_monomial]
    have h : (m.prod fun n e => (algebraMap k K ∘ a) n ^ e) =
        algebraMap k K (m.prod fun n e => a n ^ e) := by
      simp [Finsupp.prod, map_prod, map_pow]
    rw [h, ← Algebra.commutes, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
      mul_comm]
  next F G hF hG =>
    simp only [coordinate_projection_additive_coordinate_projection_nullstellensatz, map_add, hF, hG, Finsupp.add_apply]

theorem eval_map_algebra_map_coordinate_projection_nullstellensatz {σ : Type} (a : σ → k) (p : MvPolynomial σ k) :
    eval (algebraMap k K ∘ a) (map (algebraMap k K) p) = algebraMap k K (eval a p) := by
  rw [eval_map]
  exact (eval₂_comp_left (algebraMap k K) (RingHom.id k) a p).symm

theorem eval_vanishes_on_extended_ideal {σ : Type} (P : Ideal (MvPolynomial σ k)) (F : MvPolynomial σ K)
    (hF : F ∈ Ideal.map (map (algebraMap k K)) P) (a : σ → k) (ha : a ∈ zeroLocus k P) :
    eval (algebraMap k K ∘ a) F = 0 := by
  have hle : Ideal.map (map (algebraMap k K)) P ≤ RingHom.ker (eval (algebraMap k K ∘ a)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have h0 : eval a p = 0 := ha p hp
    rw [Ideal.mem_comap, RingHom.mem_ker, eval_map_algebra_map_coordinate_projection_nullstellensatz, h0, map_zero]
  exact hle hF

theorem polynomial_basis_decomposition_coordinate_projection_nullstellensatz {σ ι : Type} (b : Module.Basis ι k K) (F : MvPolynomial σ K) :
    ∃ T : Finset ι, F = ∑ i ∈ T, C (b i) * map (algebraMap k K) (restrict_upper b i F) := by
  classical
  refine ⟨F.support.biUnion (fun m => (b.repr (F.coeff m)).support), ?_⟩
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coordinate_projection_coeff_coordinate_projection_nullstellensatz]
  have hsub : (b.repr (F.coeff m)).support ⊆
      F.support.biUnion (fun m => (b.repr (F.coeff m)).support) := by
    by_cases hm : m ∈ F.support
    · exact Finset.subset_biUnion_of_mem (fun m => (b.repr (F.coeff m)).support) hm
    · rw [mem_support_iff, not_not] at hm
      rw [hm]; simp
  conv_lhs => rw [← b.linearCombination_repr (F.coeff m), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun i _ => zero_smul k (b i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm]

theorem coordinate_projections_in_ideal_implies_membership {σ ι : Type} (P : Ideal (MvPolynomial σ k)) (b : Module.Basis ι k K)
    (F : MvPolynomial σ K) (h : ∀ i, restrict_upper b i F ∈ P) : F ∈ Ideal.map (map (algebraMap k K)) P := by
  obtain ⟨T, hT⟩ := polynomial_basis_decomposition_coordinate_projection_nullstellensatz b F
  rw [hT]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h i))

variable [IsAlgClosed k]

theorem prime_ideal_nullstellensatz_gaussian_theta_transformations_3 {σ : Type} [Finite σ] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (G : MvPolynomial σ k) (h : ∀ a ∈ zeroLocus k P, eval a G = 0) : G ∈ P := by
  have boolean_component_weight : G ∈ vanishingIdeal k (zeroLocus k P) := by
    rw [mem_vanishingIdeal_iff]
    intro a ha
    exact h a ha
  rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at boolean_component_weight

theorem prime_ideal_preserved_under_base_change {σ ι : Type} [Finite σ] (P : Ideal (MvPolynomial σ k)) [hP : P.IsPrime]
    (b : Module.Basis ι k K) : (Ideal.map (map (algebraMap k K)) P).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ K) ∈ Ideal.map (map (algebraMap k K)) P := by
      rw [htop]; trivial
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    apply prime_ideal_nullstellensatz_gaussian_theta_transformations_3 P
    intro a ha
    have := eval_vanishes_on_extended_ideal P 1 h1 a ha
    simp at this
  · intro F G hFG
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    obtain ⟨hF, hG⟩ := kernel_nonzero
    have hex : ∃ i, restrict_upper b i F ∉ P := by
      by_contra hc; push_neg at hc; exact hF (coordinate_projections_in_ideal_implies_membership P b F hc)
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ := hex
    apply hG
    apply coordinate_projections_in_ideal_implies_membership P b G
    intro j
    have H_product_rule : restrict_upper b i0 F * restrict_upper b j G ∈ P := by
      apply prime_ideal_nullstellensatz_gaussian_theta_transformations_3 P
      intro a ha
      have h0 := eval_vanishes_on_extended_ideal P _ hFG a ha
      rw [map_mul, mul_eq_zero] at h0
      rw [map_mul, mul_eq_zero]
      rcases h0 with h0 | h0
      · left; rw [coordinate_projection_eval_commutes, h0, map_zero, Finsupp.zero_apply]
      · right; rw [coordinate_projection_eval_commutes, h0, map_zero, Finsupp.zero_apply]
    exact (hP.mem_or_mem H_product_rule).resolve_left kernel_preservation_bounded_height_polynomials_and_eigenform_existence

theorem aeval_quotient_eq_rename_coordinate_projection_nullstellensatz {σ : Type} (Q : Ideal (MvPolynomial σ K)) (s : Set σ) (p : MvPolynomial s K) :
    aeval (fun i : s => Ideal.Quotient.mk Q (X (i : σ))) p =
      Ideal.Quotient.mk Q (rename Subtype.val p) := by
  have h : (aeval (fun i : s => Ideal.Quotient.mk Q (X (i : σ))) : MvPolynomial s K →ₐ[K] _) =
      (Ideal.Quotient.mkₐ K Q).comp (rename Subtype.val) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [h]; rfl

theorem algebraic_independence_preserved_under_base_change_coordinate_projection_nullstellensatz {σ ι : Type} [Finite σ] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (b : Module.Basis ι k K) (ξ : σ → K) (hP : P = RingHom.ker (aeval ξ : MvPolynomial σ k →ₐ[k] K))
    (s : Set σ) (hs : AlgebraicIndepOn k ξ s) :
    AlgebraicIndepOn K (fun j => Ideal.Quotient.mk (Ideal.map (map (algebraMap k K)) P) (X j)) s := by
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  have hp' : Ideal.Quotient.mk (Ideal.map (map (algebraMap k K)) P) (rename Subtype.val p) = 0 :=
    (aeval_quotient_eq_rename_coordinate_projection_nullstellensatz _ s p).symm.trans hp
  rw [Ideal.Quotient.eq_zero_iff_mem] at hp'
  have boolean_component_weight := eval_vanishes_on_extended_ideal P _ hp'
  have hc : ∀ i, restrict_upper b i p = 0 := by
    intro i
    have hmem : rename Subtype.val (restrict_upper b i p) ∈ P := by
      apply prime_ideal_nullstellensatz_gaussian_theta_transformations_3 P
      intro a ha
      rw [eval_rename, coordinate_projection_eval_commutes]
      have h2 := boolean_component_weight a ha
      rw [eval_rename] at h2
      rw [show algebraMap k K ∘ (a ∘ Subtype.val) = (algebraMap k K ∘ a) ∘ Subtype.val from rfl, h2]
      simp
    rw [hP, RingHom.mem_ker, aeval_rename] at hmem
    exact hs.eq_zero_of_aeval_eq_zero _ hmem
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  apply b.repr.injective
  ext i
  have := congrArg (·.coeff m) (hc i)
  rw [coordinate_projection_coeff_coordinate_projection_nullstellensatz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  rw [this, map_zero, Finsupp.zero_apply]

theorem algebraic_independence_reflected_from_base_change {σ : Type} (P : Ideal (MvPolynomial σ k))
    (ξ : σ → K) (hP : P = RingHom.ker (aeval ξ : MvPolynomial σ k →ₐ[k] K))
    (s : Set σ)
    (hs : AlgebraicIndepOn K (fun j => Ideal.Quotient.mk (Ideal.map (map (algebraMap k K)) P) (X j)) s) :
    AlgebraicIndepOn k ξ s := by
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  have h1 : map (algebraMap k K) p = 0 := by
    apply hs.eq_zero_of_aeval_eq_zero
    refine (aeval_quotient_eq_rename_coordinate_projection_nullstellensatz _ s _).trans ?_
    rw [Ideal.Quotient.eq_zero_iff_mem, ← map_rename]
    apply Ideal.mem_map_of_mem
    rw [hP, RingHom.mem_ker, aeval_rename]
    exact hp
  exact map_injective _ (algebraMap k K).injective (h1.trans (map_zero _).symm)

theorem dim_eq_under_morphism {n : ℕ} {ι : Type} (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
    (b : Module.Basis ι k K) (ξ : Fin n → K)
    (hP : P = RingHom.ker (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K)) :
    (Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P)).toNat =
      ((AlgebraicIndependent.matroid k K).eRk (Set.range ξ)).toNat := by
  classical
  haveI hQ : (Ideal.map (map (algebraMap k K)) P).IsPrime := prime_ideal_preserved_under_base_change P b
  let f : Fin n → MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P :=
    fun j => Ideal.Quotient.mk _ (X j)
  obtain ⟨I, h_ideal_property, h_max_valuation⟩ := Finset.exists_max_image
    (Finset.univ.filter fun s : Finset (Fin n) => AlgebraicIndepOn k ξ (s : Set (Fin n)))
    Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]
      first
        | exact algebraicIndependent_empty_type_iff.mpr (algebraMap k K).injective
        | exact algebraicIndependent_empty_type⟩⟩
  have algebraic_indep_on : AlgebraicIndepOn k ξ (I : Set (Fin n)) := (Finset.mem_filter.mp h_ideal_property).2
  have hnot : ∀ j ∉ I, ¬ AlgebraicIndepOn k ξ (insert j (I : Set (Fin n))) := by
    intro j hj hind
    have hmem : insert j I ∈
        Finset.univ.filter fun s : Finset (Fin n) => AlgebraicIndepOn k ξ (s : Set (Fin n)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.coe_insert]; exact hind⟩
    have h1 := h_max_valuation _ hmem
    have h2 := Finset.card_lt_card (Finset.ssubset_insert hj)
    omega
  have hIB : AlgebraicIndepOn K f (I : Set (Fin n)) := algebraic_independence_preserved_under_base_change_coordinate_projection_nullstellensatz P b ξ hP _ algebraic_indep_on
  have f_j_is_algebraic : ∀ j, IsAlgebraic (Algebra.adjoin K (f '' (I : Set (Fin n)))) (f j) := by
    intro j
    by_cases hj : j ∈ I
    · exact isAlgebraic_algebraMap
        (⟨f j, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ : Algebra.adjoin K (f '' (I : Set (Fin n))))
    · by_contra pred_trace
      exact hnot j hj (algebraic_independence_reflected_from_base_change P ξ hP _
        ((AlgebraicIndepOn.insert_iff (fun h => hj (Finset.mem_coe.mp h))).mpr ⟨hIB, pred_trace⟩))
  have quotient_mv_poly_prop : ∀ a : MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P,
      a ∈ Algebra.adjoin K (Set.range f) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : (aeval f : MvPolynomial (Fin n) K →ₐ[K] _) =
        Ideal.Quotient.mkₐ K (Ideal.map (map (algebraMap k K)) P) := by
      apply MvPolynomial.algHom_ext; intro j; simp [f]
    rw [Algebra.adjoin_range_eq_range_aeval, h1]
    exact ⟨p, rfl⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (f '' (I : Set (Fin n))))
      (MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P) := by
    constructor
    intro a
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range f) ?_
      (isAlgebraic_algebraMap (⟨a, quotient_mv_poly_prop a⟩ : Algebra.adjoin K (Set.range f)))
    rintro x ⟨⟨j, rfl⟩, -⟩
    exact f_j_is_algebraic j
  have h_equivariant_perm : IsTranscendenceBasis K (fun i : (I : Set (Fin n)) => f i) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨hIB, ?_⟩
    rw [← Set.image_eq_range]; exact halg
  have hB : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P) =
      I.card := by
    rw [← h_equivariant_perm.cardinalMk_eq_trdeg]; simp
  have h_algebra_map_eq_3 : ∀ j, IsAlgebraic (Algebra.adjoin k (ξ '' (I : Set (Fin n)))) (ξ j) := by
    intro j
    by_cases hj : j ∈ I
    · exact isAlgebraic_algebraMap
        (⟨ξ j, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ : Algebra.adjoin k (ξ '' (I : Set (Fin n))))
    · by_contra pred_trace
      exact hnot j hj
        ((AlgebraicIndepOn.insert_iff (fun h => hj (Finset.mem_coe.mp h))).mpr ⟨algebraic_indep_on, pred_trace⟩)
  have hbasis : (AlgebraicIndependent.matroid k K).IsBasis (ξ '' (I : Set (Fin n))) (Set.range ξ) := by
    rw [AlgebraicIndependent.matroid_isBasis_iff]
    refine ⟨algebraic_indep_on.image, Set.image_subset_range _ _, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact h_algebra_map_eq_3 j
  have hinj : Set.InjOn ξ (I : Set (Fin n)) := Set.injOn_iff_injective.mpr algebraic_indep_on.injective
  rw [← hbasis.encard_eq_eRk, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, hB]
  simp

end centralizer_idempotent_matrix_embedding

open centralizer_idempotent_matrix_embedding in
theorem is_alg_closed_from_algebraic_closure (kappa_injective : IntermediateField ℚ ℂ) (h : ∀ z : ℂ, IsAlgebraic kappa_injective z → z ∈ kappa_injective) :
    IsAlgClosed kappa_injective := by
  refine IsAlgClosed.of_exists_root _ fun p h_nat_degree_bound_3 hirr => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap kappa_injective ℂ)) (by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne')
  have halg : IsAlgebraic kappa_injective z :=
    ⟨p, h_nat_degree_bound_3.ne_zero, by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz⟩
  refine ⟨⟨z, h z halg⟩, ?_⟩
  have h1 : algebraMap kappa_injective ℂ (p.eval ⟨z, h z halg⟩) = 0 := by
    rw [← Polynomial.eval₂_hom, show algebraMap kappa_injective ℂ ⟨z, h z halg⟩ = z from rfl,
      ← Polynomial.eval_map]
    exact hz
  exact (map_eq_zero_iff _ (algebraMap kappa_injective ℂ).injective).mp h1

theorem instance_transcendence_degree_bounds_3 : domain_transfer_to := by
  intro n kappa_injective transition_matrix_existence ξ
  haveI : IsAlgClosed kappa_injective := is_alg_closed_from_algebraic_closure kappa_injective transition_matrix_existence
  haveI hP : (RingHom.ker (aeval ξ : MvPolynomial (Fin n) kappa_injective →ₐ[kappa_injective] ℂ)).IsPrime :=
    RingHom.ker_isPrime _
  refine ⟨centralizer_idempotent_matrix_embedding.prime_ideal_preserved_under_base_change _ (Module.Basis.ofVectorSpace kappa_injective ℂ), ?_⟩
  unfold ideal_geometry_conjectures.ideal_transcendence_degree roth_type_height_bounds.height_of_evaluation ideal_geometry_conjectures.rank_in_subset
  exact centralizer_idempotent_matrix_embedding.dim_eq_under_morphism _ (Module.Basis.ofVectorSpace kappa_injective ℂ) ξ rfl

end

end transcendence_approximation_main.C
