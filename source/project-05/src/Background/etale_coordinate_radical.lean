import Mathlib
import Background.etale_jacobian_quotient
import Background.etale_regular_localization
import Background.local_ring_krull_dim
import Background.normalized_blowup_sequence

universe u

namespace ideal_sheaf_smooth_resolution

private theorem etale_algebraMap_injective (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (mv_polynomial_fin k m) S] [Algebra.Etale (mv_polynomial_fin k m) S]
    [Nontrivial S] : Function.Injective (algebraMap (mv_polynomial_fin k m) S) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra h
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S)
    (mem_nonZeroDivisors_of_ne_zero h)
  have h1 : (1 : S) = 0 := by
    apply hreg
    show a • (1 : S) = a • (0 : S)
    rw [smul_zero, Algebra.smul_def, ha, zero_mul]
  exact one_ne_zero h1

private theorem radical_local_check {S : Type u} [CommRing S] (a : S)
    (h : ∀ (Q : Ideal S) [Q.IsPrime],
      (Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S))).IsRadical) :
    (Ideal.span ({a} : Set S)).IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  by_contra hxI
  obtain ⟨K, intermediate_field_ratio⟩ : ∃ K : Ideal S, ∀ b : S, b ∈ K ↔ b * x ∈ Ideal.span ({a} : Set S) :=
    ⟨{ carrier := {s : S | s * x ∈ Ideal.span ({a} : Set S)}
       zero_mem' := by
         show (0 : S) * x ∈ Ideal.span ({a} : Set S)
         rw [zero_mul]
         exact Ideal.zero_mem _
       add_mem' := by
         intro b c hb hc
         show (b + c) * x ∈ Ideal.span ({a} : Set S)
         rw [add_mul]
         exact Ideal.add_mem _ hb hc
       smul_mem' := by
         intro c b hb
         show (c • b) * x ∈ Ideal.span ({a} : Set S)
         rw [smul_eq_mul, mul_assoc]
         exact Ideal.mul_mem_left _ c hb },
     fun b => Iff.rfl⟩
  have h_k_ne_zero : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ K := by rw [htop]; exact Submodule.mem_top
    have h2 := (intermediate_field_ratio 1).mp h1
    rw [one_mul] at h2
    exact hxI h2
  obtain ⟨Q, h_q_maximal, h_spectral_bound⟩ := Ideal.exists_le_maximal K h_k_ne_zero
  have hQp : Q.IsPrime := h_q_maximal.isPrime
  have delta_bound_hypothesis := h Q
  have house_pow_le_pow_house : (algebraMap S (Localization.AtPrime Q) x) ^ n ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) := by
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ hn
  have vec_in_lifted_ideal : algebraMap S (Localization.AtPrime Q) x ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) :=
    delta_bound_hypothesis (Ideal.mem_radical_iff.mpr ⟨n, house_pow_le_pow_house⟩)
  rw [Ideal.map_span, Set.image_singleton] at vec_in_lifted_ideal
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp vec_in_lifted_ideal
  obtain ⟨⟨y, s⟩, unique_derivation_implies_homogeneous_irreducibility⟩ := IsLocalization.surj (M := Q.primeCompl) c
  have key : algebraMap S (Localization.AtPrime Q) (x * (s : S)) =
      algebraMap S (Localization.AtPrime Q) (a * y) := by
    have h1 : algebraMap S (Localization.AtPrime Q) (x * (s : S))
        = (c * algebraMap S (Localization.AtPrime Q) (s : S)) *
            algebraMap S (Localization.AtPrime Q) a := by
      rw [map_mul, ← hc]; ring
    rw [h1, unique_derivation_implies_homogeneous_irreducibility, map_mul]; ring
  obtain ⟨generator_difference_2, hd⟩ := (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp key
  have h_in_hyp : ((generator_difference_2 : S) * (s : S)) * x ∈ Ideal.span ({a} : Set S) := by
    have heq : ((generator_difference_2 : S) * (s : S)) * x = (generator_difference_2 : S) * (x * (s : S)) := by ring
    rw [heq, hd]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self a))
  have hmem : ((generator_difference_2 : S) * (s : S)) ∈ K := (intermediate_field_ratio _).mpr h_in_hyp
  have h_comap_iff : ((generator_difference_2 : S) * (s : S)) ∈ Q := h_spectral_bound hmem
  rcases hQp.mem_or_mem h_comap_iff with p_j_eq_two_false | p_j_eq_two_false
  · exact generator_difference_2.2 p_j_eq_two_false
  · exact s.2 p_j_eq_two_false

theorem etale_coordinate_map_injective (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mv_polynomial_fin k m) S] [Algebra.Etale (mv_polynomial_fin k m) S]
    [Nontrivial S] : Function.Injective (algebra_map_X_variable k m S) := by
  have hinj := etale_algebraMap_injective k m S
  intro i j hij
  have h : (MvPolynomial.X (ULift.up i) : mv_polynomial_fin k m)
      = MvPolynomial.X (ULift.up j) := by
    apply hinj
    rw [← algebra_map_X_variable_unfold, ← algebra_map_X_variable_unfold]
    exact hij
  exact congrArg ULift.down (MvPolynomial.X_injective h)

theorem etale_coordinates_linear_independent (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (mv_polynomial_fin k m) S] [Algebra.Etale (mv_polynomial_fin k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (left_kernel_of_one_minus_eps : ∀ j ∈ J, algebra_map_X_variable k m S j ∈ q)
    (comap_eq_p : ∀ j ∈ J, algebraMap S A (algebra_map_X_variable k m S j) ∈ IsLocalRing.maximalIdeal A) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun j : { x : Fin m // x ∈ J } =>
          (IsLocalRing.maximalIdeal A).toCotangent
            ⟨algebraMap S A (algebra_map_X_variable k m S (j : Fin m)), comap_eq_p (j : Fin m) j.2⟩ :
        { x : Fin m // x ∈ J } → IsLocalRing.CotangentSpace A) := by
  classical
  have hreg : IsRegularLocalRing A := etale_localization_over_poly_is_regular k m S q A
  have hnt : Nontrivial S := by
    rcases subsingleton_or_nontrivial S with hs | hs
    · exfalso
      have := hs
      have eval_sum_result : (1 : S) = (0 : S) := Subsingleton.elim _ _
      have hA : (1 : A) = 0 := by
        calc (1 : A) = algebraMap S A 1 := (map_one _).symm
          _ = algebraMap S A 0 := by rw [eval_sum_result]
          _ = 0 := map_zero _
      exact one_ne_zero hA
    · exact hs
  obtain ⟨d, w, hwq, h_pos_weight, h_deformation, hdim⟩ :=
    lift_system_of_parameters_from_etale k m S q A J left_kernel_of_one_minus_eps
  have h_wm_formula : ∀ i, algebraMap S A (w i) ∈ IsLocalRing.maximalIdeal A := by
    intro i
    rw [← h_deformation]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin d → IsLocalRing.CotangentSpace A,
      ∀ i, y i = (IsLocalRing.maximalIdeal A).toCotangent ⟨algebraMap S A (w i), h_wm_formula i⟩ :=
    ⟨_, fun i => rfl⟩
  have key : ∀ (b : A), b ∈ Ideal.span (Set.range fun i => algebraMap S A (w i)) →
      ∀ (hb : b ∈ IsLocalRing.maximalIdeal A),
        (IsLocalRing.maximalIdeal A).toCotangent ⟨b, hb⟩ ∈
          Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro b corollary_Q
    have hb' : b ∈ Submodule.span A (Set.range fun i => algebraMap S A (w i)) := corollary_Q
    clear corollary_Q
    induction hb' using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        intro hz'
        exact Submodule.subset_span ⟨i, by rw [hy i]⟩
    | zero =>
        intro hz'
        have h0 : (⟨(0 : A), hz'⟩ : IsLocalRing.maximalIdeal A) = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add z z' hz hz' ihz h_mem_add =>
        intro h_place_height_2
        have obtain_decomp : z ∈ IsLocalRing.maximalIdeal A := by rw [← h_deformation]; exact hz
        have orth_nilpotent_prop : z' ∈ IsLocalRing.maximalIdeal A := by rw [← h_deformation]; exact hz'
        have hsum : (⟨z + z', h_place_height_2⟩ : IsLocalRing.maximalIdeal A) = ⟨z, obtain_decomp⟩ + ⟨z', orth_nilpotent_prop⟩ := rfl
        rw [hsum, map_add]
        exact Submodule.add_mem _ (ihz obtain_decomp) (h_mem_add orth_nilpotent_prop)
    | smul c z hz ih =>
        intro h_place_height_2
        have obtain_decomp : z ∈ IsLocalRing.maximalIdeal A := by rw [← h_deformation]; exact hz
        have aeval_homogeneous_scaling_span_integrality_transcendence : (⟨c • z, h_place_height_2⟩ : IsLocalRing.maximalIdeal A) = c • ⟨z, obtain_decomp⟩ := rfl
        rw [aeval_homogeneous_scaling_span_integrality_transcendence, map_smul, ← IsScalarTower.algebraMap_smul (IsLocalRing.ResidueField A) c]
        exact Submodule.smul_mem _ _ (ih obtain_decomp)
  have top_le_span_x : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro v _
    obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective (IsLocalRing.maximalIdeal A) v
    exact key b (by rw [h_deformation]; exact hb) hb
  have hcard0 : ((d : ℕ) : WithBot ℕ∞) =
      ((Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) : ℕ) :
        WithBot ℕ∞) :=
    hdim.trans ((IsRegularLocalRing.iff_finrank_cotangentSpace A).mp ‹_›).symm
  have hcard : Fintype.card (Fin d) =
      Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) := by
    rw [Fintype.card_fin]
    exact_mod_cast hcard0
  have h_lin_indep_3 : LinearIndependent (IsLocalRing.ResidueField A) y :=
    linearIndependent_of_top_le_span_of_card_eq_finrank top_le_span_x hcard
  have h_forall_j_2 : ∀ j : { x : Fin m // x ∈ J },
      ∃ i : Fin d, w i = algebra_map_X_variable k m S (j : Fin m) := fun j => h_pos_weight (j : Fin m) j.2
  choose f hf using h_forall_j_2
  have hfinj : Function.Injective f := by
    intro j₁ j₂ j_eq_j_prime
    have h1 : algebra_map_X_variable k m S (j₁ : Fin m) = algebra_map_X_variable k m S (j₂ : Fin m) := by
      rw [← hf j₁, ← hf j₂, j_eq_j_prime]
    exact Subtype.ext (etale_coordinate_map_injective k m S h1)
  have hcomp := h_lin_indep_3.comp f hfinj
  have heq : y ∘ f = fun j : { x : Fin m // x ∈ J } =>
      (IsLocalRing.maximalIdeal A).toCotangent
        ⟨algebraMap S A (algebra_map_X_variable k m S (j : Fin m)), comap_eq_p (j : Fin m) j.2⟩ := by
    funext j
    have h1 : (⟨algebraMap S A (w (f j)), h_wm_formula (f j)⟩ : IsLocalRing.maximalIdeal A)
        = ⟨algebraMap S A (algebra_map_X_variable k m S (j : Fin m)), comap_eq_p (j : Fin m) j.2⟩ :=
      Subtype.ext (congrArg (algebraMap S A) (hf j))
    show y (f j) = _
    rw [hy (f j)]
    exact congrArg _ h1
  rw [← heq]
  exact hcomp

theorem etale_product_span_radical (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mv_polynomial_fin k m) S]
    [Algebra.Etale (mv_polynomial_fin k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (left_kernel_of_one_minus_eps : ∀ j ∈ J, algebra_map_X_variable k m S j ∈ q) :
    (Ideal.span ({∏ j ∈ J, algebraMap S A (algebra_map_X_variable k m S j)} : Set A)).IsRadical := by
  classical
  have hreg : IsRegularLocalRing A := etale_localization_over_poly_is_regular k m S q A
  have comap_eq_p : ∀ j ∈ J, algebraMap S A (algebra_map_X_variable k m S j) ∈ IsLocalRing.maximalIdeal A := by
    intro j hj
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q
      (algebra_map_X_variable k m S j)).mpr (left_kernel_of_one_minus_eps j hj)
  have hli := etale_coordinates_linear_independent k m S q A J left_kernel_of_one_minus_eps comap_eq_p
  have log_bound_2 := _root_.IsRegularLocalRing.product_ideal_is_radical
    (fun j : { x : Fin m // x ∈ J } => algebraMap S A (algebra_map_X_variable k m S (j : Fin m)))
    (fun j => comap_eq_p (j : Fin m) j.2) hli
  rw [← Finset.prod_coe_sort J (fun j => algebraMap S A (algebra_map_X_variable k m S j))]
  exact log_bound_2

theorem etale_product_map_radical (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mv_polynomial_fin k m) S]
    [Algebra.Etale (mv_polynomial_fin k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (T : Finset (Fin m)) :
    (Ideal.map (algebraMap S A)
      (Ideal.span ({∏ j ∈ T, algebra_map_X_variable k m S j} : Set S))).IsRadical := by
  classical
  obtain ⟨J, def_j_eq⟩ : ∃ J : Finset (Fin m),
      J = T.filter (fun j => algebra_map_X_variable k m S j ∈ q) := ⟨_, rfl⟩
  have h_indep_subset : J ⊆ T := by rw [def_j_eq]; exact Finset.filter_subset _ _
  have left_kernel_of_one_minus_eps : ∀ j ∈ J, algebra_map_X_variable k m S j ∈ q := by
    intro j hj
    rw [def_j_eq] at hj
    exact (Finset.mem_filter.mp hj).2
  have hunit : IsUnit (∏ j ∈ T \ J, algebraMap S A (algebra_map_X_variable k m S j)) := by
    refine Finset.prod_induction _ _ (fun u v hu boolean_component_weight => hu.mul boolean_component_weight) isUnit_one ?_
    intro j hj
    have h1 := Finset.mem_sdiff.mp hj
    have hj' : algebra_map_X_variable k m S j ∉ q := by
      intro hmem
      exact h1.2 (by rw [def_j_eq]; exact Finset.mem_filter.mpr ⟨h1.1, hmem⟩)
    exact IsLocalization.map_units A (⟨algebra_map_X_variable k m S j, hj'⟩ : q.primeCompl)
  have hsplit : ∏ j ∈ T, algebraMap S A (algebra_map_X_variable k m S j)
      = (∏ j ∈ T \ J, algebraMap S A (algebra_map_X_variable k m S j)) *
        ∏ j ∈ J, algebraMap S A (algebra_map_X_variable k m S j) := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h_indep_subset]
  rw [Ideal.map_span, Set.image_singleton, map_prod, hsplit,
    Ideal.span_singleton_mul_left_unit hunit _]
  exact etale_product_span_radical k m S q A J left_kernel_of_one_minus_eps

theorem etale_product_radical (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (mv_polynomial_fin k m) S] [Algebra.Etale (mv_polynomial_fin k m) S]
    (T : Finset (Fin m)) :
    (Ideal.span ({∏ j ∈ T, algebra_map_X_variable k m S j} : Set S)).IsRadical := by
  refine radical_local_check (∏ j ∈ T, algebra_map_X_variable k m S j) ?_
  intro Q hQ
  have : Q.IsPrime := hQ
  exact etale_product_map_radical k m S Q (Localization.AtPrime Q) T

theorem etale_product_quotient_reduced (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mv_polynomial_fin k m) S]
    [Algebra.Etale (mv_polynomial_fin k m) S] (T : Finset (Fin m)) :
    IsReduced (S ⧸ Ideal.span ({∏ j ∈ T, algebra_map_X_variable k m S j} : Set S)) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (etale_product_radical k m S T)

end ideal_sheaf_smooth_resolution
