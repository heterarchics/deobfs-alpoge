import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace span_cotangent_ideal

open IsLocalRing

theorem span_reindexing_exists {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {m n : ℕ}
    (v : Fin (m + 1) → V) (w : Fin n → V) (frame_derivative_formula : Submodule.span k (Set.range v) = ⊤)
    (hw : Submodule.span k (Set.range w) = ⊤) :
    ∃ σ : Fin n → Fin (m + 1), Submodule.span k (Set.range (v ∘ σ)) = ⊤ := by
  classical
  have : Module.Finite k V := ⟨⟨Finset.univ.image w, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hw]⟩⟩
  have hfin : Module.finrank k V ≤ n := by
    have := finrank_range_le_card (R := k) w
    rwa [Set.finrank, hw, finrank_top, Fintype.card_fin] at this
  obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' k v
  have : Fintype κ := Fintype.ofInjective a ha
  have hk : Fintype.card κ ≤ n := hli.fintype_card_le_finrank.trans hfin
  let e := Fintype.equivFin κ
  refine ⟨fun j => if h : j.val < Fintype.card κ then a (e.symm ⟨j, h⟩) else 0, ?_⟩
  rw [eq_top_iff, ← frame_derivative_formula, ← h_deformation]
  apply Submodule.span_mono
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨e x, (e x).2.trans_le hk⟩, ?_⟩
  simp [(e x).2]

theorem span_range_smul_eq_iff {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {ι : Type*}
    (u : ι → R) (hu : ∀ i, u i ∈ maximalIdeal R) :
    Ideal.span (Set.range u) = maximalIdeal R ↔
      Submodule.span (ResidueField R)
        (Set.range fun i => ((maximalIdeal R).toCotangent ⟨u i, hu i⟩ : CotangentSpace R)) = ⊤ := by
  have h1 : (Set.range fun i => ((maximalIdeal R).toCotangent ⟨u i, hu i⟩ : CotangentSpace R)) =
      (maximalIdeal R).toCotangent '' Set.range fun i => (⟨u i, hu i⟩ : maximalIdeal R) := by
    rw [← Set.range_comp]; rfl
  have key : (Submodule.span R (Set.range fun i => (⟨u i, hu i⟩ : maximalIdeal R))).map
      (maximalIdeal R).subtype = Ideal.span (Set.range u) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [h1, CotangentSpace.span_image_eq_top_iff, ← key]
  constructor
  · intro h
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [h, Submodule.map_top, Submodule.range_subtype]
  · intro h
    rw [h, Submodule.map_top, Submodule.range_subtype]

end span_cotangent_ideal

theorem span_cotangent_ideal : lift_preserves_prop_j_height_valuation_transfer := by
  intro embed_extended_into_augmented hcp L K _ _ _ _ X n y pred_trace pred_trace_hyp hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra! h; exact hy.1 (funext h)
  classical
  let f' : Fin (X.M + 1) → X.local_deriv_bound b := fun i => ⟨X.x i / X.x b, ratio_in_localization X b i⟩
  let t' : Fin (X.M + 1) → X.local_deriv_bound b := fun i => f' i - algebraMap L (X.local_deriv_bound b) (y i / y b)
  have co_intertwining : ∀ P : MvPolynomial (Fin (X.M + 1)) L,
      ((MvPolynomial.aeval f' P : X.local_deriv_bound b) : K) =
        MvPolynomial.aeval (fun a => X.x a / X.x b) P := by
    intro P
    change (X.local_deriv_bound b).val (MvPolynomial.aeval f' P) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  have hsurj : ∀ a : X.local_deriv_bound b, ∃ P : MvPolynomial (Fin (X.M + 1)) L,
      MvPolynomial.aeval f' P = a := by
    intro a
    have ha : (a : K) ∈ (MvPolynomial.aeval (R := L) fun a => X.x a / X.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨P, Subtype.ext ((co_intertwining P).trans hP)⟩
  let q : Ideal (X.local_deriv_bound b) := Ideal.span (Set.range t')
  have taylor : ∀ P : MvPolynomial (Fin (X.M + 1)) L, MvPolynomial.aeval f' P -
      algebraMap L (X.local_deriv_bound b) (MvPolynomial.aeval (fun a => y a / y b) P) ∈ q := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p r hp hr =>
      convert q.add_mem hp hr using 1
      simp only [map_add]; ring
    | mul_X p i hp =>
      convert q.add_mem (q.mul_mem_right (f' i) hp)
        (q.mul_mem_left (algebraMap L (X.local_deriv_bound b) (MvPolynomial.aeval (fun a => y a / y b) p))
          (Ideal.subset_span ⟨i, rfl⟩)) using 1
      simp only [map_mul, MvPolynomial.aeval_X, t']; ring
  have kernel_nonzero : q ≠ ⊤ := by
    intro h
    have h1 : (1 : X.local_deriv_bound b) ∈ q := h ▸ Submodule.mem_top
    obtain ⟨α, hα⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    choose Q hQ using fun i => hsurj (α i)
    have h0 := hcp L K X y b (∑ i, Q i * (MvPolynomial.X i - MvPolynomial.C (y i / y b)) - 1) hy hb
      (by
        rw [← co_intertwining]
        simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_one,
          hQ]
        change (((∑ i, α i * t' i - 1 : X.local_deriv_bound b)) : K) = 0
        rw [hα, sub_self]; rfl)
    simp at h0
  have hmax : q.IsMaximal := by
    refine ⟨⟨kernel_nonzero, fun J left_kernel_of_one_minus_eps => ?_⟩⟩
    obtain ⟨a, haJ, haq⟩ := SetLike.exists_of_lt left_kernel_of_one_minus_eps
    obtain ⟨P, rfl⟩ := hsurj a
    have hl : MvPolynomial.aeval (fun a => y a / y b) P ≠ 0 := by
      intro h0; apply haq; simpa [h0] using taylor P
    have hmem : algebraMap L (X.local_deriv_bound b) (MvPolynomial.aeval (fun a => y a / y b) P) ∈ J := by
      simpa using J.sub_mem haJ (left_kernel_of_one_minus_eps.le (taylor P))
    exact Ideal.eq_top_of_isUnit_mem J hmem ((isUnit_iff_ne_zero.2 hl).map _)
  let qs : PrimeSpectrum (X.local_deriv_bound b) := ⟨q, hmax.isPrime⟩
  obtain ⟨z, hz⟩ := embed_extended_into_augmented L K X n b qs pred_trace pred_trace_hyp hmax
  let R := center_subring qs
  have h_coeff_bounded_2 : X.local_deriv_bound b ≤ R := fun a ha => element_in_localization_at_prime qs ha
  let _ : Algebra (X.local_deriv_bound b) R := (Subalgebra.inclusion h_coeff_bounded_2).toRingHom.toAlgebra
  have hloc : IsLocalization qs.asIdeal.primeCompl R := by
    rw [isLocalization_iff]
    refine ⟨fun s => ?_, fun r => ?_, fun {a a'} h => ?_⟩
    · refine IsUnit.of_mul_eq_one ⟨((s : X.local_deriv_bound b) : K)⁻¹, inverse_outside_prime_in_localization s.2⟩
        (Subtype.ext ?_)
      show ((s : X.local_deriv_bound b) : K) * ((s : X.local_deriv_bound b) : K)⁻¹ = 1
      exact mul_inv_cancel₀ (not_in_span_implies_nonzero s.2)
    · obtain ⟨s, hs, hsr⟩ : ∃ s : X.local_deriv_bound b, s ∉ qs.asIdeal ∧ (s : K) * r ∈ X.local_deriv_bound b := r.2
      refine ⟨(⟨_, hsr⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
      show (r : K) * s = s * r
      ring
    · have : a = a' := Subtype.ext (congrArg (fun x : R => (x : K)) h)
      exact ⟨1, by rw [this]⟩
  have hA : IsNoetherianRing (X.local_deriv_bound b) := by
    apply isNoetherianRing_of_fg
    refine ⟨Finset.univ.image fun i => X.x i / X.x b, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing qs.asIdeal.primeCompl R hA
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R qs.asIdeal
  have hm : ∀ r : R, r ∈ IsLocalRing.maximalIdeal R ↔ (r : K) ∈ localization_set X b qs := by
    intro r
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hu
      obtain ⟨s, hs, hsr⟩ : ∃ s : X.local_deriv_bound b, s ∉ qs.asIdeal ∧ (s : K) * r ∈ X.local_deriv_bound b := r.2
      by_cases ha : (⟨_, hsr⟩ : X.local_deriv_bound b) ∈ qs.asIdeal
      · exact ⟨s, _, hs, ha, rfl⟩
      · exfalso; apply hu
        have hr0 : (r : K) ≠ 0 := by
          intro h0
          apply ha
          have : (⟨_, hsr⟩ : X.local_deriv_bound b) = 0 := Subtype.ext (by simp [h0])
          rw [this]; exact Ideal.zero_mem _
        refine IsUnit.of_mul_eq_one ⟨(r : K)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ hr0))
        refine ⟨⟨_, hsr⟩, ha, ?_⟩
        show (s : K) * r * (r : K)⁻¹ ∈ X.local_deriv_bound b
        rw [mul_assoc, mul_inv_cancel₀ hr0, mul_one]; exact s.2
    · rintro ⟨s', a, hs', ha, he⟩ hu
      obtain ⟨u, hu1⟩ := hu.exists_right_inv
      obtain ⟨s'', hs'', transcendence_basis_implies_intermediate_field_generation⟩ : ∃ s : X.local_deriv_bound b, s ∉ qs.asIdeal ∧ (s : K) * u ∈ X.local_deriv_bound b := u.2
      have hK : (r : K) * u = 1 := congrArg (fun x : R => (x : K)) hu1
      have heq : s' * s'' = a * ⟨_, transcendence_basis_implies_intermediate_field_generation⟩ := Subtype.ext (by
        show (s' : K) * s'' = a * ((s'' : K) * u)
        rw [← he]
        linear_combination (-((s' : K) * s'')) * hK)
      exact (qs.isPrime.mem_or_mem (heq ▸ Ideal.mul_mem_right _ _ ha)).elim hs' hs''
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ j, z j ∈ localization_set X b qs := fun j => hz ▸ coordinate_in_adjoin_height_valuation_transfer qs z j
  let evaluation_triple : Fin n → R := fun j => ⟨z j, valuation_subring_in_localization qs (evaluation_degree_bound_weighted_homogeneity_evaluation_integral j)⟩
  have obtain_decomp : ∀ j, evaluation_triple j ∈ IsLocalRing.maximalIdeal R := fun j => (hm _).2 (evaluation_degree_bound_weighted_homogeneity_evaluation_integral j)
  have h_base_specialization : Ideal.span (Set.range evaluation_triple) = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun r hr => ?_
    · rintro _ ⟨j, rfl⟩; exact obtain_decomp j
    · obtain ⟨e, he, hasFDeriv_re_of_hasDerivAt⟩ : (r : K) ∈ span_closed (X.stalk_image_subring b qs) z := hz ▸ (hm r).1 hr
      rw [Ideal.mem_span_range_iff_exists_fun]
      refine ⟨fun j => ⟨e j, he j⟩, Subtype.ext ?_⟩
      rw [hasFDeriv_re_of_hasDerivAt]; simp [evaluation_triple]
  let int_to_real_matrix : Fin (X.M + 1) → R := fun i => algebraMap (X.local_deriv_bound b) R (t' i)
  have norm_one_minus_er : (1 : X.local_deriv_bound b) ∉ qs.asIdeal := fun h => kernel_nonzero ((Ideal.eq_top_iff_one _).2 h)
  have htm : ∀ i, int_to_real_matrix i ∈ IsLocalRing.maximalIdeal R := fun i =>
    (hm _).2 ⟨1, t' i, norm_one_minus_er, Ideal.subset_span ⟨i, rfl⟩, one_mul ((t' i : X.local_deriv_bound b) : K)⟩
  have span_eq_maximal_ideal : Ideal.span (Set.range int_to_real_matrix) = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun r hr => ?_
    · rintro _ ⟨i, rfl⟩; exact htm i
    · obtain ⟨s, a, hs, ha, he⟩ := (hm r).1 hr
      obtain ⟨α, hα⟩ := Ideal.mem_span_range_iff_exists_fun.1 (ha : a ∈ Ideal.span (Set.range t'))
      have hmem : algebraMap (X.local_deriv_bound b) R a ∈ Ideal.span (Set.range int_to_real_matrix) := by
        rw [← hα, map_sum]
        exact Ideal.sum_mem _ fun i _ => by
          rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hs0 : ((s : X.local_deriv_bound b) : K) ≠ 0 := not_in_span_implies_nonzero hs
      have hr : r = ⟨((s : X.local_deriv_bound b) : K)⁻¹, inverse_outside_prime_in_localization hs⟩ *
          algebraMap (X.local_deriv_bound b) R a := by
        apply Subtype.ext
        show (r : K) = ((s : X.local_deriv_bound b) : K)⁻¹ * a
        rw [← he, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
      rw [hr]; exact Ideal.mul_mem_left _ _ hmem
  obtain ⟨σ, hσ⟩ := span_cotangent_ideal.span_reindexing_exists (k := IsLocalRing.ResidueField R)
    (fun i =>
      ((IsLocalRing.maximalIdeal R).toCotangent ⟨int_to_real_matrix i, htm i⟩ : IsLocalRing.CotangentSpace R))
    (fun j =>
      ((IsLocalRing.maximalIdeal R).toCotangent ⟨evaluation_triple j, obtain_decomp j⟩ : IsLocalRing.CotangentSpace R))
    ((span_cotangent_ideal.span_range_smul_eq_iff int_to_real_matrix htm).1 span_eq_maximal_ideal) ((span_cotangent_ideal.span_range_smul_eq_iff evaluation_triple obtain_decomp).1 h_base_specialization)
  have h_tendsto_zero_2 : Ideal.span (Set.range (int_to_real_matrix ∘ σ)) = IsLocalRing.maximalIdeal R :=
    (span_cotangent_ideal.span_range_smul_eq_iff (int_to_real_matrix ∘ σ) (fun j => htm (σ j))).2 hσ
  refine ⟨b, σ, hb, fun i => ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h_tendsto_zero_2 ▸ htm i)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples qs.asIdeal.primeCompl Finset.univ r
  choose a ha using fun j => RingHom.mem_rangeS.1 (hs j (Finset.mem_univ j))
  obtain ⟨S, hS⟩ := hsurj s
  choose Q hQ using fun j => hsurj (a j)
  refine ⟨S, Q, ?_, ?_⟩
  · intro h0
    apply s.2
    have := taylor S
    rw [hS, h0, map_zero, sub_zero] at this
    exact this
  · have h_all_in_k1 : ∑ j, ((r j : R) : K) * ((int_to_real_matrix (σ j) : R) : K) = ((int_to_real_matrix i : R) : K) := by
      rw [← hr]; simp
    have haK : ∀ j, ((a j : X.local_deriv_bound b) : K) = ((s : X.local_deriv_bound b) : K) * ((r j : R) : K) := by
      intro j
      have := congrArg (fun x : R => (x : K)) (ha j)
      rw [Algebra.smul_def] at this
      exact this
    have h0 : ((s : X.local_deriv_bound b) * t' i - ∑ j, a j * t' (σ j) : X.local_deriv_bound b) = 0 := by
      apply Subtype.ext
      have e1 : ∀ k, ((t' k : X.local_deriv_bound b) : K) = ((int_to_real_matrix k : R) : K) := fun k => rfl
      push_cast [e1, haK]
      rw [← h_all_in_k1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ => by ring
    rw [← co_intertwining]
    simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hS, hQ]
    exact congrArg Subtype.val h0

end bounded_height_framework.height_valuation_transfer
