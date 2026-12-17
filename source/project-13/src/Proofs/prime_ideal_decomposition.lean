import Proofs.integral_trace_approximation
import Proofs.house_bound_finiteness
import Proofs.house_bound_infinite_places
import Proofs.house_bound_decay
import Proofs.integrality_house_bound
import Proofs.place_bound_annihilator
import Proofs.subset_digit_reindexing
import Proofs.integral_dependence_main
import Proofs.integer_approximation_pushforward
import Proofs.minkowski_regulator_bounds
import Proofs.house_weighted_sum_bounds
import Proofs.squarefree_monomial_minkowski
import Proofs.mv_poly_number_field_bounds
import Proofs.degree_ideal_properties
import Proofs.ideal_approximation
import Proofs.minkowski_house_bound_2
import Proofs.trace_coefficient_evaluation
import Proofs.house_approximation_bounds
import Proofs.poly_truncation_coeff
import Proofs.mv_poly_truncation
import Proofs.gauss_norm_house_function
import Proofs.finsupp_finset_roundtrip
import Proofs.weighted_degree_ideal_2
import Proofs.polynomial_coefficient_shift
import Proofs.mv_poly_degree_bound
import Proofs.staircase_jacobian_det
import Proofs.coefficient_extension_weight
import Proofs.minkowski_discriminant

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField MvPolynomial

private theorem prime_ideal_element_decomposition {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {I M : Ideal R} [hI : I.IsPrime] (hM : M.IsMaximal) (hIM : I ≤ M) (kernel_nonzero : I ≠ M)
    (g : Fin (r + 1) → R) (hg : Ideal.span (Set.range g) = M) (π t : R) (hπ : π ∈ M)
    (ht : t ∉ M) (hloc : ∀ x ∈ M, ∃ c, t * x - c * π ∈ I) :
    ∃ f : Fin r → R, (∀ i, f i ∈ I) ∧ ∃ t' ∉ M, ∀ P ∈ I, t' * P ∈ Ideal.span (Set.range f) := by
  classical
  have h_deformation : ∀ x ∈ M, ∃ a : Fin (r + 1) → R, ∑ i, a i * g i = x := by
    intro x hx
    rw [← hg] at hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    exact ⟨a, by simpa [smul_eq_mul] using ha⟩
  have h_is_integral_3 : t ∉ I := fun h ↦ ht (hIM h)
  have h_span_annihilated : π ∉ I := by
    intro h
    refine kernel_nonzero (le_antisymm hIM fun x hx ↦ ?_)
    obtain ⟨c, hc⟩ := hloc x hx
    have htx : t * x ∈ I := by simpa using I.add_mem hc (I.mul_mem_left c h)
    exact (hI.mem_or_mem htx).resolve_left h_is_integral_3
  have h_vec_mul_zero_2 : ∀ i, g i ∈ M := fun i ↦ hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose c hc using fun i ↦ hloc (g i) (h_vec_mul_zero_2 i)
  set h : Fin (r + 1) → R := fun i ↦ t * g i - c i * π with hh
  obtain ⟨b, hb⟩ := h_deformation π hπ
  have key : (t - ∑ i, b i * c i) * π = ∑ i, b i * h i := by
    have h_t_pi_expand : t * π = ∑ i, b i * (t * g i) := by
      rw [← hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sub_mul, h_t_pi_expand, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hh]; ring
  have h_mem_ideal_4 : (t - ∑ i, b i * c i) ∈ I := by
    have : (t - ∑ i, b i * c i) * π ∈ I := key ▸ I.sum_mem fun i _ ↦ I.mul_mem_left _ (hc i)
    exact (hI.mem_or_mem this).resolve_right h_span_annihilated
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ M := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (cubic_diophantine_bound_for_helper_fn i)
    exact ht (by simpa using M.add_mem (hIM h_mem_ideal_4) hs)
  have h_gj_eq_zero : g j ∉ I := by
    intro h_sum_bound_7
    have : c j * π ∈ I := by
      have : c j * π = t * g j - h j := by simp only [hh]; ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ h_sum_bound_7) (hc j)
    rcases hI.mem_or_mem this with h' | h'
    · exact hj (hIM h')
    · exact h_span_annihilated h'
  set e : Fin (r + 1) → R := fun i ↦ c j * h i - c i * h j with he
  set f : Fin r → R := fun k ↦ e (j.succAbove k) with hf
  set J := Ideal.span (Set.range f) with left_kernel_of_one_minus_eps
  have h_coeff_in_filter : ∀ i, e i ∈ J := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have : e i = 0 := by simp only [he]; ring
      rw [this]
      exact J.zero_mem
    · exact Ideal.subset_span ⟨k, rfl⟩
  have hJI : J ≤ I := by
    rw [left_kernel_of_one_minus_eps, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact I.sub_mem (I.mul_mem_left _ (hc _)) (I.mul_mem_left _ (hc j))
  have height_of_pair_u_one : c j * t ∉ M := fun h' ↦ (hM.isPrime.mem_or_mem h').elim hj ht
  have hsplit : ∀ P ∈ I, ∃ q ∈ J, ∃ w ∈ I, c j * t * P = q + w * g j := by
    intro P hP
    obtain ⟨a, ha⟩ := h_deformation P (hIM hP)
    refine ⟨∑ i, a i * e i, J.sum_mem fun i _ ↦ J.mul_mem_left _ (h_coeff_in_filter i),
      ∑ i, a i * c i * t, ?_, ?_⟩
    · have fiber_product_construction : (∑ i, a i * c i * t) * g j = c j * t * P - ∑ i, a i * e i := by
        rw [← ha, Finset.mul_sum, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
      have : (∑ i, a i * c i * t) * g j ∈ I := by
        rw [fiber_product_construction]
        exact I.sub_mem (I.mul_mem_left _ hP) (hJI (J.sum_mem fun i _ ↦ J.mul_mem_left _ (h_coeff_in_filter i)))
      exact (hI.mem_or_mem this).resolve_right h_gj_eq_zero
    · rw [← ha, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
  set N : Submodule R (R ⧸ J) := Submodule.map J.mkQ I with hN
  have h_noetherian : N.FG := (IsNoetherian.noetherian I).map _
  have hle : N ≤ M • N := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨q, hq, w, hw, h_split_result⟩ := hsplit P hP
    obtain ⟨y, z, hz, hyz⟩ := hM.exists_inv height_of_pair_u_one
    have h_divisibility_3 : J.mkQ P = g j • J.mkQ (y * w) + z • J.mkQ P := by
      rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have : P - (g j • (y * w) + z • P) = y * q := by
        simp only [smul_eq_mul]
        linear_combination y * h_split_result - P * hyz
      rw [this]
      exact J.mul_mem_left _ hq
    rw [h_divisibility_3]
    exact add_mem (Submodule.smul_mem_smul (h_vec_mul_zero_2 j) ⟨y * w, I.mul_mem_left _ hw, rfl⟩)
      (Submodule.smul_mem_smul hz ⟨P, hP, rfl⟩)
  obtain ⟨t', h_t_exists_2, ht'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M N h_noetherian hle
  refine ⟨f, fun k ↦ hJI (Ideal.subset_span ⟨k, rfl⟩), t', fun h' ↦ hM.ne_top ?_, fun P hP ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using M.sub_mem h' h_t_exists_2
  · have h0 := ht' _ ⟨P, hP, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [smul_eq_mul] using h0

private theorem dedekind_prime_valuation_element {O : Type*} [CommRing O] [IsDedekindDomain O]
    {p : Ideal O} [hp : p.IsPrime] (hbot : p ≠ ⊥) :
    ∃ π ∈ p, ∃ a ∉ p, ∀ x ∈ p, ∃ c, a * x = c * π := by
  obtain ⟨π, hπ, h_sum_eq_8⟩ := SetLike.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hbot 1)
  have hdvd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨q, hq⟩ := hdvd
  have hqp : ¬ q ≤ p := by
    intro hle
    apply h_sum_eq_8
    have : Ideal.span {π} ≤ p ^ 2 := by
      rw [hq, pow_two]
      exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self π)
  obtain ⟨a, haq, hap⟩ := SetLike.not_le_iff_exists.1 hqp
  refine ⟨π, hπ, a, hap, fun x hx ↦ ?_⟩
  have : a * x ∈ Ideal.span {π} := by
    rw [hq, mul_comm a x]
    exact Ideal.mul_mem_mul hx haq
  exact Ideal.mem_span_singleton'.1 this |>.imp fun c hc ↦ hc.symm

private theorem as_multivariate_aeval {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R)
    (c : Finset (Fin r) → ℤ) :
    tensor_table_evaluate s c = aeval s (∑ J, C (c J) * ∏ i ∈ J, X i : MvPolynomial (Fin r) ℤ) := by
  simp [tensor_table_evaluate, subset_product_x, map_sum, map_prod]

theorem maximal_ideal_annihilator_implication : max_ideal_finitely_gen_impl_annihilator_exists := by
  intro hmax F _ _ r s M hsurj hM hle
  set φ : MvPolynomial (Fin r) ℤ →+* 𝓞 F := (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F).toRingHom
    with phi_def
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc⟩ := hsurj y
    exact ⟨_, (as_multivariate_aeval s c).symm.trans hc⟩
  have hrel : kernel_eval_map s = RingHom.ker φ := rfl
  rw [hrel] at hle ⊢
  have hcomap : (M.map φ).comap φ = M := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  have p_is_maximal : (M.map φ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hM).resolve_left fun htop ↦ ?_
    exact hM.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hbot : M.map φ ≠ ⊥ := by
    intro h
    rw [h] at p_is_maximal
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 p_is_maximal)
  have kernel_nonzero : RingHom.ker φ ≠ M := by
    intro h
    exact hbot (by rw [Ideal.map_eq_bot_iff_le_ker, h])
  have existence_of_differentiable_determinant_function : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, q_in_span_2⟩ : ∃ q : ℕ, q.Prime ∧ (q : MvPolynomial (Fin r) ℤ) ∈ M := by
    refine ⟨ringChar (𝓞 F ⧸ M.map φ), CharP.char_is_prime (𝓞 F ⧸ M.map φ) _, ?_⟩
    have h1 : ((ringChar (𝓞 F ⧸ M.map φ) : ℕ) : 𝓞 F) ∈ M.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ M.map φ)
    exact hcomap.le (by rw [Ideal.mem_comap, map_natCast]; exact h1)
  obtain ⟨g, hg⟩ := hmax r M q hM hq q_in_span_2
  obtain ⟨π, hπ, a, ha, hloc⟩ := dedekind_prime_valuation_element hbot
  obtain ⟨π', rfl⟩ := hφ π
  obtain ⟨a', rfl⟩ := hφ a
  have hπ' : π' ∈ M := by rw [← hcomap]; exact hπ
  have ha' : a' ∉ M := by rw [← hcomap]; exact ha
  refine prime_ideal_element_decomposition hM hle kernel_nonzero g hg π' a' hπ' ha' fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hloc (φ x) (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c', rfl⟩ := hφ c
  exact ⟨c', by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hc, sub_self]⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end

namespace bounded_height_framework.algebraic_number_theory_minkowski

open Finset

private lemma mem_degree_interval_iff {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ finsupp_bounded_degree_finite_set r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [finsupp_bounded_degree_finite_set, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma component_le_degree {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma base_B_repr_lt {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def finsupp_swap_ranking {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma swap_ranking_strictly_decreases {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ finsupp_bounded_degree_finite_set r m)
    (hν : ν ∈ finsupp_bounded_degree_finite_set r m) (h : lex_order_weak i₁ i₂ ν μ) : finsupp_swap_ranking m i₁ i₂ ν < finsupp_swap_ranking m i₁ i₂ μ := by
  have hμm := (mem_degree_interval_iff.1 hμ).2
  have h_inv_power_in_submod := (mem_degree_interval_iff.1 hν).2
  have hμ₁ := component_le_degree μ i₁
  have hμ₂ := component_le_degree μ i₂
  have hν₁ := component_le_degree ν i₁
  have hν₂ := component_le_degree ν i₂
  unfold finsupp_swap_ranking
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact base_B_repr_lt (base_B_repr_lt (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact base_B_repr_lt (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def finsupp_swap_indices {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma finsupp_swap_indices_apply {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    finsupp_swap_indices i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [finsupp_swap_indices, Finsupp.equivMapDomain_apply]

private lemma finsupp_swap_degree_preserved {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (finsupp_swap_indices i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, finsupp_swap_indices_apply]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma finsupp_swap_involution {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    finsupp_swap_indices i₁ i₂ (finsupp_swap_indices i₁ i₂ μ) = μ := by
  ext j
  simp [finsupp_swap_indices_apply]

private def finsupp_degree_bounded_set (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma mem_finsupp_degree_bounded_iff {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ finsupp_degree_bounded_set r k ↔ μ.degree ≤ k := by
  simp only [finsupp_degree_bounded_set, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma finsupp_degree_bounded_card_bound (r k : ℕ) : (finsupp_degree_bounded_set r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : finsupp_degree_bounded_set r 0 ⊆ {0} := by
      intro μ hμ
      rw [mem_finsupp_degree_bounded_iff, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : finsupp_degree_bounded_set r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ finsupp_degree_bounded_set r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [mem_finsupp_degree_bounded_iff] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, mem_finsupp_degree_bounded_iff.2 hk⟩, by simp⟩
      · have kernel_nonzero : ∃ i, μ i ≠ 0 := by
          by_contra cubic_diophantine_bound_for_helper_fn
          simp only [not_exists, not_not] at cubic_diophantine_bound_for_helper_fn
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => cubic_diophantine_bound_for_helper_fn i] at hk
          omega
        obtain ⟨i, hi⟩ := kernel_nonzero
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have bound_add_diophantine_approximation_bounds_7 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have total_coeff_degree : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← bound_add_diophantine_approximation_bounds_7]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ finsupp_degree_bounded_set r k := mem_finsupp_degree_bounded_iff.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using bound_add_diophantine_approximation_bounds_7
    calc (finsupp_degree_bounded_set r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (finsupp_degree_bounded_set r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma finsupp_eq_single_of_degree_eq_value {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem monomial_ordering_and_counting_main_result : combinatorial_ordering_statement := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := finsupp_bounded_degree_finite_set r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have h_entropy_bound : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => finsupp_swap_ranking m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have v_le_bound_expr : finsupp_swap_ranking m i₁ i₂ μ = finsupp_swap_ranking m i₁ i₂ ν := by
        rcases lt_trichotomy (finsupp_swap_ranking m i₁ i₂ μ) (finsupp_swap_ranking m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (base_B_repr_lt hlt (h_entropy_bound μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (base_B_repr_lt hgt (h_entropy_bound ν hν)))
      have hc : code μ = code ν := by
        simp only [v_le_bound_expr] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact base_B_repr_lt (swap_ranking_strictly_decreases hμ hν h) (h_entropy_bound ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (finsupp_swap_indices i₁ i₂) (finsupp_swap_indices i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [mem_degree_interval_iff, finsupp_swap_degree_preserved]
      exact mem_degree_interval_iff.1 hμ
    · intro μ hμ
      rw [mem_degree_interval_iff, finsupp_swap_degree_preserved]
      exact mem_degree_interval_iff.1 hμ
    · intro μ _
      exact finsupp_swap_involution i₁ i₂ μ
    · intro μ _
      exact finsupp_swap_involution i₁ i₂ μ
    · intro μ _
      rw [finsupp_swap_degree_preserved, finsupp_swap_indices_apply, Equiv.swap_apply_right]
  · calc (finsupp_bounded_degree_finite_set r m).card ≤ (finsupp_degree_bounded_set r m).card := by
          refine card_le_card fun μ hμ => mem_finsupp_degree_bounded_iff.2 ?_
          exact (mem_degree_interval_iff.1 hμ).2.le
      _ ≤ (r + 1) ^ m := finsupp_degree_bounded_card_bound r m
  · have hsub : (finsupp_bounded_degree_finite_set r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨mu_exp_bound, total_coeff_degree⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (finsupp_eq_single_of_degree_eq_value total_coeff_degree).symm⟩
      rw [mem_Ico, ← total_coeff_degree]
      exact mem_degree_interval_iff.1 mu_exp_bound
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem monomial_ordering_main_result : combinatorial_ordering_statement := monomial_ordering_and_counting_main_result

end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski

theorem code_instance_algebraic_number_theory_minkowski_3 : germ_hypotheses_bundle where
  code := frame_existence_main_result
  auxiliary_polynomial_pair := main_result_38 cardinality_lower_bound_instance finite_net_existence_algebraic_number_theory_minkowski_2 minkowski_lattice_point_count_bound_main
      house_bound_via_finite_set_cover_algebraic_number_theory_minkowski_2 (house_bound_implies_ideal_approximation_algebraic_number_theory_minkowski_2 house_bound_from_embedding)
  denominator := main_theorem_2_algebraic_number_theory_minkowski
  finite := ideal_decomposition_main_result
  infinite := main_integral_dependence_result
  kernel := integer_approximation_from_rational_algebraic_number_theory_minkowski_2
  jacobian_like_matrix := main_implication_chain_holds
  dual_property_10 := main_result_two_algebraic_number_theory_minkowski
  extend := frame_extension_statement_algebraic_number_theory_minkowski_3
  value := frame_surjectivity_statement_holds
  generators := secondary_implication_chain_result_2
  derivative_of_minimal_polynomial := main_implication_chain dual_basis_property_algebraic_number_theory_minkowski_2 alias_of_mv_coeff_degree_one_2
      norm_bound_closure_properties_main_b
  conductor := main_ideal_surjectivity_theorem
  maximal := maximal_ideal_finitely_generated_over_Z_algebraic_number_theory_minkowski_2
  annihilator_exists := maximal_ideal_annihilator_implication
  power := implication_polynomial_vanishing_to_ideal_membership
  symbol := prop_chain_one_alias
  prop_implication_2 := prop_implication_e_proved
  truncation_submodule := main_result_instance_2_algebraic_number_theory_minkowski
  aux_element_construction := auxiliary_element_construction_variant_two
  normal := auxiliary_data_existence_via_opaque
  inverse := factorization_existence_algebraic_number_theory_minkowski_3
  parameter := approximation_with_ideal_membership_restated
  small := approximation_ideal_membership_implication
  monomial := main_theorem_algebraic_number_theory_minkowski_2
  shift := main_result_second_proof_algebraic_number_theory_minkowski_3
  order := monomial_ordering_main_result
  flag := prop_implication_i_algebraic_number_theory_minkowski_2
  main_result_instance_1_algebraic_number_theory_minkowski_2 := opaque_implication_chain_conclusion_algebraic_number_theory_minkowski
  presentation := main_result_second_proof_algebraic_number_theory_minkowski_2
  data := main_result_15

theorem main_existence_statement_instance : main_existence_statement_algebraic_number_theory_minkowski_2 := germ_hypotheses_imply_main_existence code_instance_algebraic_number_theory_minkowski_3

end bounded_height_framework.algebraic_number_theory_minkowski
