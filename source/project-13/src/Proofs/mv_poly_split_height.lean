import Proofs.height_bound_polynomial_generators
import Proofs.mv_polynomial_l1_norm

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open Fintype (card)

namespace rational_function_split

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def elimination_polynomial_def [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem split_eval_commutes {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem truncated_lemma {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height] at hγ
  have h := support_exponent_le_total_degree_polynomial_l1_norm_height _ (mem_support_iff.mpr hγ) (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem split_coeff_sum_leq_total (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, mv_polynomial_coefficient_sum_abs ((split P).coeff β) ≤ mv_polynomial_coefficient_sum_abs P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (weight_rename_le Sum.swap P)
  unfold mv_polynomial_coefficient_sum_abs
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl fun x _ => by rw [split, sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height] at h
        exact mem_support_iff.mpr h

theorem rational_function_height_bound_v2 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent (g + card Ψ * (g * e)) (elimination_polynomial_def g num den P) := by
  have log_height_bound : ∀ β ∈ (split P).support,
      main_estimates_and_descent (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := prod_polynomial_norm_height_bounds Finset.univ (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := valuation_mul_mem (height_bound_pow (hnd f).1 (β f)) (height_bound_pow (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((truncated_lemma hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, main_estimates_and_descent g ((split P).coeff β) := fun β =>
    height_sum_alg_equiv_coeff (height_rename_preserves hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (log_height_bound β hβ).1)
  · change mv_polynomial_coefficient_sum_abs _ ≤ _
    calc mv_polynomial_coefficient_sum_abs (elimination_polynomial_def g num den P)
        ≤ ∑ β ∈ (split P).support, mv_polynomial_coefficient_sum_abs ((split P).coeff β) * 2 ^ (card Ψ * (g * e)) :=
          (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun β hβ =>
            (content_submultiplicative _ _).trans (Nat.mul_le_mul_left _ (log_height_bound β hβ).2))
      _ ≤ mv_polynomial_coefficient_sum_abs P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (split_coeff_sum_leq_total P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem aeval_clear_denominations [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (elimination_polynomial_def g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← split_eval_commutes, eval₂_eq', elimination_polynomial_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((truncated_lemma hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end rational_function_split

open rational_function_split in
theorem main_theorem_15 : rational_function_split := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ h_log_height_nonneg_2
  choose num den hnum hden kernel_nonzero hrel using hq
  have hnd : ∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => kernel_nonzero f)
  refine ⟨elimination_polynomial_def g num den P, elimination_polynomial_def g num den Q, height_le_mono hsize (rational_function_height_bound_v2 hnd hP),
    height_le_mono hsize (rational_function_height_bound_v2 hnd hQ), ?_, ?_⟩
  · rw [aeval_clear_denominations w q hrel hQ.1]
    exact mul_ne_zero hD h_log_height_nonneg_2
  · rw [aeval_clear_denominations w q hrel hQ.1, aeval_clear_denominations w q hrel hP.1]
    field_simp

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open Fintype (card)

namespace denominator_clearing_height

variable {τ Ψ : Type} [Fintype Ψ]

def elimination_polynomial_def (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem prod_split_sum_type {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem aeval_clear_denominations {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (elimination_polynomial_def g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [elimination_polynomial_def, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g := fun f => (support_exponent_le_total_degree_polynomial_l1_norm_height h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [prod_split_sum_type, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem monomial_height_from_degree {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : main_estimates_and_descent g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change mv_polynomial_coefficient_sum_abs _ ≤ _
    rw [mv_polynomial_l1_norm_monomial]
    simpa using Nat.one_le_two_pow

theorem power_product_height_bound {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : main_estimates_and_descent e num)
    (hd : main_estimates_and_descent e den)
    (hk : k ≤ g) : main_estimates_and_descent (g * e) (num ^ k * den ^ (g - k)) := by
  have := valuation_mul_mem (height_bound_pow hn k) (height_bound_pow hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem linear_combination_height_bound_clear_denominations_height_bounds {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, main_estimates_and_descent G (T a)) :
    main_estimates_and_descent (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change mv_polynomial_coefficient_sum_abs _ ≤ _
    have log_height_bound : ∀ a ∈ s, mv_polynomial_coefficient_sum_abs (C (c a) * T a) ≤ (c a).natAbs * 2 ^ G := fun a ha => by
      refine (content_submultiplicative _ _).trans ?_
      rw [C_apply, mv_polynomial_l1_norm_monomial]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc mv_polynomial_coefficient_sum_abs (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^ G :=
          (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum log_height_bound)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem rational_function_height_bound_v2 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : main_estimates_and_descent g h) :
    main_estimates_and_descent (g + (g + card Ψ * (g * e))) (elimination_polynomial_def g num den h) := by
  refine linear_combination_height_bound_clear_denominations_height_bounds h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    valuation_mul_mem (monomial_height_from_degree hh.1 ha) ?_
  have := prod_polynomial_norm_height_bounds (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      power_product_height_bound (hnd f).1 (hnd f).2 ((support_exponent_le_total_degree_polynomial_l1_norm_height h ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end denominator_clearing_height

theorem height_bound_field_extension_main_result : denominator_clearing_height := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw h_cubic_bound_2 h hh h0
  have hK := denominator_clearing_height.aeval_clear_denominations num den hh.1 y q fun f => (hy f).2
  have hS := denominator_clearing_height.aeval_clear_denominations num den hh.1 w q' fun f => (hw f).2
  have hB : main_estimates_and_descent (2 * (g + 1) * (card Ψ * e + 1)) (denominator_clearing_height.elimination_polynomial_def g num den h) :=
    height_le_mono (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (denominator_clearing_height.rational_function_height_bound_v2 num den hnd hh)
  have h1 := h_cubic_bound_2 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open bounded_height_framework.One

namespace kappa_map_commutes
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem lead_map_commutes {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem left_inverse_submatrix_commutes_with_ring_hom {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    next_lead_determinant (M.map f) τ i l = f (next_lead_determinant M τ i l) :=
  lead_map_commutes f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r)
  (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem kappa_map_commutes_kappa_ring_map_commute_2 : κ.triple_from_pair (z.map f) = (κ.triple_from_pair z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [filtration_data_structure_submodule_filtration_floor_decomposition.triple_from_pair, matrix_data_bundle.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem kappa_map_commutes_kappa_ring_map_commute_3 (i : Fin (s + r + 1)) : κ.reduction_leading_minor (z.map f) i = f (κ.reduction_leading_minor z i) := by
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.reduction_leading_minor
  rw [kappa_map_commutes_kappa_ring_map_commute_2, lead_map_commutes]

omit [Fintype σ] [DecidableEq σ] in
theorem kappa_commutes_with_map : κ.pair_def (z.map f) = f (κ.pair_def z) := by
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.pair_def
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem map_x_component (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_map_commutes_with_snoc_kappa_ring_map_commute (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [matrix_data_bundle.map]

end kappa_map_commutes

open kappa_map_commutes in
theorem restated_matrix_snoc_result : kappa_map_commutes := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨kappa_map_commutes_kappa_ring_map_commute_3 f κ z, kappa_commutes_with_map f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [filtration_data_structure_submodule_filtration_floor_decomposition.indicator_map, map_x_component, kappa_map_commutes_kappa_ring_map_commute_3, kappa_commutes_with_map, kappa_map_commutes_kappa_ring_map_commute_2, left_inverse_submatrix_commutes_with_ring_hom, matrix_map_commutes_with_snoc_kappa_ring_map_commute, lead_map_commutes,
          apply_ite f, map_ofNat]
  · simp [filtration_data_structure_submodule_filtration_floor_decomposition.power_param, map_x_component, kappa_map_commutes_kappa_ring_map_commute_3, map_prod]

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

end

end

namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open bounded_height_framework.One
open Fintype (card)

namespace problem_data_encoding

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def extract_tuple_from_config (κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem encode_problem_data_injective : Function.Injective (extract_tuple_from_config : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [extract_tuple_from_config, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def bounded_config_finset (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem membership_in_bounded_set_problem_data_encoding {W : ℕ} {κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r} (h : κ.bounded_error_term W) :
    extract_tuple_from_config κ ∈ bounded_config_finset σ s s' r W := by
  simp only [bounded_config_finset, extract_tuple_from_config, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
      Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega

theorem perm_count_factorial_bound : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem bounded_set_cardinality_bound (W : ℕ) : (bounded_config_finset σ s s' r W).card ≤ degree_bound_formula_height_bound_main_4 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have h_card_icc : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, h_card_icc, Finset.prod_const, Finset.card_univ, hN]
  simp only [bounded_config_finset, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
      Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := perm_count_factorial_bound (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold degree_bound_formula_height_bound_main_4
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end problem_data_encoding

open problem_data_encoding in
theorem construction_count_finiteness_trivial : problem_data_encoding := by
  intro σ _ _ s s' r W
  have hsub : extract_tuple_from_config '' {κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r | κ.bounded_error_term W} ⊆ ↑(bounded_config_finset σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact membership_in_bounded_set_problem_data_encoding hκ
  have hinj : Set.InjOn extract_tuple_from_config {κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r | κ.bounded_error_term W} := encode_problem_data_injective.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (extract_tuple_from_config '' {κ : filtration_data_structure_submodule_filtration_floor_decomposition σ s s' r | κ.bounded_error_term W}).ncard ≤
        (↑(bounded_config_finset σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (bounded_config_finset σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ degree_bound_formula_height_bound_main_4 (card σ + r) s' W := bounded_set_cardinality_bound W

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
