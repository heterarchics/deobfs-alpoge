module
public import Proofs.diophantine_approximation_3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open MvPolynomial bounded_height_framework.height_bound_implications.Core

variable {ι : Type}

theorem sum_split_option_none_some (d : Option ι →₀ ℕ) :
    (d.sum fun _ n => n) = d none + d.some.sum fun _ n => n :=
  Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl

theorem degree_eq_sum_filtered_submodule_main_theorem (a : ι →₀ ℕ) : a.degree = a.sum fun _ n => n := rfl

theorem prod_mul_factor {S : Type} [CommMonoid S] (a : ι →₀ ℕ) (c : S) (t : ι → S) :
    (a.prod fun l n => (c * t l) ^ n) = c ^ (a.sum fun _ n => n) * a.prod fun l n => t l ^ n := by
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

theorem aeval_monomial_factor {S : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (d : Option ι →₀ ℕ) (c : ℤ) :
    aeval x (monomial d c) = x none ^ (d.sum fun _ n => n) * aeval t (monomial d.some c) := by
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), sum_split_option_none_some]
  simp only [hx, prod_mul_factor]
  ring

theorem aeval_sum_monomial_factor {S α : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (k : ℕ) (s : Finset α) (e : α → Option ι →₀ ℕ) (c : α → ℤ)
    (he : ∀ a ∈ s, ((e a).sum fun _ n => n) = k) :
    aeval x (∑ a ∈ s, monomial (e a) (c a)) =
      x none ^ k * aeval t (∑ a ∈ s, monomial (e a).some (c a)) := by
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [aeval_monomial_factor x t hx, he a ha]

theorem totalDegree_sum_monomial_bound {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (c : α → ℤ) {k : ℕ}
    (h : ∀ a ∈ s, ((e a).sum fun _ n => n) ≤ k) : (∑ a ∈ s, monomial (e a) (c a)).totalDegree ≤ k :=
  (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans (h a ha))

theorem coeff_sum_monomial_injOn {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (he : Set.InjOn e s)
    (c : α → ℤ) {a : α} (ha : a ∈ s) : (∑ b ∈ s, monomial (e b) (c b)).coeff (e a) = c a := by
  classical
  rw [coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b hb kernel_nonzero
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (he (Finset.mem_coe.2 hb) (Finset.mem_coe.2 ha) h) kernel_nonzero
  · exact fun h => absurd ha h

theorem coeff_sum_monomial_zero_or_coeff {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ}
    (he : Set.InjOn e s) (c : α → ℤ) (d : σ →₀ ℕ) :
    (∑ b ∈ s, monomial (e b) (c b)).coeff d = 0 ∨
      ∃ a, (∑ b ∈ s, monomial (e b) (c b)).coeff d = c a := by
  classical
  by_cases h : ∃ a ∈ s, e a = d
  · obtain ⟨a, ha, rfl⟩ := h
    exact Or.inr ⟨a, coeff_sum_monomial_injOn he c ha⟩
  · refine Or.inl ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd ⟨b, hb, h'⟩ h

def complementary_finsupp (k : ℕ) (a : ι →₀ ℕ) : Option ι →₀ ℕ :=
  a.mapDomain some + Finsupp.single none (k - a.degree)

theorem hom_expand_support (k : ℕ) (F : MvPolynomial ι ℤ) :
    hom k F = ∑ a ∈ F.support, monomial (complementary_finsupp k a) (F.coeff a) := rfl

theorem hom_lift_some_eq_id (k : ℕ) (a : ι →₀ ℕ) : (complementary_finsupp k a).some = a := by
  ext l
  simp [complementary_finsupp, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)]

theorem hom_lift_none_value (k : ℕ) (a : ι →₀ ℕ) : complementary_finsupp k a none = k - a.degree := by
  rw [complementary_finsupp, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.single_eq_same, zero_add]

theorem monomial_encoding_injective (k : ℕ) : Function.Injective (complementary_finsupp (ι := ι) k) := fun a b h => by
  rw [← hom_lift_some_eq_id k a, h, hom_lift_some_eq_id]

theorem degree_preserving_map_sums_to_k (k : ℕ) {a : ι →₀ ℕ} (ha : (a.sum fun _ n => n) ≤ k) :
    ((complementary_finsupp k a).sum fun _ n => n) = k := by
  rw [sum_split_option_none_some, hom_lift_none_value, hom_lift_some_eq_id, degree_eq_sum_filtered_submodule_main_theorem]
  omega

theorem homogeneous_monomial_degree_eq_k {σ : Type} {H : MvPolynomial σ ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {d : σ →₀ ℕ} (hd : d ∈ H.support) : (d.sum fun _ n => n) = k := by
  have h := hH (mem_support_iff.1 hd)
  simpa [Finsupp.weight_apply, Finsupp.sum] using h

theorem inj_on_some_on_homogeneous_support {H : MvPolynomial (Option ι) ℤ} {k : ℕ} (hH : H.IsHomogeneous k) :
    Set.InjOn (fun d : Option ι →₀ ℕ => d.some) (H.support : Set (Option ι →₀ ℕ)) := by
  intro d hd d' hd' h
  dsimp only at h
  have e₁ := homogeneous_monomial_degree_eq_k hH (Finset.mem_coe.1 hd)
  have e₂ := homogeneous_monomial_degree_eq_k hH (Finset.mem_coe.1 hd')
  rw [sum_split_option_none_some, h] at e₁
  rw [sum_split_option_none_some] at e₂
  ext o
  cases o with
  | none => omega
  | some l => simpa using DFunLike.congr_fun h l

def specialized_aeval (H : MvPolynomial (Option ι) ℤ) : MvPolynomial ι ℤ :=
  ∑ d ∈ H.support, monomial d.some (H.coeff d)

theorem aeval_coe_eq_eval_coe {σ : Type} (x : σ → ℤ) (H : MvPolynomial σ ℤ) :
    aeval (fun o => (x o : ℚ)) H = ((eval x H : ℤ) : ℚ) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem homogenization_preserves_degree_and_evaluation : homogenization_properties := by
  intro ι k
  refine ⟨fun F hF => ⟨?_, fun d => ?_, fun S _ x t hx => ?_⟩, ?_⟩
  · rw [hom_expand_support]
    exact totalDegree_sum_monomial_bound _ fun a ha => (degree_preserving_map_sums_to_k k ((le_totalDegree ha).trans hF)).le
  · rw [hom_expand_support]
    rcases coeff_sum_monomial_zero_or_coeff (e := complementary_finsupp k) (fun _ _ _ _ h => monomial_encoding_injective k h)
      (fun a => F.coeff a) d with h | ⟨a, h⟩
    exacts [Or.inl h, Or.inr ⟨a, h⟩]
  · rw [hom_expand_support, aeval_sum_monomial_factor x t hx k F.support (complementary_finsupp k) (fun a => F.coeff a)
      fun a ha => degree_preserving_map_sums_to_k k ((le_totalDegree ha).trans hF)]
    simp only [hom_lift_some_eq_id]
    conv_rhs => rw [F.as_sum]
  · intro H x t m J left_kernel_of_one_minus_eps h_alg_indep_apply h_homogeneous_in_ideal quad_bound hx0 hx homogeneous_form_eval_diophantine_approximation_main_2
    obtain ⟨total_coeff_degree, hcoeff⟩ := quad_bound
    have hinj := inj_on_some_on_homogeneous_support h_homogeneous_in_ideal
    unfold bounded_height_framework.height_bound_implications.Core.uniform_shift_bound_section_bundle_quotient height_bound_algebraic_independence
    refine ⟨specialized_aeval H, ?_, ⟨?_, fun a => ?_⟩, ?_⟩
    · obtain ⟨d, hd⟩ := ne_zero_iff.1 h_alg_indep_apply
      rw [ne_zero_iff]
      refine ⟨d.some, ?_⟩
      rwa [show (specialized_aeval H).coeff d.some = H.coeff d from
        coeff_sum_monomial_injOn hinj (fun d => H.coeff d) (mem_support_iff.2 hd)]
    · refine totalDegree_sum_monomial_bound _ fun d hd => ?_
      have h := homogeneous_monomial_degree_eq_k h_homogeneous_in_ideal hd
      rw [sum_split_option_none_some] at h
      omega
    · rcases (show (specialized_aeval H).coeff a = 0 ∨ ∃ d, (specialized_aeval H).coeff a = H.coeff d from
        coeff_sum_monomial_zero_or_coeff hinj (fun d => H.coeff d) a) with h | ⟨d, h⟩
      · rw [h]
        simp [negation_vector, left_kernel_of_one_minus_eps]
      · rw [h]
        exact hcoeff d
    · have key := aeval_sum_monomial_factor (fun o => (x o : ℚ)) t hx k H.support (fun d => d)
        (fun d => H.coeff d) fun d hd => homogeneous_monomial_degree_eq_k h_homogeneous_in_ideal hd
      rw [← H.as_sum, aeval_coe_eq_eval_coe, homogeneous_form_eval_diophantine_approximation_main_2, Int.cast_zero] at key
      have h_nonempty_5 : ((x none : ℤ) : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.2 hx0)
      exact (mul_eq_zero.1 key.symm).resolve_left h_nonempty_5

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
