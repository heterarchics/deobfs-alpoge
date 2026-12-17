module
public import Proofs.bounded_function_product
public import Proofs.frobenius_subring_ideal
public import Proofs.modular_form_scaling

@[expose] public section
namespace valuation_height_bounds_4

open UpperHalfPlane PowerSeries

private theorem qparam_expansion_property.convolution_of_bounded_series {p A B : ℕ} [Fact p.Prime] {f g : ℍ → ℂ} {φ ψ : ℂ⟦X⟧}
    (hf : qparam_expansion_property p A f fun n => coeff n φ) (hg : qparam_expansion_property p B g fun n => coeff n ψ) :
    qparam_expansion_property p (A + B) (fun τ => f τ * g τ) fun n => coeff n (φ * ψ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  have h1 := hf.qseries_summable hp τ
  have h2 := hg.qseries_summable hp τ
  have H := (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2, (hf.2 τ).tsum_eq,
    (hg.2 τ).tsum_eq] at H
  convert H using 1
  · funext n
    beta_reduce
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl exists_compatible_beta => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_beta
    rw [← exists_compatible_beta, pow_add]
    ring
  · rw [pow_add]
    ring

private theorem qparam_expansion_property.power_of_bounded_series {p A : ℕ} [Fact p.Prime] {f : ℍ → ℂ} {β : ℕ → ℂ}
    (hf : qparam_expansion_property p A f β) (k : ℕ) :
    qparam_expansion_property p (k * A) (fun τ => f τ ^ k) fun n => coeff n (mk β ^ k) := by
  have hf' : qparam_expansion_property p A f fun n => coeff n (mk β) := by simpa only [coeff_mk] using hf
  induction k with
  | zero =>
    refine ⟨hf.1.pow 0, fun τ => ?_⟩
    simp only [pow_zero, zero_mul, mul_one, coeff_one]
    convert hasSum_ite_eq 0 (1 : ℂ) using 1
    funext n
    split_ifs <;> simp_all
  | succ k ih =>
    have := ih.convolution_of_bounded_series hf'
    simpa only [← pow_succ, ← add_one_mul] using this

private theorem frobenius_coeff_congruence {R : Type*} [CommRing R] {l : ℕ} (hl : l.Prime)
    (φ : R⟦X⟧) (n : ℕ) :
    coeff n (φ ^ l) - (if l ∣ n then coeff (n / l) φ ^ l else 0) ∈ Ideal.span {(l : R)} := by
  by_cases hu : IsUnit (l : R)
  · rw [Ideal.span_singleton_eq_top.2 hu]
    exact Submodule.mem_top
  have := Fact.mk hl
  have := CharP.quotient R l hu
  set I := Ideal.span {(l : R)}
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  set ψ := map (Ideal.Quotient.mk I) φ
  set g := trunc n.succ ψ
  have h1 : Ideal.Quotient.mk I (coeff n (φ ^ l)) = (g ^ l).coeff n := by
    rw [← coeff_map, map_pow, ← coeff_coe_trunc_of_lt n.lt_succ_self, ← trunc_trunc_pow,
      coeff_coe_trunc_of_lt n.lt_succ_self, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [h1, ← Polynomial.map_frobenius_expand l g, Polynomial.coeff_map,
    Polynomial.coeff_expand hl.pos]
  split_ifs with h
  · rw [frobenius_def, map_pow, ← Polynomial.coeff_coe,
      coeff_coe_trunc_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n l)), coeff_map]
  · rw [map_zero, map_zero]

private theorem ideal_span_element_in_ramification_set {S : Subring ℂ} {l : ℕ} {r : S}
    (h : r ∈ Ideal.span {(l : S)}) : (r : ℂ) ∈ scalar_mul_add_subgroup S l := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨c, c.2, by push_cast; ring⟩

theorem growth_with_coefficients_in_subgroup.frobenius_twist_difference_bound (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    {σ : ℂ ≃+* ℂ} (hσ : σ (std_add_char_zmod p) = std_add_char_zmod p ^ l) {A : ℕ} {f f' : ℍ → ℂ}
    {β : ℕ → ℂ} (hβ : ∀ n, β n ∈ cyclotomic_subring p) (hf : qparam_expansion_property p A f β)
    (hf' : qparam_expansion_property p A f' fun n => σ (β n)) :
    growth_with_coefficients_in_subgroup p (scalar_mul_add_subgroup (cyclotomic_subring p) l) fun τ => f τ ^ l - f' (farey_transform l none τ) := by
  set S := cyclotomic_subring p
  have hg := hf.power_of_bounded_series l
  have hg' := hf'.scaling_preserves_modular_form hl.pos
  refine ⟨l * A, fun n => coeff n (mk β ^ l) - if l ∣ n then σ (β (n / l)) else 0, fun n => ?_,
    hg.1.sub hg'.1, fun τ => ?_⟩
  · set β' : ℕ → S := fun m => ⟨β m, hβ m⟩
    have main_conjunction_third_group_holds : mk β = map S.subtype (mk β') := by
      ext m
      simp [β']
    have hc : coeff n (mk β ^ l) = ((coeff n (mk β' ^ l) : S) : ℂ) := by
      rw [main_conjunction_third_group_holds, ← map_pow, coeff_map]
      rfl
    have hmem := ideal_span_element_in_ramification_set (frobenius_coeff_congruence hl (mk β') n)
    beta_reduce
    rw [hc]
    split_ifs with h
    · obtain ⟨d, hd, hde⟩ := sigma_frobenius_minus_power_in_ideal hl hσ (hβ (n / l))
      simp only [h, ite_true, coeff_mk] at hmem
      obtain ⟨e, he, hee⟩ := hmem
      push_cast at hee
      refine ⟨e - d, S.sub_mem he hd, ?_⟩
      linear_combination hee - hde
    · simpa [h] using hmem
  · convert (hg.2 τ).sub (hg'.2 τ) using 1
    · funext n
      ring
    · ring

end valuation_height_bounds_4
