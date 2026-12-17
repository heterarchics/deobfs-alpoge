import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.valuation_maximal_ideals
import Proofs.ideal_factor_valuation
import Proofs.ideal_power_principal_congruence
import Proofs.unit_ray_polytope
import Proofs.unit_root_radical
import Proofs.lattice_basis_divisibility
import Proofs.primitive_root_torsion
import Proofs.unit_power_ratios

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma maximal_ideal_ne_bot_congruence_subgroups_and_frobenius_3 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'

private lemma valuation_of_ideal_power (p q : Ideal (𝓞 K)) (hp : p.IsMaximal) (m : ℕ) :
    artin_l_frobenius.congruence_subgroups_units.summand_weight K (p ^ m) q = if q = p then m else 0 := by
  unfold artin_l_frobenius.congruence_subgroups_units.summand_weight
  have hirr : Irreducible p := (Ideal.prime_of_isPrime (maximal_ideal_ne_bot_congruence_subgroups_and_frobenius_3 p hp) hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq, Multiset.count_nsmul,
    Multiset.count_singleton]
  split_ifs <;> simp

theorem primitive_root_units_existence {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    ∃ F : Finset Kˣ, n ^ (S.card + nrComplexPlaces K) ≤ F.card ∧
      (∀ u ∈ F, u ∈ artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S) ∧
      ∀ u ∈ F, ∀ v ∈ F, u * v⁻¹ ∈ nth_power_subgroup K n → u = v := by
  classical
  obtain ⟨V, hV⟩ := valuation_from_maximal_ideals S hS
  obtain ⟨m, hm0, hm⟩ := (ideal_power_principal_congruence_subgroups_and_frobenius (K := K))
  set U := artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S with hU
  have hmul : ∀ x y : Kˣ, Multiplicative.toAdd (V (x * y)) =
      Multiplicative.toAdd (V x) + Multiplicative.toAdd (V y) := by
    intro x y; rw [map_mul, toAdd_mul]
  have hinv : ∀ x : Kˣ, Multiplicative.toAdd (V x⁻¹) = - Multiplicative.toAdd (V x) := by
    intro x; rw [map_inv, toAdd_inv]
  have h_phi_pow : ∀ (x : Kˣ) (k : ℤ), Multiplicative.toAdd (V (x ^ k)) =
      k • Multiplicative.toAdd (V x) := by
    intro x k; rw [map_zpow, toAdd_zpow]
  have pow_le_exp_bound_2 : ∀ (x : Kˣ) (k : ℕ), Multiplicative.toAdd (V (x ^ k)) =
      k • Multiplicative.toAdd (V x) := by
    intro x k; rw [map_pow, toAdd_pow]
  let Λ : Submodule ℤ (S → ℤ) :=
    { carrier := {w | ∃ u ∈ U, Multiplicative.toAdd (V u) = w}
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, boolean_component_weight, rfl⟩
        exact ⟨u * v, U.mul_mem hu boolean_component_weight, hmul u v⟩
      zero_mem' := ⟨1, U.one_mem, by rw [map_one, toAdd_one]⟩
      smul_mem' := by
        rintro c _ ⟨u, hu, rfl⟩
        exact ⟨u ^ c, U.zpow_mem hu c, h_phi_pow u c⟩ }
  have mem_iff_ball : ∀ u ∈ U, Multiplicative.toAdd (V u) ∈ Λ := fun u hu => ⟨u, hu, rfl⟩
  let ι₀ : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have h_injective_13 : ∀ u : (𝓞 K)ˣ, ((ι₀ u : Kˣ) : K) = ((u : 𝓞 K) : K) := fun u => rfl
  have unit_maps_to_u : ∀ u : (𝓞 K)ˣ, ι₀ u ∈ U := by
    intro u
    refine unit_in_ray_polytope S (u : 𝓞 K) (ι₀ u) (h_injective_13 u) ?_
    intro q hq hle
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, top_le_iff] at hle
    exact absurd hle hq.ne_top
  have h_vanishing_on_units : ∀ u : (𝓞 K)ˣ, Multiplicative.toAdd (V (ι₀ u)) = 0 := by
    intro u; funext p
    rw [hV (u : 𝓞 K) (ι₀ u) (h_injective_13 u) p, Pi.zero_apply]
    unfold artin_l_frobenius.congruence_subgroups_units.summand_weight
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top,
      UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero, Nat.cast_zero]
  have sieve_exists : ∀ p : S, ∃ π ∈ U,
      Multiplicative.toAdd (V π) = (m : ℤ) • Pi.single p (1 : ℤ) := by
    intro p
    have p_is_maximal := hS p.1 p.2
    obtain ⟨x, hx⟩ := hm p.1 (maximal_ideal_ne_bot_congruence_subgroups_and_frobenius_3 p.1 p_is_maximal)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [Ideal.span_singleton_eq_bot.mpr rfl] at hx
      exact (pow_ne_zero m (maximal_ideal_ne_bot_congruence_subgroups_and_frobenius_3 p.1 p_is_maximal)) hx.symm
    have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
    refine ⟨Units.mk0 (x : K) hxK, ?_, ?_⟩
    · refine unit_in_ray_polytope S x _ rfl ?_
      intro q hq hle
      rw [hx] at hle
      have hpq : p.1 ≤ q := by
        have := hq.isPrime
        exact Ideal.IsPrime.le_of_pow_le hle
      rw [← p_is_maximal.eq_of_le hq.ne_top hpq]
      exact p.2
    · funext q
      rw [hV x _ rfl q, hx, valuation_of_ideal_power p.1 q.1 p_is_maximal m]
      by_cases h : q = p
      · subst h; simp
      · have h' : q.1 ≠ p.1 := fun h' => h (Subtype.ext h')
        simp [h, h']
  choose π pi_involution_eq h_covering_structure using sieve_exists
  have hΛ : ∀ v : S → ℤ, (m : ℤ) • v ∈ Λ := by
    intro v
    have boolean_component_weight : (m : ℤ) • v = ∑ p : S, v p • Multiplicative.toAdd (V (π p)) := by
      funext q
      simp [h_covering_structure, Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [boolean_component_weight]
    exact Λ.sum_mem fun p _ => Λ.smul_mem _ (mem_iff_ball _ (pi_involution_eq p))
  obtain ⟨b, h_max_with_property, hb⟩ := lattice_basis_divisibility Λ (m := (m : ℤ)) (by exact_mod_cast hm0) hΛ (n : ℤ)
  have h_surj_to_add : ∀ i, ∃ u ∈ U, Multiplicative.toAdd (V u) = b i := fun i => h_max_with_property i
  choose s hsU quadratic_form_bound_by_rank using h_surj_to_add
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  obtain ⟨F₀, h_large_set_exists, hF₀⟩ := large_set_no_n_th_power_ratios quadratic_form_real_part_nonnegativity (primitive_root_divides_torsion quadratic_form_real_part_nonnegativity hζ)
  let f : (𝓞 K)ˣ × (S → Fin n) → Kˣ := fun a => ι₀ a.1 * ∏ i, s i ^ (a.2 i : ℕ)
  have hfU : ∀ a, f a ∈ U := fun a =>
    U.mul_mem (unit_maps_to_u a.1) (U.prod_mem fun i _ => U.pow_mem (hsU i) _)
  have h_f_property : ∀ a, Multiplicative.toAdd (V (f a)) = ∑ i, ((a.2 i : ℕ) : ℤ) • b i := by
    intro a
    simp only [f, hmul, h_vanishing_on_units, zero_add, map_prod, toAdd_prod, pow_le_exp_bound_2, quadratic_form_bound_by_rank, natCast_zsmul]
  have key : ∀ a ∈ F₀ ×ˢ (Finset.univ : Finset (S → Fin n)),
      ∀ a' ∈ F₀ ×ˢ (Finset.univ : Finset (S → Fin n)), f a * (f a')⁻¹ ∈ nth_power_subgroup K n → a = a' := by
    rintro ⟨u, c⟩ ha ⟨u', c'⟩ ha' house_pow_le_pow_house
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at ha ha'
    obtain ⟨β, hβ⟩ := house_pow_le_pow_house
    simp only [powMonoidHom_apply] at hβ
    have h_beta_in_u : β ∈ U :=
      unit_root_in_radical S quadratic_form_real_part_nonnegativity β (hβ ▸ U.mul_mem (hfU _) (U.inv_mem (hfU _)))
    have hsum : ∑ i, (((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ)) • b i =
        (n : ℤ) • Multiplicative.toAdd (V β) := by
      have h1 := congrArg (fun x => Multiplicative.toAdd (V x)) hβ
      simp only [hmul, hinv, pow_le_exp_bound_2, h_f_property] at h1
      rw [natCast_zsmul, h1]
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_add_neg, add_smul, neg_smul,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hc : c = c' := by
      funext i
      have hd := hb _ _ (mem_iff_ball β h_beta_in_u) hsum i
      have h1 := (c i).isLt
      have h2 := (c' i).isLt
      have h3 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      apply Fin.ext
      omega
    subst hc
    have hβ' : β ^ n = ι₀ (u * u'⁻¹) := by
      rw [hβ, map_mul, map_inv]
      simp only [f]
      group
    have h_lift_in_v : V β = 1 := by
      have h1 := congrArg (fun x => Multiplicative.toAdd (V x)) hβ'
      simp only [pow_le_exp_bound_2, h_vanishing_on_units] at h1
      have h2 : Multiplicative.toAdd (V β) = 0 := by
        rcases smul_eq_zero.mp h1 with h | h
        · omega
        · exact h
      exact toAdd_eq_zero.mp h2
    obtain ⟨γ, hγ⟩ := unit_lift_from_valuation S hS V hV β h_beta_in_u h_lift_in_v
    have h_house_bound_4 : ι₀ γ = β := Units.ext (by rw [h_injective_13]; exact hγ)
    have h_u_le_pow13 : u * u'⁻¹ = γ ^ n := by
      apply Units.map_injective (f := (algebraMap (𝓞 K) K).toMonoidHom)
        (IsFractionRing.injective (𝓞 K) K)
      change ι₀ (u * u'⁻¹) = ι₀ (γ ^ n)
      rw [map_pow, h_house_bound_4, hβ']
    have huu' : u = u' := hF₀ u ha u' ha' ⟨γ, h_u_le_pow13⟩
    rw [huu']
  refine ⟨(F₀ ×ˢ (Finset.univ : Finset (S → Fin n))).image f, ?_, ?_, ?_⟩
  · have hinj : Set.InjOn f ↑(F₀ ×ˢ (Finset.univ : Finset (S → Fin n))) := by
      intro a ha a' ha' h
      exact key a ha a' ha' ⟨1, by simp [h]⟩
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe]
    have hrank : nrComplexPlaces K ≤ Units.rank K + 1 := by
      have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
      unfold Units.rank
      omega
    calc n ^ (S.card + nrComplexPlaces K) ≤ n ^ (S.card + (Units.rank K + 1)) :=
          Nat.pow_le_pow_right quadratic_form_real_part_nonnegativity (by omega)
      _ = n ^ (Units.rank K + 1) * n ^ S.card := by rw [pow_add, mul_comm]
      _ ≤ F₀.card * n ^ S.card := Nat.mul_le_mul_right _ h_large_set_exists
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact hfU a
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hy
    rw [key a ha a' ha' hxy]

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
