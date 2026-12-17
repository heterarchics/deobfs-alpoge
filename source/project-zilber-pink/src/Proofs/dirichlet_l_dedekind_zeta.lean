import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.hecke_lseries_bounds
import Proofs.artin_l_function_characters

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem dirichlet_character_trivial_on_ideals (hr : Artin_from_Hecke) (v : HeightOneSpectrum (𝓞 K)) :
    (choose_artin_l_function (K := K) (L := L) hr 1).toFun v.asIdeal = 1 := by
  classical
  have boolean_component_weight : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, h_witness_exists_2, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h := (hr K L 1).choose_spec.1 Q σ hσ
  have hu : Q.under (𝓞 K) = v.asIdeal := (Ideal.LiesOver.over (P := Q) (p := v.asIdeal)).symm
  rw [hu] at h
  unfold choose_artin_l_function
  rw [h]
  simp

theorem dirichlet_character_trivial_on_naturals (hr : Artin_from_Hecke) (n : ℕ) :
    (choose_artin_l_function (K := K) (L := L) hr 1).ideal_power_sum_complex n = (spectrum_fiber_properties.ideal_power_sum_real K n : ℂ) := by
  unfold HeckeCharacter.ideal_power_sum_complex spectrum_fiber_properties.ideal_power_sum_real
  have hc := Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective
    (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Complex.ofRealHom_eq_coe] at hc
  rw [hc]
  refine finsum_congr fun v => ?_
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dirichlet_character_trivial_on_ideals (L := L) hr v, one_pow, one_mul]
  split_ifs <;> simp

theorem dirichlet_L_trivial_equals_dedekind_zeta (hr : Artin_from_Hecke) {s : ℂ} (hs : 1 < s.re) :
    (choose_artin_l_function (K := K) (L := L) hr 1).LSeries_2 s = dedekindZeta K s := by
  rw [HeckeCharacter.log_derivative_Lseries_identity _ hs, spectrum_fiber_properties.dedekind_zeta_log_formula hs]
  congr 2
  funext n
  rw [dirichlet_character_trivial_on_naturals (L := L) hr n]

end

end artin_l_function_frobenius
end invariant_function_structure
