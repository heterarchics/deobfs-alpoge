import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem exists_galois_extension_with_units {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (G : Finset Kˣ) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      kummer_generating_set K n L (G : Set Kˣ) := by
  classical
  let f : Polynomial K := ∏ u ∈ G, (Polynomial.X ^ n - Polynomial.C (u : K))
  let L := Polynomial.SplittingField f
  have : FiniteDimensional K L := inferInstance
  have : NumberField L := NumberField.of_module_finite K L
  have : Normal K L := Normal.of_isSplittingField f
  have l_prime_exists : IsGalois K L := { to_normal := inferInstance }
  have h_splits : (f.map (algebraMap K L)).Splits := Polynomial.SplittingField.splits f
  refine ⟨L, inferInstance, inferInstance, inferInstance, l_prime_exists, ?_, ?_⟩
  · intro u hu
    have hdvd : (Polynomial.X ^ n - Polynomial.C (u : K)) ∣ f :=
      Finset.dvd_prod_of_mem _ (by simpa using hu)
    have hs : ((Polynomial.X ^ n - Polynomial.C (u : K)).map (algebraMap K L)).Splits :=
      h_splits.of_dvd (Polynomial.map_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ =>
        Polynomial.X_pow_sub_C_ne_zero hn _)) (Polynomial.map_dvd _ hdvd)
    have total_coeff_degree : ((Polynomial.X ^ n - Polynomial.C (u : K)).map (algebraMap K L)).degree ≠ 0 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.degree_X_pow_sub_C hn]
      exact_mod_cast hn.ne'
    obtain ⟨α, hα⟩ := hs.exists_eval_eq_zero total_coeff_degree
    refine ⟨α, ?_⟩
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hα
    exact sub_eq_zero.mp hα
  · intro σ hσ
    have h : (σ : L →ₐ[K] L) = AlgHom.id K L := by
      refine AlgHom.ext_of_adjoin_eq_top (Polynomial.SplittingField.adjoin_rootSet f) ?_
      intro x hx
      rw [Polynomial.mem_rootSet] at hx
      have h2 := hx.2
      rw [Polynomial.aeval_def, Polynomial.eval₂_finsetProd, Finset.prod_eq_zero_iff] at h2
      obtain ⟨u, hu, h_tendsto_sum⟩ := h2
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h_tendsto_sum
      exact hσ x ⟨u, by simpa using hu, sub_eq_zero.mp h_tendsto_sum⟩
    ext x
    exact DFunLike.congr_fun h x

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
