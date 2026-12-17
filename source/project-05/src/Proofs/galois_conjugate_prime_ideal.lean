module
public import Proofs.local_galois_implications

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

section
variable {L : Type} [Field L] [NumberField L]

def loc_comap_by_alg_equiv (w : well_typed_assignment L) (γ : L ≃ₐ[ℚ] L) : Ideal (𝓞 L) :=
  w.asIdeal.comap (RingOfIntegers.mapAlgEquiv γ : 𝓞 L →+* 𝓞 L)

theorem mem_loc_comap_iff {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} {x : 𝓞 L} :
    x ∈ loc_comap_by_alg_equiv w γ ↔ RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal := Iff.rfl

theorem mem_loc_comap_pow_iff {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} {n : ℕ} {x : 𝓞 L}
    (hx : x ∈ loc_comap_by_alg_equiv w γ ^ n) : RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal ^ n :=
  Ideal.mem_comap.mp (Ideal.le_comap_pow (RingOfIntegers.mapAlgEquiv γ : 𝓞 L →+* 𝓞 L) n hx)

theorem map_alg_equiv_symm_map_eq_id (γ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    RingOfIntegers.mapAlgEquiv γ (RingOfIntegers.mapAlgEquiv γ.symm x) = x :=
  RingOfIntegers.ext (γ.apply_symm_apply (x : L))

theorem map_alg_equiv_map_symm_eq_id (γ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    RingOfIntegers.mapAlgEquiv γ.symm (RingOfIntegers.mapAlgEquiv γ x) = x :=
  RingOfIntegers.ext (γ.symm_apply_apply (x : L))

theorem galois_conjugate_prime_ideal (w : well_typed_assignment L) (γ : L ≃ₐ[ℚ] L) : Prime (loc_comap_by_alg_equiv w γ) := by
  haveI := w.isPrime
  refine Ideal.prime_of_isPrime ?_ (Ideal.comap_isPrime _ _)
  intro hbot
  obtain ⟨z, hz, norm_nonneg_z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have h1 : RingOfIntegers.mapAlgEquiv γ.symm z ∈ loc_comap_by_alg_equiv w γ := by
    rw [mem_loc_comap_iff, map_alg_equiv_symm_map_eq_id]; exact hz
  rw [hbot, Ideal.mem_bot] at h1
  apply norm_nonneg_z
  rw [← map_alg_equiv_symm_map_eq_id γ z, h1, map_zero]

theorem galois_conjugate_preserves_ideal_power_membership {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} (h : loc_comap_by_alg_equiv w γ = w.asIdeal)
    {n : ℕ} {x : 𝓞 L} (hx : x ∈ w.asIdeal ^ n) : RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal ^ n :=
  mem_loc_comap_pow_iff (by rw [h]; exact hx)

theorem galois_conjugate_symm_fixed_ideal {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} (h : loc_comap_by_alg_equiv w γ = w.asIdeal) :
    loc_comap_by_alg_equiv w γ.symm = w.asIdeal := by
  ext x
  rw [mem_loc_comap_iff]
  nth_rewrite 1 [← h]
  rw [mem_loc_comap_iff, map_alg_equiv_symm_map_eq_id]

theorem valuation_ideal_power_comparison (w : well_typed_assignment L) {a b : 𝓞 L} (ha : a ≠ 0)
    (h : ∀ n : ℕ, a ∈ w.asIdeal ^ n → b ∈ w.asIdeal ^ n) : w.intValuation b ≤ w.intValuation a := by
  have exp_nilpotent_intertiner := (WithZero.exp_log (w.intValuation_ne_zero a ha)).symm
  set m := WithZero.log (w.intValuation a)
  have hm : m ≤ 0 := by
    have := w.intValuation_le_one a
    rw [exp_nilpotent_intertiner, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    exact this
  have hn : (-((-m).toNat : ℤ)) = m := by omega
  have hle : w.intValuation a ≤ WithZero.exp (-((-m).toNat : ℤ)) := by rw [hn, ← exp_nilpotent_intertiner]
  have hb := (w.intValuation_le_pow_iff_mem b _).mpr (h _ ((w.intValuation_le_pow_iff_mem a _).mp hle))
  rw [hn, ← exp_nilpotent_intertiner] at hb
  exact hb

theorem galois_conjugate_fixed_ideal_implies_property {w : well_typed_assignment L} {γ : L ≃ₐ[ℚ] L} (h : loc_comap_by_alg_equiv w γ = w.asIdeal) : is_orthogonal_all_levels w γ := by
  have hint : ∀ a : 𝓞 L, w.intValuation (RingOfIntegers.mapAlgEquiv γ a) = w.intValuation a := by
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero]
    have ha' : RingOfIntegers.mapAlgEquiv γ a ≠ 0 := by
      intro h0
      apply ha
      rw [← map_alg_equiv_map_symm_eq_id γ a, h0, map_zero]
    refine le_antisymm (valuation_ideal_power_comparison w ha fun n hn =>
      galois_conjugate_preserves_ideal_power_membership h hn) (valuation_ideal_power_comparison w ha' fun n hn => ?_)
    rw [← map_alg_equiv_map_symm_eq_id γ a]
    exact galois_conjugate_preserves_ideal_power_membership (galois_conjugate_symm_fixed_ideal h) hn
  intro y
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have e1 : ∀ c : 𝓞 L, γ (algebraMap (𝓞 L) L c) = algebraMap (𝓞 L) L (RingOfIntegers.mapAlgEquiv γ c) :=
    fun _ => rfl
  rw [map_div₀, e1, e1, map_div₀, map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
    w.valuation_of_algebraMap, w.valuation_of_algebraMap, hint, hint]

theorem valuation_approximation_bound_local_embedding_approximation (w : well_typed_assignment L) {q : ℕ} (hq : q ≠ 0) (N : ℤ) :
    ∃ M : ℕ, ∀ x : 𝓞 L, x ∈ w.asIdeal ^ M → valuation_le_power_local_embedding_approximation w q N (x : L) := by
  have boolean_component_weight : w.valuation L ((q : L) ^ N) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hq))
  refine ⟨(WithZero.log (w.valuation L ((q : L) ^ N))).natAbs, fun x hx => ?_⟩
  unfold valuation_le_power_local_embedding_approximation
  rw [show (x : L) = algebraMap (𝓞 L) L x from rfl, w.valuation_of_algebraMap,
    ← WithZero.exp_log boolean_component_weight]
  refine ((w.intValuation_le_pow_iff_mem x _).mpr hx).trans (WithZero.exp_le_exp.mpr ?_)
  rcases Int.natAbs_eq (WithZero.log (w.valuation L ((q : L) ^ N))) with h | h <;> omega

theorem graded_algebra_prod_minus_one {R κ : Type} [CommRing R] (I : Ideal R) (s : Finset κ) (f : κ → R)
    (h : ∀ k ∈ s, f k - 1 ∈ I) : (∏ k ∈ s, f k) - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, map_prod, map_one]
  exact Finset.prod_eq_one fun k hk => by rw [Ideal.Quotient.eq.mpr (h k hk), map_one]

end

theorem instance_local_embedding_approximation : galois_interpolation_implies_selective_vanishing := by
  intro hI L _ _ _ ι _ Φ w q N hq
  classical
  obtain ⟨M, hM⟩ := valuation_approximation_bound_local_embedding_approximation w hq.1.ne_zero (N : ℤ)
  let good_function_structure_probabilistic_independence_bounds : (L ≃ₐ[ℚ] L) → Prop := fun γ => ∃ d : L ≃ₐ[ℚ] L, is_orthogonal_all_levels w d ∧ d (Φ.ρ Φ.i₀) = γ (Φ.ρ Φ.i₀)
  have h_c_prime_3 : ∀ γ γ', loc_comap_by_alg_equiv w γ' = loc_comap_by_alg_equiv w γ → good_function_structure_probabilistic_independence_bounds γ' → good_function_structure_probabilistic_independence_bounds γ := by
    rintro γ γ' hP ⟨d, hd, h_norm_bound_17⟩
    have hδ : loc_comap_by_alg_equiv w (γ'.symm.trans γ) = w.asIdeal := by
      ext x
      have e1 : RingOfIntegers.mapAlgEquiv (γ'.symm.trans γ) x =
          RingOfIntegers.mapAlgEquiv γ (RingOfIntegers.mapAlgEquiv γ'.symm x) := RingOfIntegers.ext rfl
      rw [mem_loc_comap_iff, e1, ← mem_loc_comap_iff, ← hP, mem_loc_comap_iff, map_alg_equiv_symm_map_eq_id]
    have hk := galois_conjugate_fixed_ideal_implies_property hδ
    refine ⟨d.trans (γ'.symm.trans γ), fun y => ?_, ?_⟩
    · rw [AlgEquiv.trans_apply, hk, hd]
    · rw [AlgEquiv.trans_apply, h_norm_bound_17, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  let S : Finset (Ideal (𝓞 L)) := Finset.univ.image (loc_comap_by_alg_equiv w)
  have tensor_lsmul_in_ideal_2 : ∀ P ∈ S, Prime (id P) := by
    intro P hP
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hP
    exact galois_conjugate_prime_ideal w γ
  obtain ⟨e, he⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => M) tensor_lsmul_in_ideal_2
    (fun _ _ _ _ h => h) (fun P => if ∃ γ, good_function_structure_probabilistic_independence_bounds γ ∧ loc_comap_by_alg_equiv w γ = P.1 then 1 else 0)
  have hmem : ∀ γ, loc_comap_by_alg_equiv w γ ∈ S := fun γ => Finset.mem_image_of_mem _ (Finset.mem_univ γ)
  have cone_satisfaction : ∀ γ, good_function_structure_probabilistic_independence_bounds γ → RingOfIntegers.mapAlgEquiv γ e - 1 ∈ w.asIdeal ^ M := by
    intro γ hγ
    have h1 := he (loc_comap_by_alg_equiv w γ) (hmem γ)
    rw [if_pos ⟨γ, hγ, rfl⟩] at h1
    have h2 := mem_loc_comap_pow_iff h1
    rwa [map_sub, map_one] at h2
  have ht_result : ∀ γ, ¬ good_function_structure_probabilistic_independence_bounds γ → RingOfIntegers.mapAlgEquiv γ e ∈ w.asIdeal ^ M := by
    intro γ hγ
    have h1 := he (loc_comap_by_alg_equiv w γ) (hmem γ)
    rw [if_neg (fun ⟨γ', hγ', hP⟩ => hγ (h_c_prime_3 γ γ' hP hγ')), sub_zero] at h1
    exact mem_loc_comap_pow_iff h1
  let F : ι → Finset (L ≃ₐ[ℚ] L) := fun i => Finset.univ.filter fun γ => γ (Φ.ρ Φ.i₀) = Φ.ρ i
  let y : ι → L := fun i => if ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i then
    algebraMap (𝓞 L) L (∏ γ ∈ F i, RingOfIntegers.mapAlgEquiv γ e) else 0
  have hequiv : ∀ (γ' : L ≃ₐ[ℚ] L) i j, γ' (Φ.ρ i) = Φ.ρ j → γ' (y i) = y j := by
    intro γ' i j hij
    have hji : γ'⁻¹ (Φ.ρ j) = Φ.ρ i := by
      rw [← hij, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    by_cases hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i
    · have hj : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        obtain ⟨γ, hγ⟩ := hi
        exact ⟨γ' * γ, by rw [AlgEquiv.mul_apply, hγ, hij]⟩
      simp only [y, if_pos hi, if_pos hj, map_prod]
      refine Finset.prod_nbij' (fun γ => γ' * γ) (fun δ => γ'⁻¹ * δ) ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
        rw [AlgEquiv.mul_apply, hγ, hij]
      · intro δ hδ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
        rw [AlgEquiv.mul_apply, hδ, hji]
      · intro γ _
        exact inv_mul_cancel_left γ' γ
      · intro δ _
        exact mul_inv_cancel_left γ' δ
      · intro γ _
        rfl
    · have hj : ¬ ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        rintro ⟨δ, hδ⟩
        exact hi ⟨γ'⁻¹ * δ, by rw [AlgEquiv.mul_apply, hδ, hji]⟩
      simp only [y, if_neg hi, if_neg hj, map_zero]
  obtain ⟨a, total_coeff_degree, ha⟩ := hI L ι Φ y hequiv
  refine ⟨a, total_coeff_degree, fun i => ⟨fun box_extension_bound => ?_, fun h_integrable_5 => ?_⟩⟩
  · obtain ⟨d, hd, hdi⟩ := box_extension_bound
    have hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i := ⟨d, hdi⟩
    rw [ha i]
    simp only [y, if_pos hi]
    rw [← map_one (algebraMap (𝓞 L) L), ← map_sub]
    refine hM _ (graded_algebra_prod_minus_one _ _ _ fun γ hγ => cone_satisfaction γ ⟨d, hd, ?_⟩)
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [hdi, hγ]
  · rw [ha i]
    by_cases hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i
    · simp only [y, if_pos hi]
      refine hM _ ?_
      obtain ⟨γ, hγ⟩ := hi
      have h_in_subfield : γ ∈ F i := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hγ
      rw [← Finset.mul_prod_erase _ _ h_in_subfield]
      exact Ideal.mul_mem_right _ _ (ht_result γ fun ⟨d, hd, h_d_card_le⟩ => h_integrable_5 ⟨d, hd, h_d_card_le.trans hγ⟩)
    · simp only [y, if_neg hi]
      unfold valuation_le_power_local_embedding_approximation
      rw [map_zero]
      exact zero_le'

end bounded_height_framework.height_bound_implications.Loc
