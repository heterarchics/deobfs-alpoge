import Proofs.base_change_admissible

noncomputable section

open NumberField IsDedekindDomain

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data

variable {L : Type} [Field L] [NumberField L]

private lemma finite_place_mk_eq_one_iff (P : HeightOneSpectrum (𝓞 L)) (y : 𝓞 L) :
    FinitePlace.mk P (y : L) = 1 ↔ y ∉ P.asIdeal :=
  FinitePlace.norm_eq_one_iff_notMem L P y

private lemma finite_place_lt_one_iff_in_ideal (P : HeightOneSpectrum (𝓞 L)) (y : 𝓞 L) :
    FinitePlace.mk P (y : L) < 1 ↔ y ∈ P.asIdeal :=
  FinitePlace.norm_lt_one_iff_mem L P y

private lemma finite_place_integral_denominator (P : HeightOneSpectrum (𝓞 L)) {x : L}
    (hx : FinitePlace.mk P x ≤ 1) : ∃ a s : 𝓞 L, s ∉ P.asIdeal ∧ x * (s : L) = a := by
  obtain ⟨n, d, h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq (K := L) x
  · exact ⟨n, d, d.2, h⟩
  · have hd : FinitePlace.mk P ((d : 𝓞 L) : L) = 1 := (finite_place_mk_eq_one_iff P _).2 d.2
    have hn : FinitePlace.mk P (n : L) ≤ 1 := FinitePlace.norm_le_one L P n
    have hmul : FinitePlace.mk P x * FinitePlace.mk P (n : L) = 1 := by
      rw [← map_mul]; exact (congrArg _ h).trans hd
    have hn1 : FinitePlace.mk P (n : L) = 1 := by
      by_contra kernel_nonzero
      have hlt : FinitePlace.mk P (n : L) < 1 := lt_of_le_of_ne hn kernel_nonzero
      have h0 : 0 ≤ FinitePlace.mk P x := apply_nonneg _ _
      nlinarith [mul_le_mul_of_nonneg_right hx (apply_nonneg (FinitePlace.mk P) (n : L))]
    exact ⟨d, n, (finite_place_mk_eq_one_iff P n).1 hn1, h⟩

private lemma inertia_element_difference_is_small {F : Type} [Field F] [Algebra F L] (P : HeightOneSpectrum (𝓞 L)) {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ P.asIdeal.inertia (L ≃ₐ[F] L)) {x : L} (hx : FinitePlace.mk P x ≤ 1) :
    FinitePlace.mk P (σ x - x) < 1 := by
  obtain ⟨a, s, hs, hxs⟩ := finite_place_integral_denominator P hx
  have hcoe : ∀ y : 𝓞 L, ((σ • y : 𝓞 L) : L) = σ (y : L) := fun y => rfl
  have bounded_dependence_14 : σ • s ∉ P.asIdeal := fun h => hs (by
    have := P.asIdeal.sub_mem h (hσ s); simpa using this)
  have hu : (σ • a) * s - a * (σ • s) ∈ P.asIdeal := by
    have := P.asIdeal.sub_mem (P.asIdeal.mul_mem_right s (hσ a)) (P.asIdeal.mul_mem_left a (hσ s))
    convert this using 1; ring
  have v_le_bound_expr : (σ x - x) * ((s : L) * ((σ • s : 𝓞 L) : L)) = (((σ • a) * s - a * (σ • s) : 𝓞 L) : L) := by
    have h2 : σ x * σ (s : L) = σ (a : L) := by rw [← map_mul, hxs]
    push_cast [hcoe]
    rw [← h2]; linear_combination (-σ (s : L)) * hxs
  have h1 := congrArg (FinitePlace.mk P) v_le_bound_expr
  rw [map_mul, map_mul, (finite_place_mk_eq_one_iff P s).2 hs, (finite_place_mk_eq_one_iff P _).2 bounded_dependence_14, mul_one, mul_one] at h1
  rw [h1]
  exact (finite_place_lt_one_iff_in_ideal P _).2 hu

theorem unramified_from_galois_separation_valuation_base_change_3 : unramified_from_galois_separation_valuation_base_change_2 := by
  intro F L R _ _ _ _ _ _ _ _ n χ B w h_extra_78 h_eventually_separated
  have : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ F L
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hP
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx w.maximalIdeal.asIdeal P (L ≃ₐ[F] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) w.maximalIdeal.asIdeal P,
    Subgroup.card_eq_one, eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  have h_ideal_neq : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot P
  let Q : HeightOneSpectrum (𝓞 L) := ⟨P, inferInstance, h_ideal_neq⟩
  have frame_derivative_formula : FinitePlace.mk Q ∈ adelic_structure.gen_set_at_j L {w} :=
    ⟨w, rfl, by rw [FinitePlace.maximalIdeal_mk]; exact hP.over.symm⟩
  refine (h_extra_78 σ).2 fun i f => ?_
  obtain ⟨i', hi'⟩ := (h_extra_78 σ).1 i
  by_cases h : i' = i
  · subst h; exact hi' f
  · exfalso
    obtain ⟨g, hgB, hg⟩ := ((h_eventually_separated _ frame_derivative_formula) i).2 i' h
    have hlt := inertia_element_difference_is_small Q hσ (((h_eventually_separated _ frame_derivative_formula) i).1 g hgB)
    rw [hi', ← map_neg_eq_map, neg_sub] at hlt
    exact absurd hg hlt.ne

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
