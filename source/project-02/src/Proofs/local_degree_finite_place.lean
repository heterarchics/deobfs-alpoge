import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

namespace places_restriction_and_local_degree

open IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def restrict_2 (w : FinitePlace E) : FinitePlace F :=
  FinitePlace.mk (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal)

def local_degree (w : FinitePlace E) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)

lemma local_degree_pos (w : FinitePlace E) : 0 < local_degree (F := F) w :=
  mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))

lemma place_value_algebra_map_formula (w : FinitePlace E) (a : F) :
    w (algebraMap F E a) = restrict_2 w a ^ local_degree (F := F) w := by
  have : w.maximalIdeal.asIdeal.LiesOver
      (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal) w.maximalIdeal a
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding_eq] at h
  rw [h]
  rfl

def prime_over_as_height_one (l : FinitePlace F) (q : l.maximalIdeal.asIdeal.primesOver (𝓞 E)) :
    HeightOneSpectrum (𝓞 E) :=
  ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver l.maximalIdeal.ne_bot q.2⟩

def gen_set_at_j (l : FinitePlace F) : Finset (FinitePlace E) :=
  Finset.univ.image fun q => FinitePlace.mk (prime_over_as_height_one (E := E) l q)

lemma lies_over_iff_under (l : FinitePlace F) (w : FinitePlace E) :
    w ∈ gen_set_at_j l ↔ restrict_2 w = l := by
  constructor
  · intro hw
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
    have h2 := q.2.2
    unfold restrict_2
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk]
    ext1
    exact (Ideal.over_def q.1 l.maximalIdeal.asIdeal).symm
  · intro hw
    have h1 : w.maximalIdeal.asIdeal.under (𝓞 F) = l.maximalIdeal.asIdeal := by
      rw [← hw]
      unfold restrict_2
      rw [FinitePlace.maximalIdeal_mk]
      rfl
    refine Finset.mem_image.mpr ⟨⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, ⟨h1.symm⟩⟩,
      Finset.mem_univ _, ?_⟩
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk]
    rfl

lemma place_inequality_with_finite_places (l : FinitePlace F) :
    ∑ w ∈ gen_set_at_j (E := E) l, local_degree (F := F) w = finrank F E := by
  unfold gen_set_at_j
  rw [Finset.sum_image]
  · have key := Ideal.sum_ramification_inertia_eq_finrank l.maximalIdeal.asIdeal (𝓞 E)
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at key
    rw [← key]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold local_degree
    rw [FinitePlace.maximalIdeal_mk]
    rfl
  · intro q _ q' _ h
    rw [FinitePlace.mk_eq_iff] at h
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

end places_restriction_and_local_degree

theorem finite_place_ramification_formula_main_approximation_theorem_3 : places_restriction_and_local_degree := by
  intro F E _ _ _ _ _
  exact ⟨places_restriction_and_local_degree.restrict_2, places_restriction_and_local_degree.local_degree, places_restriction_and_local_degree.local_degree_pos, places_restriction_and_local_degree.place_value_algebra_map_formula,
    fun l => ⟨places_restriction_and_local_degree.gen_set_at_j l, places_restriction_and_local_degree.lies_over_iff_under l, places_restriction_and_local_degree.place_inequality_with_finite_places l⟩⟩

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
